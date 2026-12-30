use crate::{
    error::{corrupt, Error, Result},
    ndjson::Ndjson,
    record::{
        Binding, Counts, Decl, Head, IndCtor, IndRec, IndRule, IndType, Record, Safety, Sink,
    },
};
use olean_core::{
    internal::{Builtins, Dep, Depth, Family},
    Binder, Const, Ctor, Env, Expr, ExprId, Inductive, Ix, Kind, LetNode, Level, LevelId, Name,
    NameId, Rec, Reload, ANON, ZERO,
};
use roaring::RoaringBitmap;
use rustc_hash::{FxHashMap, FxHashSet};
use std::{io::Write, sync::Arc};

const UNSEEN: Ix = Ix::MAX;

/// Where an export stopped, so that a later one on the same [`Env`], reloaded or not,
/// continues its ids and writes only records the earlier one did not.
#[derive(Debug)]
pub struct Mark {
    lineage: u64,
    names: Vec<Ix>,
    levels: Vec<Ix>,
    exprs: Vec<Ix>,
    scanned: Vec<bool>,
    visited: FxHashSet<NameId>,
    next: Counts,
}

impl Mark {
    fn fresh(env: &Env) -> Self {
        let mut names = vec![UNSEEN; env.names.bound()];
        let mut levels = vec![UNSEEN; env.levels.bound()];
        names[ANON.index()] = 0;
        levels[ZERO.index()] = 0;
        Self {
            lineage: env.lineage,
            names,
            levels,
            exprs: Vec::new(),
            scanned: Vec::new(),
            visited: FxHashSet::default(),
            next: Counts::default(),
        }
    }
}

/// Streams an [`Env`] in lean4export order to a [`Sink`], NDJSON by default. Ids are
/// assigned on first use and every record only refers to records already written.
#[derive(Debug)]
pub struct Exporter<'a, S: Sink> {
    env: &'a Env,
    sink: S,
    names: Vec<Ix>,
    levels: Vec<Ix>,
    exprs: Vec<Ix>,
    next: Counts,
    scanned: Vec<bool>,
    visited: FxHashSet<NameId>,
    builtins: Builtins,
    depth: Depth,
    scope: Option<Box<Scope>>,
}

/// Per-module export: which modules declare each constant, what each module imports
/// transitively, the module being written, and the entries its file took, to clear before
/// the next. Lean realizes some constants, such as equation lemmas, in every module that
/// needs them, and the environment keeps one copy, which may refer to private constants of
/// a module the writer does not import. So a file holds what its module declares and
/// whatever else it needs that no import provides.
///
/// Per module: `whole` are the modules it sees all of, `shown` those it sees the exports
/// of, `public` those its own interface may refer to. Compressed, since a library of n
/// modules holds up to n squared bits of these.
#[derive(Debug, Default)]
struct Scope {
    owner: FxHashMap<NameId, u32>,
    more: FxHashMap<NameId, Vec<u32>>,
    whole: Vec<Arc<RoaringBitmap>>,
    shown: Vec<RoaringBitmap>,
    public: Vec<RoaringBitmap>,
    module: u32,
    interface: bool,
    names: Vec<NameId>,
    levels: Vec<LevelId>,
    exprs: Vec<ExprId>,
    scanned: Vec<ExprId>,
    visited: Vec<NameId>,
}

fn add(bits: &mut RoaringBitmap, more: &RoaringBitmap, i: u32) {
    *bits |= more;
    bits.insert(i);
}

fn packed(mut bits: RoaringBitmap) -> RoaringBitmap {
    bits.optimize();
    bits
}

impl Scope {
    fn new(env: &Env, restricted: bool) -> Self {
        let mut s = Self::default();
        for m in 0..env.modules.len() {
            let m32 = u32::try_from(m).expect("module count");
            for &c in env.module_consts(m) {
                if let Some(&o) = s.owner.get(&c) {
                    if o != m32 {
                        s.more.entry(c).or_default().push(m32);
                    }
                } else {
                    s.owner.insert(c, m32);
                }
            }
        }
        let index: FxHashMap<&str, u32> = (0..)
            .zip(&env.modules)
            .map(|(i, m)| (m.as_str(), i))
            .collect();
        let mut under: Vec<Arc<RoaringBitmap>> = Vec::new();
        for (m, imports) in env.imports.iter().enumerate() {
            let module = restricted && env.exported[m].is_some();
            let [mut all, mut whole, mut shown, mut public] =
                [(); 4].map(|()| RoaringBitmap::new());
            for i in imports {
                let Some(&j32) = index.get(i.module.as_str()).filter(|&&j| (j as usize) < m) else {
                    continue;
                };
                let j = j32 as usize;
                add(&mut all, &under[j], j32);
                if module && i.all {
                    add(&mut whole, &s.whole[j], j32);
                    shown |= &s.shown[j];
                } else if module {
                    add(&mut shown, &s.public[j], j32);
                }
                if i.exported {
                    add(&mut public, &s.public[j], j32);
                }
            }
            let all = Arc::new(packed(all));
            s.whole.push(if module {
                Arc::new(packed(whole))
            } else {
                Arc::clone(&all)
            });
            s.shown.push(packed(shown));
            s.public.push(packed(public));
            under.push(all);
        }
        s
    }

    /// Whether the file being written writes `c`, rather than an import providing it.
    fn writes(&self, env: &Env, c: NameId) -> bool {
        let Some(&first) = self.owner.get(&c) else {
            return true;
        };
        let owners = std::iter::once(first).chain(self.more.get(&c).into_iter().flatten().copied());
        let m = self.module as usize;
        let mut provided = false;
        for o in owners {
            if o == self.module {
                return true;
            }
            let shows = || {
                env.exported[o as usize]
                    .as_ref()
                    .is_none_or(|e| e.contains_key(&c))
            };
            provided |= if self.interface {
                self.public[m].contains(o) && shows()
            } else {
                self.whole[m].contains(o) || self.shown[m].contains(o) && shows()
            };
        }
        !provided
    }
}

/// One step of [`Exporter::constant`]'s depth-first walk over dependencies.
enum Task {
    Const(NameId),
    Scan(ExprId),
    Scanned(ExprId),
    Emit(NameId),
}

impl<'a, W: Write> Exporter<'a, Ndjson<W>> {
    pub fn new(env: &'a Env, out: W) -> Self {
        Self::with_sink(env, Ndjson::new(out))
    }
}

impl<'a, S: Sink> Exporter<'a, S> {
    pub fn with_sink(env: &'a Env, sink: S) -> Self {
        Self::from_mark(env, sink, Mark::fresh(env))
    }

    /// Continue the export `mark` was taken from, on the same environment.
    pub fn resume(env: &'a Env, sink: S, mark: Mark) -> Result<Self> {
        if mark.lineage != env.lineage {
            return Err(Error::Misuse("the mark is from another environment"));
        }
        Ok(Self::from_mark(env, sink, mark))
    }

    fn from_mark(env: &'a Env, sink: S, mut m: Mark) -> Self {
        m.names.resize(env.names.bound(), UNSEEN);
        m.levels.resize(env.levels.bound(), UNSEEN);
        m.exprs.resize(env.exprs.bound(), UNSEEN);
        m.scanned.resize(env.exprs.bound(), false);
        Self {
            env,
            sink,
            names: m.names,
            levels: m.levels,
            exprs: m.exprs,
            next: m.next,
            scanned: m.scanned,
            visited: m.visited,
            builtins: Builtins::find(env),
            depth: Depth::Full,
            scope: None,
        }
    }

    /// An exporter that writes one module at a time with [`Exporter::module`], each to its
    /// own sink after [`Exporter::split`]. A module's records refer to what its imports
    /// declare by name only.
    pub fn per_module(env: &'a Env, sink: S) -> Self {
        let mut ex = Self::with_sink(env, sink);
        ex.scope = Some(Box::new(Scope::new(env, false)));
        ex
    }

    /// Like [`Exporter::per_module`], but an import provides only what Lean showed of it.
    pub fn restricted(env: &'a Env, sink: S) -> Self {
        let mut ex = Self::with_sink(env, sink);
        ex.scope = Some(Box::new(Scope::new(env, true)));
        ex
    }

    /// Write every constant module `m` declares. Internal ones are included, since a later
    /// module may need them.
    pub fn module(&mut self, m: usize) -> Result<()> {
        self.enter(m, false)?;
        let env = self.env;
        env.module_consts(m)
            .iter()
            .try_for_each(|&c| self.constant(c))
    }

    /// Write what module `m` exports.
    pub fn interface(&mut self, m: usize) -> Result<()> {
        self.enter(m, true)?;
        let env = self.env;
        let shown = env.exported[m].as_ref();
        env.module_consts(m)
            .iter()
            .filter(|c| shown.is_none_or(|e| e.contains_key(c)))
            .try_for_each(|&c| self.constant(c))
    }

    fn enter(&mut self, m: usize, interface: bool) -> Result<()> {
        let s = self
            .scope
            .as_mut()
            .ok_or(Error::Misuse("module needs a per-module exporter"))?;
        s.module = u32::try_from(m).expect("module count");
        s.interface = interface;
        Ok(())
    }

    /// The modules `m` sees all of.
    pub fn inside(&self, m: usize) -> impl Iterator<Item = usize> + '_ {
        let whole = self.scope.as_ref().map(|s| &*s.whole[m]);
        whole.into_iter().flatten().map(|o| o as usize)
    }

    /// Whether an interface states `k` as an axiom. Every theorem is, since Lean exports
    /// some with a proof that rests on a hidden body, and so is any definition whose body
    /// is not exported, including one an exported statement mentions but no module shows.
    fn hidden(&self, k: &Const) -> bool {
        let Some(s) = self.scope.as_ref().filter(|s| s.interface) else {
            return false;
        };
        match k.kind {
            Kind::Thm(_) => true,
            Kind::Defn(_) | Kind::Opaque(_) => {
                let owner = s.owner.get(&k.name).map(|&o| o as usize);
                let shown = owner.and_then(|o| self.env.exported[o].as_ref());
                shown.is_some_and(|e| e.get(&k.name) != Some(&false))
            }
            _ => false,
        }
    }

    /// End the current file and start the next on `sink`, with ids from the start again.
    /// Returns the finished sink's output.
    pub fn split(&mut self, sink: S) -> Result<S::Output> {
        let s = self
            .scope
            .as_mut()
            .ok_or(Error::Misuse("split needs a per-module exporter"))?;
        for n in s.names.drain(..) {
            self.names[n.index()] = UNSEEN;
        }
        for l in s.levels.drain(..) {
            self.levels[l.index()] = UNSEEN;
        }
        for e in s.exprs.drain(..) {
            self.exprs[e.index()] = UNSEEN;
        }
        for e in s.scanned.drain(..) {
            self.scanned[e.index()] = false;
        }
        for c in s.visited.drain(..) {
            self.visited.remove(&c);
        }
        self.sink.record(None, &Record::End(self.next))?;
        self.next = Counts::default();
        std::mem::replace(&mut self.sink, sink).finish()
    }

    /// Write every theorem as an axiom over its type, so an environment from
    /// [`Env::load_statements`] exports its statements and what they rest on, with no
    /// proofs.
    #[must_use]
    pub const fn statements(mut self) -> Self {
        self.depth = Depth::Statements;
        self
    }

    pub fn meta(&mut self) -> Result<()> {
        self.meta_with(None)
    }

    /// The `meta` record, with `module` added under that key when given.
    pub fn meta_with(&mut self, module: Option<serde_json::Value>) -> Result<()> {
        let h = &self.env.header;
        let mut meta = serde_json::json!({
            "exporter": {"name": "olean-export", "version": env!("CARGO_PKG_VERSION")},
            "format": {"version": if h.format_3_2() { "3.2.0" } else { "3.1.0" }},
            "lean": {"githash": h.githash, "version": h.version},
        });
        if let Some(m) = module {
            meta["module"] = m;
        }
        self.sink
            .record(None, &Record::Meta(meta.to_string().into()))
    }

    /// Export every non-internal constant in load order, like `lean4export` with no `--`.
    pub fn all(&mut self) -> Result<()> {
        self.env.roots().try_for_each(|c| self.constant(c))
    }

    #[must_use]
    pub const fn counts(&self) -> Counts {
        self.next
    }

    /// Write the end record and hand back the sink's output.
    pub fn finish(self) -> Result<S::Output> {
        self.suspend().map(|(out, _)| out)
    }

    /// Like [`Exporter::finish`], with a [`Mark`] to [`Exporter::resume`] from.
    pub fn suspend(mut self) -> Result<(S::Output, Mark)> {
        self.sink.record(None, &Record::End(self.next))?;
        let mark = Mark {
            lineage: self.env.lineage,
            names: self.names,
            levels: self.levels,
            exprs: self.exprs,
            scanned: self.scanned,
            visited: self.visited,
            next: self.next,
        };
        Ok((self.sink.finish()?, mark))
    }

    /// After [`Env::reload`], export the reloaded constants again as [`Exporter::all`] would.
    /// The end record counts every record since the first export.
    /// An internal constant is written again if it was written before, since terms
    /// already scanned will not lead back to it.
    pub fn update(&mut self, r: &Reload) -> Result<()> {
        for c in &r.removed {
            self.visited.remove(c);
        }
        let env = self.env;
        let again: Vec<NameId> = r
            .consts
            .iter()
            .copied()
            .filter(|c| self.visited.remove(c) | !env.is_internal(*c))
            .collect();
        again.into_iter().try_for_each(|c| self.constant(c))
    }

    fn name(&mut self, n: NameId) -> Result<Ix> {
        if self.names[n.index()] != UNSEEN {
            return Ok(self.names[n.index()]);
        }
        let id = match &self.env.names[n] {
            Name::Anon => unreachable!(),
            Name::Str(p, s) => {
                let p = self.name(*p)?;
                self.emit(&Record::NameStr {
                    pre: p,
                    str: s.as_ref().into(),
                })?
            }
            Name::Num(p, i) => {
                let p = self.name(*p)?;
                self.emit(&Record::NameNum { pre: p, i: *i })?
            }
        };
        self.names[n.index()] = id;
        if let Some(s) = &mut self.scope {
            s.names.push(n);
        }
        Ok(id)
    }

    fn name_list(&mut self, ns: &[NameId]) -> Result<Vec<Ix>> {
        ns.iter().map(|&n| self.name(n)).collect()
    }

    fn level_params(&mut self, ps: &[NameId]) -> Result<Vec<Ix>> {
        let list = self.name_list(ps)?;
        for &p in ps {
            let l = self
                .env
                .levels
                .get(&Level::Param(p))
                .expect("level params are interned at load");
            self.level(l)?;
        }
        Ok(list)
    }

    fn level(&mut self, l: LevelId) -> Result<Ix> {
        if self.levels[l.index()] != UNSEEN {
            return Ok(self.levels[l.index()]);
        }
        let r = match self.env.levels[l] {
            Level::Zero => unreachable!(),
            Level::Succ(a) => Record::Succ(self.level(a)?),
            Level::Max(a, b) => Record::Max(self.level(a)?, self.level(b)?),
            Level::IMax(a, b) => Record::IMax(self.level(a)?, self.level(b)?),
            Level::Param(n) => Record::Param(self.name(n)?),
        };
        let id = self.emit(&r)?;
        self.levels[l.index()] = id;
        if let Some(s) = &mut self.scope {
            s.levels.push(l);
        }
        Ok(id)
    }

    /// Export `root` after its subterms. The worklist visits each term twice: first to
    /// export the names and levels it mentions and queue its subterms, then to write it.
    fn expr(&mut self, root: ExprId) -> Result<Ix> {
        let env = self.env;
        let mut work = vec![(root, false)];
        while let Some((e, ready)) = work.pop() {
            if self.exprs[e.index()] != UNSEEN {
                continue;
            }
            let x = &env.exprs[e];
            if !ready {
                work.push((e, true));
                match x {
                    Expr::BVar(_) => {}
                    Expr::Sort(l) => {
                        self.level(*l)?;
                    }
                    Expr::Const(n, us) => {
                        self.name(*n)?;
                        env.univs[*us]
                            .0
                            .iter()
                            .try_for_each(|&u| self.level(u).map(drop))?;
                    }
                    Expr::App(f, a) => work.extend([(*a, false), (*f, false)]),
                    Expr::Lam(n, t, b, _) | Expr::Pi(n, t, b, _) => {
                        self.name(*n)?;
                        work.extend([(*b, false), (*t, false)]);
                    }
                    Expr::Let(l) => {
                        let LetNode(n, t, v, b, _) = **l;
                        self.name(n)?;
                        work.extend([(b, false), (v, false), (t, false)]);
                    }
                    Expr::Nat(_) | Expr::Str(_) | Expr::Bytes(_) => {
                        let mut lits = Vec::new();
                        self.env.children(e, &self.builtins, |d| lits.push(d));
                        for d in lits {
                            if let Dep::Literal(c) = d {
                                self.constant(c)?;
                            }
                        }
                    }
                    Expr::Proj(n, _, x) => {
                        self.name(*n)?;
                        work.push((*x, false));
                    }
                }
                continue;
            }
            let (names, levels, exprs) = (&self.names, &self.levels, &self.exprs);
            let name = |n: &NameId| names[n.index()];
            let level = |l: &LevelId| levels[l.index()];
            let expr = |e: &ExprId| exprs[e.index()];
            let bind = |n: &NameId, t: &ExprId, b: &ExprId, bi: &Binder| Binding {
                info: *bi,
                name: name(n),
                ty: expr(t),
                body: expr(b),
            };
            let r = match x {
                Expr::BVar(i) => Record::BVar(*i),
                Expr::Sort(l) => Record::Sort(level(l)),
                Expr::Const(n, us) => Record::Const {
                    name: name(n),
                    us: env.univs[*us].0.iter().map(level).collect(),
                },
                Expr::App(f, a) => Record::App {
                    fun: expr(f),
                    arg: expr(a),
                },
                Expr::Lam(n, t, b, bi) => Record::Lam(bind(n, t, b, bi)),
                Expr::Pi(n, t, b, bi) => Record::Pi(bind(n, t, b, bi)),
                Expr::Let(l) => Record::Let {
                    name: name(&l.0),
                    ty: expr(&l.1),
                    value: expr(&l.2),
                    body: expr(&l.3),
                    nondep: l.4,
                },
                Expr::Nat(v) => Record::Nat((**v).as_ref().into()),
                Expr::Str(v) => Record::Str((**v).as_ref().into()),
                Expr::Bytes(v) => Record::Bytes((**v).as_ref().into()),
                Expr::Proj(n, i, x) => Record::Proj {
                    type_name: name(n),
                    idx: u64::from(*i),
                    struct_: expr(x),
                },
            };
            let id = self.emit(&r)?;
            self.exprs[e.index()] = id;
            if let Some(s) = &mut self.scope {
                s.exprs.push(e);
            }
        }
        Ok(self.exprs[root.index()])
    }

    /// Write a name, level or expression record and return its id.
    fn emit(&mut self, r: &Record<'_>) -> Result<Ix> {
        let id = self.next.assign(r)?;
        self.sink.record(id, r)?;
        Ok(id.expect("emit takes only id-bearing records"))
    }

    fn decl(&mut self, d: Decl) -> Result<()> {
        self.sink.record(None, &Record::Decl(d))
    }

    /// Export a constant and, first, everything it mentions. Dependencies are walked
    /// depth-first on an explicit stack, so no term depth or dependency chain can overflow
    /// the thread's stack.
    pub fn constant(&mut self, c: NameId) -> Result<()> {
        let env = self.env;
        let mut work = vec![Task::Const(c)];
        let mut members = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Task::Scan(e) => {
                    if !self.scanned[e.index()] {
                        work.push(Task::Scanned(e));
                        let at = work.len();
                        env.children(e, &self.builtins, |d| match d {
                            Dep::Expr(x) => work.push(Task::Scan(x)),
                            Dep::Const(c) => work.push(Task::Const(c)),
                            Dep::Member(_) | Dep::Literal(_) | Dep::Unloaded(_) => {}
                        });
                        work[at..].reverse();
                    }
                }
                Task::Scanned(e) => {
                    self.scanned[e.index()] = true;
                    if let Some(s) = &mut self.scope {
                        s.scanned.push(e);
                    }
                }
                Task::Const(c) => {
                    if self.scope.as_ref().is_some_and(|s| !s.writes(env, c)) {
                        continue;
                    }
                    if !self.visit(c) {
                        continue;
                    }
                    let Some(k) = env.consts.get(&c) else {
                        continue;
                    };
                    if !matches!(k.kind, Kind::Ctor(_) | Kind::Rec(_)) {
                        work.push(Task::Emit(c));
                    }
                    if self.hidden(k) {
                        work.push(Task::Scan(k.ty));
                        continue;
                    }
                    let at = work.len();
                    let mut unloaded = None;
                    env.mentions(k, self.depth, &self.builtins, |d| match d {
                        Dep::Expr(e) => work.push(Task::Scan(e)),
                        Dep::Const(c) => work.push(Task::Const(c)),
                        Dep::Member(c) => members.push(c),
                        Dep::Literal(_) => {}
                        Dep::Unloaded(c) => unloaded = Some(c),
                    })?;
                    if let Some(c) = unloaded {
                        return Err(corrupt(format!(
                            "the value of {} was not loaded",
                            env.display(c)
                        )));
                    }
                    work[at..].reverse();
                    for c in std::mem::take(&mut members) {
                        self.visit(c);
                    }
                }
                Task::Emit(c) => self.write(c)?,
            }
        }
        Ok(())
    }

    fn visit(&mut self, c: NameId) -> bool {
        let new = self.visited.insert(c);
        if let Some(s) = self.scope.as_mut().filter(|_| new) {
            s.visited.push(c);
        }
        new
    }

    /// Write the declaration of `c`, whose dependencies are already out.
    fn write(&mut self, c: NameId) -> Result<()> {
        let k = &self.env.consts[&c];
        match &k.kind {
            Kind::Thm(_) if self.depth == Depth::Statements => self.axiom(k),
            _ if self.hidden(k) => self.axiom(k),
            Kind::Axiom => self.axiom(k),
            Kind::Defn(d) => {
                let head = self.header(k)?;
                let value = self.expr(d.value)?;
                let all = self.name_list(&d.all)?;
                self.decl(Decl::Def {
                    head,
                    value,
                    hints: d.hints,
                    all,
                    safety: Safety::Safe,
                })
            }
            Kind::Thm(t) => {
                let head = self.header(k)?;
                let value = self.expr(t.value.expect("scanned"))?;
                let all = self.name_list(&t.all)?;
                self.decl(Decl::Thm { head, value, all })
            }
            Kind::Opaque(b) => {
                let head = self.header(k)?;
                let value = self.expr(b.value)?;
                let all = self.name_list(&b.all)?;
                self.decl(Decl::Opaque {
                    head,
                    value,
                    is_unsafe: false,
                    all: Some(all),
                })
            }
            Kind::Quot(_) => self.quot(),
            Kind::Induct(ind) => self.inductive(k, ind),
            Kind::Ctor(_) | Kind::Rec(_) => unreachable!("exported through their inductive"),
        }
    }

    fn axiom(&mut self, k: &Const) -> Result<()> {
        let head = self.header(k)?;
        self.decl(Decl::Axiom {
            head,
            is_unsafe: false,
            all: None,
        })
    }

    fn header(&mut self, k: &Const) -> Result<Head> {
        Ok(Head {
            name: self.name(k.name)?,
            level_params: self.level_params(&k.level_params)?,
            ty: self.expr(k.ty)?,
        })
    }

    fn quot(&mut self) -> Result<()> {
        let env = self.env;
        let [_, rest @ ..] = self.builtins.quot;
        for c in rest.into_iter().flatten() {
            let (k, &kind) = env.lookup(c, "quotient", |k| match k {
                Kind::Quot(q) => Some(q),
                _ => None,
            })?;
            let head = self.header(k)?;
            self.decl(Decl::Quot { head, kind })?;
        }
        Ok(())
    }

    fn inductive(&mut self, base: &Const, ind: &Inductive) -> Result<()> {
        let Family { types, ctors, recs } = self.env.family(base, ind)?;
        let mut out_ctors = Vec::with_capacity(ctors.len());
        for &(c, ctor) in &ctors {
            let Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } = *ctor;
            let head = self.header(c)?;
            out_ctors.push(IndCtor {
                head,
                is_unsafe: false,
                induct: self.name(induct)?,
                cidx,
                num_params,
                num_fields,
            });
        }
        let mut out_recs = Vec::with_capacity(recs.len());
        for &(r, rec) in &recs {
            let Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
            } = rec;
            let head = self.header(r)?;
            let all = self.name_list(all)?;
            let rules = rules
                .iter()
                .map(|rule| {
                    Ok(IndRule {
                        ctor: self.name(rule.ctor)?,
                        nfields: rule.nfields,
                        rhs: self.expr(rule.rhs)?,
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            out_recs.push(IndRec {
                head,
                is_unsafe: false,
                all,
                num_params: *num_params,
                num_indices: *num_indices,
                num_motives: *num_motives,
                num_minors: *num_minors,
                rules,
                k: *k,
            });
        }
        let mut out_types = Vec::with_capacity(types.len());
        for &(ty, ind) in &types {
            let Inductive {
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_reflexive,
                flags,
            } = ind;
            let head = self.header(ty)?;
            let (all, ctors) = (self.name_list(all)?, self.name_list(ctors)?);
            out_types.push(IndType {
                head,
                is_unsafe: false,
                num_params: *num_params,
                num_indices: *num_indices,
                all,
                ctors,
                num_nested: *num_nested,
                is_rec: *is_rec,
                is_reflexive: *is_reflexive,
                flags: *flags,
            });
        }
        self.decl(Decl::Inductive {
            types: out_types,
            ctors: out_ctors,
            recs: out_recs,
        })
    }
}
