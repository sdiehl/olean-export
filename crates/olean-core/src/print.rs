//! Terms and declarations as text.
//!
//! Notation, coercions and macros never reach an olean. By default a term prints as the
//! kernel sees it, in Lean syntax without notation, and reads back as itself: a name Lean
//! would not read back goes in `«»`, and binder names, which are only labels from one of
//! the copies of a shared term, are renamed apart from each other and from the first
//! component of every constant.
//!
//! [`Printer::pretty`] is for reading instead. It hides universes and the arguments a
//! constant takes implicitly, and writes common operators infix. The result is close to the
//! source but is not what Lean would print and may not elaborate.

use crate::env::{
    escape, Binder, Env, Expr, ExprId, Hints, Kind, LetNode, Level, LevelId, Name, NameId, ANON,
};
use rustc_hash::{FxHashMap, FxHashSet};
use std::{borrow::Cow, fmt::Write as _, mem, sync::Arc};

/// What printing needs to know about every name of an [`Env`]. Building it walks every
/// constant, so make one and share it between printers.
#[derive(Debug, Clone)]
pub struct Names(Arc<Known>);

#[derive(Debug)]
struct Known {
    /// The first component of every constant's name, which no binder may shadow.
    heads: FxHashSet<NameId>,
    ops: FxHashMap<NameId, Op>,
}

/// How [`Printer::pretty`] writes a constant applied to all its explicit arguments.
#[derive(Debug, Clone, Copy)]
enum Op {
    /// A symbol between two arguments, with its precedence and that of each side.
    Infix(&'static str, u16, u16, u16),
    /// The same with the arguments the other way around.
    Flipped(&'static str, u16, u16, u16),
    Prefix(&'static str, u16),
    /// `OfNat.ofNat` of a literal.
    Numeral,
    Exists,
    /// A marker such as `outParam`, read as its argument.
    Marker,
}

const OPS: &[(&str, Op)] = &[
    ("Iff", Op::Infix(" ↔ ", 20, 21, 21)),
    ("Or", Op::Infix(" ∨ ", 30, 31, 30)),
    ("And", Op::Infix(" ∧ ", 35, 36, 35)),
    ("Not", Op::Prefix("¬", 40)),
    ("Eq", Op::Infix(" = ", 50, 51, 51)),
    ("Ne", Op::Infix(" ≠ ", 50, 51, 51)),
    ("LE.le", Op::Infix(" ≤ ", 50, 51, 51)),
    ("LT.lt", Op::Infix(" < ", 50, 51, 51)),
    ("GE.ge", Op::Infix(" ≥ ", 50, 51, 51)),
    ("GT.gt", Op::Infix(" > ", 50, 51, 51)),
    ("Dvd.dvd", Op::Infix(" ∣ ", 50, 51, 51)),
    ("HasSubset.Subset", Op::Infix(" ⊆ ", 50, 51, 51)),
    ("Membership.mem", Op::Flipped(" ∈ ", 50, 51, 51)),
    ("HAdd.hAdd", Op::Infix(" + ", 65, 65, 66)),
    ("HSub.hSub", Op::Infix(" - ", 65, 65, 66)),
    ("HAppend.hAppend", Op::Infix(" ++ ", 65, 65, 66)),
    ("Union.union", Op::Infix(" ∪ ", 65, 65, 66)),
    ("List.cons", Op::Infix(" :: ", 67, 68, 67)),
    ("HMul.hMul", Op::Infix(" * ", 70, 70, 71)),
    ("HDiv.hDiv", Op::Infix(" / ", 70, 70, 71)),
    ("HMod.hMod", Op::Infix(" % ", 70, 70, 71)),
    ("Inter.inter", Op::Infix(" ∩ ", 70, 70, 71)),
    ("SDiff.sdiff", Op::Infix(" \\ ", 70, 70, 71)),
    ("HSMul.hSMul", Op::Infix(" • ", 73, 74, 73)),
    ("HPow.hPow", Op::Infix(" ^ ", 75, 76, 75)),
    ("Neg.neg", Op::Prefix("-", 75)),
    ("Function.comp", Op::Infix(" ∘ ", 90, 91, 90)),
    ("Prod", Op::Infix(" × ", 35, 36, 35)),
    ("Sum", Op::Infix(" ⊕ ", 30, 31, 30)),
    ("OfNat.ofNat", Op::Numeral),
    ("Exists", Op::Exists),
    ("outParam", Op::Marker),
    ("semiOutParam", Op::Marker),
];

impl Names {
    #[must_use]
    pub fn new(env: &Env) -> Self {
        let mut heads = FxHashSet::default();
        for &c in env.consts.keys() {
            let mut n = c;
            while let Name::Str(p, _) | Name::Num(p, _) = env.names[n] {
                if p == ANON {
                    break;
                }
                n = p;
            }
            heads.insert(n);
        }
        let ops = OPS
            .iter()
            .filter_map(|&(name, op)| Some((env.find_name(name)?, op)))
            .collect();
        Self(Arc::new(Known { heads, ops }))
    }
}

/// Prints the terms and declarations of an [`Env`].
#[derive(Debug)]
pub struct Printer<'e> {
    env: &'e Env,
    max: usize,
    pretty: bool,
    out: String,
    scope: Vec<String>,
    loose: FxHashMap<ExprId, u64>,
    names: Names,
}

/// Contexts, loosest first: a binder body, an arrow's domain, an application's argument.
/// The values are Lean's precedences, which the operators of [`OPS`] sit between.
const TOP: u16 = 0;
const DOMAIN: u16 = 26;
const ARG: u16 = 1024;

/// A step of printing a term, kept on a stack since terms can be deeper than the call stack.
enum Step {
    Expr(ExprId, u16),
    Level(LevelId, bool),
    Text(Cow<'static, str>),
    /// The rest of a run of binders, ending at `sep` with the scope back at `depth`.
    Binders {
        e: ExprId,
        lam: bool,
        sep: &'static str,
        depth: usize,
    },
    Bind(String),
    Unbind(usize),
}

const fn text(s: &'static str) -> Step {
    Step::Text(Cow::Borrowed(s))
}

/// Push `items` to print in order, in parentheses if `on`.
fn emit<const N: usize>(todo: &mut Vec<Step>, on: bool, items: [Step; N]) {
    if on {
        todo.push(text(")"));
    }
    todo.extend(items.into_iter().rev());
    if on {
        todo.push(text("("));
    }
}

impl<'e> Printer<'e> {
    /// A printer that stops each term after `max` characters, if not 0.
    #[must_use]
    pub fn new(env: &'e Env, max: usize) -> Self {
        Self::with(env, &Names::new(env), max)
    }

    #[must_use]
    pub fn with(env: &'e Env, names: &Names, max: usize) -> Self {
        Self {
            env,
            max,
            pretty: false,
            out: String::new(),
            scope: Vec::new(),
            loose: FxHashMap::default(),
            names: names.clone(),
        }
    }

    /// Print for reading: no universes, no implicit arguments, operators infix. See the
    /// module docs for what that gives up.
    #[must_use]
    pub const fn pretty(mut self) -> Self {
        self.pretty = true;
        self
    }

    /// A constant's name, without the module prefix of a private one when pretty.
    fn name(&self, n: NameId) -> String {
        let s = self.env.display(n);
        match s
            .strip_prefix("_private.")
            .and_then(|r| r.split_once(".0."))
        {
            Some((_, own)) if self.pretty => own.to_owned(),
            _ => s,
        }
    }

    /// The keyword, name, type and value of a constant, an inductive with its constructors.
    pub fn decl(&mut self, c: NameId) -> String {
        let env = self.env;
        let k = &env.consts[&c];
        let (word, value) = match &k.kind {
            Kind::Axiom => ("axiom", None),
            Kind::Defn(d) if d.hints == Hints::Abbrev => ("abbrev", Some(d.value)),
            Kind::Defn(d) => ("def", Some(d.value)),
            Kind::Thm(_) => ("theorem", None),
            Kind::Opaque(_) => ("opaque", None),
            Kind::Quot(_) => ("quot", None),
            Kind::Induct(_) => ("inductive", None),
            Kind::Ctor(_) => ("ctor", None),
            Kind::Rec(_) => ("recursor", None),
        };
        let mut s = format!("{word} {}", self.head(c));
        if let Some(v) = value {
            write!(s, " :=\n  {}", self.term(v)).expect("string");
        }
        if let Kind::Induct(i) = &k.kind {
            for &ctor in &i.ctors {
                write!(s, "\n| {}", self.head(ctor)).expect("string");
            }
        }
        s
    }

    /// `name.{universes} : type`.
    pub fn head(&mut self, c: NameId) -> String {
        let k = &self.env.consts[&c];
        let ps: Vec<String> = k
            .level_params
            .iter()
            .map(|&n| universe(self.env, n))
            .collect();
        let us = if ps.is_empty() || self.pretty {
            String::new()
        } else {
            format!(".{{{}}}", ps.join(", "))
        };
        format!("{}{us} : {}", self.name(c), self.term(k.ty))
    }

    pub fn term(&mut self, e: ExprId) -> String {
        self.out.clear();
        self.scope.clear();
        let mut todo = vec![Step::Expr(e, TOP)];
        while let Some(step) = todo.pop() {
            if self.max > 0 && self.out.len() > self.max {
                break;
            }
            self.step(step, &mut todo);
        }
        let mut s = mem::take(&mut self.out);
        if self.max > 0 && s.len() > self.max {
            let mut cut = self.max;
            while !s.is_char_boundary(cut) {
                cut -= 1;
            }
            s.truncate(cut);
            s.push_str(" ...[cut]");
        }
        s
    }

    /// Print what `step` can at once, pushing the rest to `todo` in reverse.
    fn step(&mut self, step: Step, todo: &mut Vec<Step>) {
        let env = self.env;
        let depth = self.scope.len();
        match step {
            Step::Text(s) => self.out.push_str(&s),
            Step::Bind(x) => self.scope.push(x),
            Step::Unbind(d) => self.scope.truncate(d),
            Step::Level(l, arg) => self.level(l, arg, todo),
            Step::Binders { e, lam, sep, depth } => {
                let Some((n, ty, body, bi)) = self.binder(e, lam) else {
                    self.out.push_str(sep);
                    return emit(todo, false, [Step::Expr(e, TOP), Step::Unbind(depth)]);
                };
                let x = self.fresh(n);
                let unnamed = self.pretty
                    && bi == Binder::InstImplicit
                    && matches!(env.names[n], Name::Num(..) | Name::Anon);
                let (l, r) = match bi {
                    Binder::Default => ("(", ")"),
                    Binder::Implicit => ("{", "}"),
                    Binder::StrictImplicit => ("⦃", "⦄"),
                    Binder::InstImplicit => ("[", "]"),
                };
                if unnamed {
                    write!(self.out, " {l}").expect("string");
                } else {
                    write!(self.out, " {l}{x} : ").expect("string");
                }
                let rest = Step::Binders {
                    e: body,
                    lam,
                    sep,
                    depth,
                };
                emit(
                    todo,
                    false,
                    [Step::Expr(ty, TOP), text(r), Step::Bind(x), rest],
                );
            }
            Step::Expr(e, prec) => match &env.exprs[e] {
                Expr::BVar(i) => {
                    match usize::try_from(*i)
                        .ok()
                        .and_then(|i| depth.checked_sub(i + 1))
                    {
                        Some(j) => self.out.push_str(&self.scope[j]),
                        None => write!(self.out, "#{i}").expect("string"),
                    }
                }
                Expr::Sort(l) => match env.levels[*l] {
                    Level::Zero => self.out.push_str("Prop"),
                    Level::Succ(u) if env.levels[u] == Level::Zero => self.out.push_str("Type"),
                    ref k => {
                        let (word, u) = match *k {
                            Level::Succ(u) => ("Type ", u),
                            _ => ("Sort ", *l),
                        };
                        emit(todo, prec >= ARG, [text(word), Step::Level(u, true)]);
                    }
                },
                Expr::Const(n, _) if self.pretty => {
                    let s = self.name(*n);
                    self.out.push_str(&s);
                }
                Expr::Const(n, us) => {
                    self.out.push_str(&env.display(*n));
                    if let Some((first, rest)) = env.univs[*us].0.split_first() {
                        self.out.push_str(".{");
                        todo.push(text("}"));
                        for &u in rest.iter().rev() {
                            todo.extend([Step::Level(u, false), text(", ")]);
                        }
                        todo.push(Step::Level(*first, false));
                    }
                }
                Expr::App(..) if self.pretty => self.apply(e, prec, todo),
                Expr::App(..) => {
                    let on = prec >= ARG;
                    if on {
                        todo.push(text(")"));
                    }
                    let mut f = e;
                    while let Expr::App(g, a) = env.exprs[f] {
                        todo.extend([Step::Expr(a, ARG), text(" ")]);
                        f = g;
                    }
                    todo.push(Step::Expr(f, ARG));
                    if on {
                        todo.push(text("("));
                    }
                }
                Expr::Pi(_, ty, body, bi) if *bi == Binder::Default && self.range(*body) == 0 => {
                    let items = [
                        Step::Expr(*ty, DOMAIN),
                        text(" → "),
                        Step::Bind(String::new()),
                        Step::Expr(*body, TOP),
                        Step::Unbind(depth),
                    ];
                    emit(todo, prec > TOP, items);
                }
                Expr::Lam(..) | Expr::Pi(..) => {
                    let lam = matches!(env.exprs[e], Expr::Lam(..));
                    let (word, sep) = if lam { ("fun", " => ") } else { ("∀", ", ") };
                    emit(
                        todo,
                        prec > TOP,
                        [text(word), Step::Binders { e, lam, sep, depth }],
                    );
                }
                Expr::Let(l) => {
                    let LetNode(n, ty, v, body, _) = **l;
                    let (ty, v, body) = (&ty, &v, &body);
                    let x = self.fresh(n);
                    let items = [
                        Step::Text(format!("let {x} : ").into()),
                        Step::Expr(*ty, TOP),
                        text(" := "),
                        Step::Expr(*v, TOP),
                        text("; "),
                        Step::Bind(x),
                        Step::Expr(*body, TOP),
                        Step::Unbind(depth),
                    ];
                    emit(todo, prec > TOP, items);
                }
                Expr::Nat(n) => write!(self.out, "{n}").expect("string"),
                Expr::Str(s) => quote(&mut self.out, s),
                Expr::Bytes(b) => {
                    self.out.push_str("0x");
                    b.iter()
                        .for_each(|b| write!(self.out, "{b:02x}").expect("string"));
                }
                Expr::Proj(_, i, x) => {
                    todo.extend([
                        Step::Text(format!(".{}", i + 1).into()),
                        Step::Expr(*x, ARG),
                    ]);
                }
            },
        }
    }

    /// An application without the arguments its head takes implicitly, as an operator if
    /// the head is one and has all its arguments.
    fn apply(&self, e: ExprId, prec: u16, todo: &mut Vec<Step>) {
        let env = self.env;
        let depth = self.scope.len();
        let mut args = Vec::new();
        let mut f = e;
        while let Expr::App(g, a) = env.exprs[f] {
            args.push(a);
            f = g;
        }
        args.reverse();
        let head = match env.exprs[f] {
            Expr::Const(n, _) => Some(n),
            _ => None,
        };
        if let Some(k) = head.and_then(|n| env.consts.get(&n)) {
            let mut ty = k.ty;
            args.retain(|_| match env.exprs[ty] {
                Expr::Pi(_, _, body, bi) => {
                    ty = body;
                    bi == Binder::Default
                }
                _ => true,
            });
        }
        let op = head.and_then(|n| self.names.0.ops.get(&n));
        match (op, args.as_slice()) {
            (Some(&Op::Infix(sym, level, l, r)), &[a, b]) => {
                let items = [Step::Expr(a, l), text(sym), Step::Expr(b, r)];
                emit(todo, prec > level, items);
            }
            (Some(&Op::Flipped(sym, level, l, r)), &[a, b]) => {
                let items = [Step::Expr(b, l), text(sym), Step::Expr(a, r)];
                emit(todo, prec > level, items);
            }
            (Some(&Op::Prefix(sym, level)), &[a]) => {
                emit(todo, prec > level, [text(sym), Step::Expr(a, level)]);
            }
            (Some(Op::Numeral), &[n]) if matches!(env.exprs[n], Expr::Nat(_)) => {
                todo.push(Step::Expr(n, prec));
            }
            (Some(Op::Exists), &[p]) if matches!(env.exprs[p], Expr::Lam(..)) => {
                let Expr::Lam(n, ty, body, _) = env.exprs[p] else {
                    unreachable!("matched")
                };
                let x = self.fresh(n);
                let items = [
                    Step::Text(format!("∃ {x} : ").into()),
                    Step::Expr(ty, TOP),
                    text(", "),
                    Step::Bind(x),
                    Step::Expr(body, TOP),
                    Step::Unbind(depth),
                ];
                emit(todo, prec > TOP, items);
            }
            (Some(Op::Marker), &[a]) => todo.push(Step::Expr(a, prec)),
            (_, []) => todo.push(Step::Expr(f, prec)),
            _ => {
                let on = prec >= ARG;
                if on {
                    todo.push(text(")"));
                }
                for &a in args.iter().rev() {
                    todo.extend([Step::Expr(a, ARG), text(" ")]);
                }
                todo.push(Step::Expr(f, ARG));
                if on {
                    todo.push(text("("));
                }
            }
        }
    }

    /// A universe, in parentheses if it is an `arg` of more than one token.
    fn level(&mut self, l: LevelId, arg: bool, todo: &mut Vec<Step>) {
        let env = self.env;
        let mut n = 0;
        let mut base = l;
        while let Level::Succ(u) = env.levels[base] {
            n += 1;
            base = u;
        }
        let plus = || Step::Text(format!(" + {n}").into());
        match env.levels[base] {
            Level::Zero => write!(self.out, "{n}").expect("string"),
            Level::Param(p) if n == 0 => self.out.push_str(&universe(env, p)),
            Level::Param(p) => emit(todo, arg, [Step::Text(universe(env, p).into()), plus()]),
            Level::Max(a, b) | Level::IMax(a, b) => {
                let word = if matches!(env.levels[base], Level::Max(..)) {
                    "max "
                } else {
                    "imax "
                };
                if n > 0 {
                    if arg {
                        todo.push(text(")"));
                    }
                    todo.push(plus());
                }
                let items = [
                    text(word),
                    Step::Level(a, true),
                    text(" "),
                    Step::Level(b, true),
                ];
                emit(todo, arg, items);
                if n > 0 && arg {
                    todo.push(text("("));
                }
            }
            Level::Succ(_) => unreachable!("peeled"),
        }
    }

    /// The binder at `e` if it continues a run of lambdas, or of dependent or non-default pis.
    fn binder(&mut self, e: ExprId, lam: bool) -> Option<(NameId, ExprId, ExprId, Binder)> {
        match self.env.exprs[e] {
            Expr::Lam(n, t, b, bi) if lam => Some((n, t, b, bi)),
            Expr::Pi(n, t, b, bi) if !lam && (bi != Binder::Default || self.range(b) > 0) => {
                Some((n, t, b, bi))
            }
            _ => None,
        }
    }

    /// One more than the largest loose bound variable of `e`, or 0 if it is closed.
    fn range(&mut self, e: ExprId) -> u64 {
        let mut todo = vec![(e, false)];
        while let Some((x, ready)) = todo.pop() {
            if self.loose.contains_key(&x) {
                continue;
            }
            let (subs, binds): (Vec<ExprId>, usize) = match self.env.exprs[x] {
                Expr::App(a, b) => (vec![a, b], 0),
                Expr::Lam(_, t, b, _) | Expr::Pi(_, t, b, _) => (vec![t, b], 1),
                Expr::Let(ref l) => (vec![l.1, l.2, l.3], 1),
                Expr::Proj(_, _, y) => (vec![y], 0),
                _ => (Vec::new(), 0),
            };
            if !ready && !subs.is_empty() {
                todo.push((x, true));
                todo.extend(subs.into_iter().map(|s| (s, false)));
                continue;
            }
            let last = subs.len().saturating_sub(binds);
            let r = match self.env.exprs[x] {
                Expr::BVar(i) => i + 1,
                _ => subs
                    .iter()
                    .enumerate()
                    .map(|(j, s)| {
                        let r = self.loose[s];
                        if j >= last {
                            r.saturating_sub(1)
                        } else {
                            r
                        }
                    })
                    .max()
                    .unwrap_or(0),
            };
            self.loose.insert(x, r);
        }
        self.loose[&e]
    }

    /// The binder's name without hygiene, as one component, distinct from every name in
    /// scope and from the first component of every constant, which it would shadow.
    fn fresh(&self, n: NameId) -> String {
        let env = self.env;
        let full = env.dotted(n);
        let base = full.split("._@").next().unwrap_or_default();
        let base = if base.is_empty() { "x" } else { base };
        let taken = |x: &str| {
            self.scope.iter().any(|s| *s == escape(x))
                || env
                    .names
                    .get(&Name::Str(ANON, x.into()))
                    .is_some_and(|h| self.names.0.heads.contains(&h))
        };
        let mut x = base.to_owned();
        let mut i = 1;
        while taken(&x) {
            x = format!("{base}_{i}");
            i += 1;
        }
        escape(&x).into_owned()
    }
}

/// A universe parameter's name, escaped also where universe syntax reads it as a word.
fn universe(env: &Env, p: NameId) -> String {
    let s = env.display(p);
    if matches!(s.as_str(), "max" | "imax") {
        format!("«{s}»")
    } else {
        s
    }
}

/// `s` as a Lean string literal.
fn quote(q: &mut String, s: &str) {
    q.push('"');
    for c in s.chars() {
        match c {
            '"' => q.push_str("\\\""),
            '\\' => q.push_str("\\\\"),
            '\n' => q.push_str("\\n"),
            '\t' => q.push_str("\\t"),
            '\r' => q.push_str("\\r"),
            c if c.is_control() => write!(q, "\\x{:02x}", u32::from(c)).expect("string"),
            c => q.push(c),
        }
    }
    q.push('"');
}
