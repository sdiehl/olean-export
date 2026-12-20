//! The tables a library is read as: declarations, dependency edges, modules, imports.

use crate::{arrow::Col, Lib, Res};
use olean_core::{
    extension::{Extensions, Reducibility, SimpRule},
    resolve, Env, Expr, ExprId, Kind, Module, NameId, Printer,
};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Also print each type exactly, as the kernel sees it.
pub(crate) const EXACT: u32 = 1;
/// Also print the values of definitions and theorems.
pub(crate) const VALUES: u32 = 2;

/// The constants of a library in load order, one row each.
#[derive(Debug)]
pub(crate) struct Rows {
    pub(crate) order: Vec<NameId>,
    pub(crate) module: Vec<u32>,
    pub(crate) index: FxHashMap<NameId, u32>,
}

impl Rows {
    pub(crate) fn new(env: &Env) -> Self {
        let mut rows = Self {
            order: Vec::new(),
            module: Vec::new(),
            index: FxHashMap::default(),
        };
        for m in 0..env.modules.len() {
            for &c in env.module_consts(m) {
                // a constant two modules both declare keeps its first row
                let row = rows.order.len() as u32;
                if rows.index.try_insert_first(c, row) {
                    rows.order.push(c);
                    rows.module.push(m as u32);
                }
            }
        }
        rows
    }
}

trait TryInsert {
    fn try_insert_first(&mut self, k: NameId, v: u32) -> bool;
}

impl TryInsert for FxHashMap<NameId, u32> {
    fn try_insert_first(&mut self, k: NameId, v: u32) -> bool {
        let fresh = !self.contains_key(&k);
        if fresh {
            self.insert(k, v);
        }
        fresh
    }
}

pub(crate) const fn kind(k: &Kind) -> &'static str {
    match k {
        Kind::Axiom => "axiom",
        Kind::Defn(_) => "def",
        Kind::Thm(_) => "theorem",
        Kind::Opaque(_) => "opaque",
        Kind::Quot(_) => "quot",
        Kind::Induct(_) => "inductive",
        Kind::Ctor(_) => "ctor",
        Kind::Rec(_) => "recursor",
    }
}

pub(crate) const fn value(k: &Kind) -> Option<ExprId> {
    match k {
        Kind::Defn(d) => Some(d.value),
        Kind::Opaque(b) => Some(b.value),
        Kind::Thm(t) => t.value,
        _ => None,
    }
}

const fn reducibility(r: Reducibility) -> &'static str {
    match r {
        Reducibility::Reducible => "reducible",
        Reducibility::Semireducible => "semireducible",
        Reducibility::Irreducible => "irreducible",
        Reducibility::ImplicitReducible => "implicitReducible",
        Reducibility::InstanceReducible => "instanceReducible",
        _ => "other",
    }
}

pub(crate) fn extensions(lib: &Lib, module: &str) -> Res<Extensions> {
    Ok(Module::open(&resolve(&lib.search, module)?)?.decoded()?)
}

/// What the environment extensions say about each row.
struct Marks {
    doc: Vec<Option<String>>,
    line: Vec<Option<u32>>,
    end_line: Vec<Option<u32>>,
    reducibility: Vec<Option<&'static str>>,
    flags: [Vec<bool>; 7],
}

const FLAGS: [&str; 7] = [
    "simp",
    "instance",
    "class",
    "structure",
    "protected",
    "noncomputable",
    "deprecated",
];

fn marks(lib: &Lib) -> Res<Marks> {
    let (env, rows) = (&lib.env, lib.rows());
    let n = rows.order.len();
    let mut m = Marks {
        doc: vec![None; n],
        line: vec![None; n],
        end_line: vec![None; n],
        reducibility: vec![None; n],
        flags: std::array::from_fn(|_| vec![false; n]),
    };
    let all: Vec<Extensions> = env
        .modules
        .par_iter()
        .map(|module| extensions(lib, module).map_err(|e| e.to_string()))
        .collect::<Result<_, _>>()?;
    let row = |name: &str| Some(*rows.index.get(&env.find_name(name)?)? as usize);
    let line = |n: u64| u32::try_from(n).ok();
    for x in all {
        for (name, doc) in x.docstrings {
            if let Some(r) = row(&name) {
                m.doc[r] = Some(doc);
            }
        }
        for d in &x.ranges {
            if let Some(r) = row(&d.name) {
                m.line[r] = line(d.range.start.line);
                m.end_line[r] = line(d.range.end.line);
            }
        }
        for (name, k) in &x.reducibility {
            if let Some(r) = row(name) {
                m.reducibility[r] = Some(reducibility(*k));
            }
        }
        let simp = x.simp.iter().map(|s| match &s.rule {
            SimpRule::Lemma { name, .. }
            | SimpRule::Unfold(name)
            | SimpRule::UnfoldWith(name, _) => name.as_str(),
            _ => "",
        });
        let names: [Vec<&str>; 7] = [
            simp.collect(),
            x.instances
                .iter()
                .filter_map(|i| i.name.as_deref())
                .collect(),
            x.classes.iter().map(|c| c.name.as_str()).collect(),
            x.structures.iter().map(|s| s.name.as_str()).collect(),
            x.protected.iter().map(String::as_str).collect(),
            x.noncomputable.iter().map(String::as_str).collect(),
            x.deprecated.iter().map(|d| d.name.as_str()).collect(),
        ];
        for (flag, names) in m.flags.iter_mut().zip(names) {
            for r in names.into_iter().filter_map(row) {
                flag[r] = true;
            }
        }
    }
    Ok(m)
}

pub(crate) fn declarations(lib: &Lib, flags: u32, max: usize) -> Res<Col> {
    let (env, rows) = (&lib.env, lib.rows());
    let names = lib.names();
    let printed = |pretty: bool, term: fn(&Kind, ExprId) -> Option<ExprId>| {
        let new = || {
            let p = Printer::with(env, names, max);
            if pretty {
                p.pretty()
            } else {
                p
            }
        };
        rows.order
            .par_iter()
            .map_init(new, |p, c| {
                let k = &env.consts[c];
                term(&k.kind, k.ty).map(|e| p.term(e))
            })
            .collect::<Vec<Option<String>>>()
    };
    let consts = || rows.order.iter().map(|c| &env.consts[c]);
    let name: Vec<_> = rows.order.iter().map(|&c| Some(env.display(c))).collect();
    let module: Vec<_> = rows
        .module
        .iter()
        .map(|&m| Some(env.modules[m as usize].as_str()))
        .collect();
    let kinds: Vec<_> = consts().map(|k| Some(kind(&k.kind))).collect();
    let universes: Vec<_> = consts()
        .map(|k| Some(k.level_params.len() as u32))
        .collect();
    let internal: Vec<_> = rows.order.iter().map(|&c| env.is_internal(c)).collect();
    let marks = marks(lib)?;
    let mut cols = vec![
        Col::strs("name", &name),
        Col::strs("module", &module),
        Col::strs("kind", &kinds),
        Col::strs("type", &printed(true, |_, ty| Some(ty))),
    ];
    if flags & EXACT != 0 {
        cols.push(Col::strs("type_exact", &printed(false, |_, ty| Some(ty))));
    }
    if flags & VALUES != 0 {
        cols.push(Col::strs("value", &printed(true, |k, _| value(k))));
    }
    cols.extend([
        Col::strs("doc", &marks.doc),
        Col::u32s("line", &marks.line),
        Col::u32s("end_line", &marks.end_line),
        Col::u32s("universes", &universes),
        Col::bools("internal", &internal),
        Col::strs("reducibility", &marks.reducibility),
    ]);
    cols.extend(
        FLAGS
            .iter()
            .zip(&marks.flags)
            .map(|(f, v)| Col::bools(f, v)),
    );
    Ok(Col::table(cols))
}

/// The constants `roots` name, each once.
pub(crate) fn mentioned(env: &Env, roots: &[ExprId]) -> Vec<NameId> {
    let mut seen: FxHashSet<ExprId> = FxHashSet::default();
    let mut out = FxHashSet::default();
    let mut todo = roots.to_vec();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match &env.exprs[e] {
            Expr::Const(n, _) => {
                out.insert(*n);
            }
            Expr::App(a, b) | Expr::Lam(_, a, b, _) | Expr::Pi(_, a, b, _) => todo.extend([*a, *b]),
            Expr::Let(l) => todo.extend([l.1, l.2, l.3]),
            Expr::Proj(s, _, x) => {
                out.insert(*s);
                todo.push(*x);
            }
            _ => {}
        }
    }
    out.into_iter().collect()
}

/// An edge for each constant a declaration's type or value names, as rows of
/// [`declarations`]. A recursor's value is its rules.
pub(crate) fn dependencies(lib: &Lib) -> Col {
    let (env, rows) = (&lib.env, lib.rows());
    let edges: Vec<Vec<(u32, bool, bool)>> = rows
        .order
        .par_iter()
        .map(|c| {
            let k = &env.consts[c];
            let body: Vec<ExprId> = match &k.kind {
                Kind::Rec(r) => r.rules.iter().map(|r| r.rhs).collect(),
                other => value(other).into_iter().collect(),
            };
            let mut to: FxHashMap<u32, (bool, bool)> = FxHashMap::default();
            for n in mentioned(env, &[k.ty]) {
                if let Some(&r) = rows.index.get(&n) {
                    to.entry(r).or_default().0 = true;
                }
            }
            for n in mentioned(env, &body) {
                if let Some(&r) = rows.index.get(&n) {
                    to.entry(r).or_default().1 = true;
                }
            }
            let mut out: Vec<_> = to.into_iter().map(|(r, (t, v))| (r, t, v)).collect();
            out.sort_unstable();
            out
        })
        .collect();
    let flat = || {
        edges
            .iter()
            .enumerate()
            .flat_map(|(s, es)| es.iter().map(move |e| (s, e)))
    };
    let source: Vec<_> = flat().map(|(s, _)| Some(s as u32)).collect();
    let target: Vec<_> = flat().map(|(_, e)| Some(e.0)).collect();
    let in_type: Vec<_> = flat().map(|(_, e)| e.1).collect();
    let in_value: Vec<_> = flat().map(|(_, e)| e.2).collect();
    Col::table(vec![
        Col::u32s("source", &source),
        Col::u32s("target", &target),
        Col::bools("in_type", &in_type),
        Col::bools("in_value", &in_value),
    ])
}

pub(crate) fn modules(lib: &Lib) -> Res<Col> {
    let env = &lib.env;
    let name: Vec<_> = env.modules.iter().map(Some).collect();
    let path = env
        .modules
        .iter()
        .map(|m| {
            Ok(Some(
                resolve(&lib.search, m)?.to_string_lossy().into_owned(),
            ))
        })
        .collect::<Res<Vec<_>>>()?;
    let count: Vec<_> = (0..env.modules.len())
        .map(|m| Some(env.module_consts(m).len() as u32))
        .collect();
    Ok(Col::table(vec![
        Col::strs("module", &name),
        Col::strs("path", &path),
        Col::u32s("declarations", &count),
    ]))
}

pub(crate) fn imports(lib: &Lib) -> Col {
    let env = &lib.env;
    let pairs = || {
        env.modules
            .iter()
            .zip(&env.imports)
            .flat_map(|(m, is)| is.iter().map(move |i| (m, &i.module)))
    };
    let module: Vec<_> = pairs().map(|p| Some(p.0)).collect();
    let import: Vec<_> = pairs().map(|p| Some(p.1)).collect();
    Col::table(vec![
        Col::strs("module", &module),
        Col::strs("import", &import),
    ])
}
