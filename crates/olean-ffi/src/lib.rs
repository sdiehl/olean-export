//! C ABI over `olean-core`, the native half of the `olean` Python package.
//!
//! Every function reports failure by returning null and leaving a message for
//! [`olean_error`]. Strings and tables it returns are the caller's to free with
//! [`olean_string_free`] and [`olean_table_free`]. This is the one crate here with unsafe
//! code, all of it at the boundary.
#![allow(
    unsafe_code,
    clippy::missing_safety_doc,
    clippy::missing_panics_doc,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::many_single_char_names,
    clippy::redundant_pub_crate
)]

pub mod arrow;
mod tables;

use arrow::{ArrowArray, ArrowSchema, Col};
use olean_core::{
    search_path, Binder, Env, Expr, ExprId, Kind, Level, LevelId, Module, Names, Printer,
};
use serde_json::{json, Value};
use std::{
    cell::RefCell,
    ffi::{c_char, CStr, CString},
    panic::{catch_unwind, AssertUnwindSafe},
    path::PathBuf,
    ptr,
    sync::{Arc, OnceLock},
};
use tables::Rows;

type Res<T> = Result<T, Box<dyn std::error::Error>>;

/// A loaded library.
#[derive(Debug)]
pub struct Lib {
    env: Env,
    search: Vec<PathBuf>,
    rows: OnceLock<Rows>,
    names: OnceLock<Names>,
}

impl Lib {
    fn rows(&self) -> &Rows {
        self.rows.get_or_init(|| Rows::new(&self.env))
    }

    fn names(&self) -> &Names {
        self.names.get_or_init(|| Names::new(&self.env))
    }

    fn printer(&self, pretty: bool, max: usize) -> Printer<'_> {
        let p = Printer::with(&self.env, self.names(), max);
        if pretty {
            p.pretty()
        } else {
            p
        }
    }

    fn expr(&self, id: u32) -> Res<ExprId> {
        Ok(self.env.exprs.id(id as usize).ok_or("no such term")?)
    }
}

/// A table that can be exported as Arrow any number of times.
#[derive(Debug)]
pub struct Table(Arc<Col>);

thread_local! {
    static ERROR: RefCell<CString> = RefCell::new(CString::default());
}

/// Run `f`, turning an error or a panic into `None` and a message.
fn guard<T>(f: impl FnOnce() -> Res<T>) -> Option<T> {
    let message = match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(v)) => return Some(v),
        Ok(Err(e)) => e.to_string(),
        Err(_) => "internal error".to_owned(),
    };
    let message = CString::new(message.replace('\0', " ")).unwrap_or_default();
    ERROR.with(|e| *e.borrow_mut() = message);
    None
}

fn boxed<T>(f: impl FnOnce() -> Res<T>) -> *mut T {
    guard(f).map_or(ptr::null_mut(), |v| Box::into_raw(Box::new(v)))
}

fn string(f: impl FnOnce() -> Res<String>) -> *mut c_char {
    guard(|| Ok(CString::new(f()?)?)).map_or(ptr::null_mut(), CString::into_raw)
}

unsafe fn text<'a>(s: *const c_char) -> Res<&'a str> {
    if s.is_null() {
        return Err("null string".into());
    }
    Ok(CStr::from_ptr(s).to_str()?)
}

unsafe fn texts<'a>(items: *const *const c_char, n: usize) -> Res<Vec<&'a str>> {
    if n == 0 {
        return Ok(Vec::new());
    }
    if items.is_null() {
        return Err("null list".into());
    }
    std::slice::from_raw_parts(items, n)
        .iter()
        .map(|&s| text(s))
        .collect()
}

unsafe fn lib<'a>(l: *const Lib) -> Res<&'a Lib> {
    l.as_ref().ok_or_else(|| "null library".into())
}

/// The message of the last failure on this thread, valid until the next one.
#[no_mangle]
pub extern "C" fn olean_error() -> *const c_char {
    ERROR.with(|e| e.borrow().as_ptr())
}

#[no_mangle]
pub unsafe extern "C" fn olean_string_free(s: *mut c_char) {
    if !s.is_null() {
        drop(CString::from_raw(s));
    }
}

/// Read oleans from Lean releases this build does not know, for the whole process.
#[no_mangle]
pub extern "C" fn olean_allow_unknown_lean(yes: bool) {
    olean_core::allow_unknown_lean(yes);
}

/// Load `roots` and their imports from the directories of `search`, or from `LEAN_PATH`
/// if there are none.
#[no_mangle]
pub unsafe extern "C" fn olean_load(
    search: *const *const c_char,
    n_search: usize,
    roots: *const *const c_char,
    n_roots: usize,
) -> *mut Lib {
    boxed(|| {
        let mut search: Vec<PathBuf> = texts(search, n_search)?.iter().map(Into::into).collect();
        if search.is_empty() {
            search = search_path();
        }
        let env = Env::load(&search, &texts(roots, n_roots)?)?;
        Ok(Lib {
            env,
            search,
            rows: OnceLock::new(),
            names: OnceLock::new(),
        })
    })
}

#[no_mangle]
pub unsafe extern "C" fn olean_free(l: *mut Lib) {
    if !l.is_null() {
        drop(Box::from_raw(l));
    }
}

/// The Lean version that built the library.
#[no_mangle]
pub unsafe extern "C" fn olean_lean_version(l: *const Lib) -> *mut c_char {
    string(|| Ok(lib(l)?.env.header.version.clone()))
}

/// The number of declarations.
#[no_mangle]
pub unsafe extern "C" fn olean_len(l: *const Lib) -> usize {
    l.as_ref().map_or(0, |l| l.rows().order.len())
}

/// Whether the library declares `name`.
#[no_mangle]
pub unsafe extern "C" fn olean_contains(l: *const Lib, name: *const c_char) -> bool {
    guard(|| {
        let env = &lib(l)?.env;
        Ok(env
            .find_name(text(name)?)
            .is_some_and(|c| env.consts.contains_key(&c)))
    })
    .unwrap_or(false)
}

/// One row per declaration. `flags` adds columns: 1 for exact types, 2 for values. Each
/// printed term stops after `max` characters, if not 0.
#[no_mangle]
pub unsafe extern "C" fn olean_declarations(l: *const Lib, flags: u32, max: usize) -> *mut Table {
    boxed(|| Ok(Table(Arc::new(tables::declarations(lib(l)?, flags, max)?))))
}

/// One row per constant a declaration's type or value names, as row numbers of
/// `olean_declarations`.
#[no_mangle]
pub unsafe extern "C" fn olean_dependencies(l: *const Lib) -> *mut Table {
    boxed(|| Ok(Table(Arc::new(tables::dependencies(lib(l)?)))))
}

#[no_mangle]
pub unsafe extern "C" fn olean_modules(l: *const Lib) -> *mut Table {
    boxed(|| Ok(Table(Arc::new(tables::modules(lib(l)?)?))))
}

#[no_mangle]
pub unsafe extern "C" fn olean_imports(l: *const Lib) -> *mut Table {
    boxed(|| Ok(Table(Arc::new(tables::imports(lib(l)?)))))
}

/// The decoded environment extensions of one module of the library, as JSON.
#[no_mangle]
pub unsafe extern "C" fn olean_extensions(l: *const Lib, module: *const c_char) -> *mut c_char {
    string(|| {
        let x = tables::extensions(lib(l)?, text(module)?)?;
        Ok(serde_json::to_string(&x)?)
    })
}

/// The decoded environment extensions of the olean at `path`, as JSON.
#[no_mangle]
pub unsafe extern "C" fn olean_file_extensions(path: *const c_char) -> *mut c_char {
    string(|| {
        let x = Module::open(text(path)?.as_ref())?.decoded()?;
        Ok(serde_json::to_string(&x)?)
    })
}

fn level(env: &Env, l: LevelId) -> String {
    let (mut n, mut base) = (0, l);
    while let Level::Succ(u) = env.levels[base] {
        n += 1;
        base = u;
    }
    let plus = |s: String| if n == 0 { s } else { format!("{s}+{n}") };
    match env.levels[base] {
        Level::Zero => n.to_string(),
        Level::Param(p) => plus(env.display(p)),
        Level::Max(a, b) => plus(format!("(max {} {})", level(env, a), level(env, b))),
        Level::IMax(a, b) => plus(format!("(imax {} {})", level(env, a), level(env, b))),
        Level::Succ(_) => unreachable!("peeled"),
    }
}

/// A declaration as JSON, its type and value as term ids for `olean_expr`.
#[no_mangle]
pub unsafe extern "C" fn olean_declaration(l: *const Lib, name: *const c_char) -> *mut c_char {
    string(|| {
        let (lib, name) = (lib(l)?, text(name)?);
        let env = &lib.env;
        let unknown = || format!("unknown constant {name}");
        let c = env.find_name(name).ok_or_else(unknown)?;
        let k = env.consts.get(&c).ok_or_else(unknown)?;
        let row = lib.rows().index[&c] as usize;
        let id = |e: ExprId| e.index();
        let names = |ns: &[_]| ns.iter().map(|&n| env.display(n)).collect::<Vec<_>>();
        let mut v = json!({
            "name": env.display(c),
            "kind": tables::kind(&k.kind),
            "module": env.modules[lib.rows().module[row] as usize],
            "row": row,
            "universes": names(&k.level_params),
            "type": id(k.ty),
            "value": tables::value(&k.kind).map(id),
        });
        match &k.kind {
            Kind::Induct(i) => {
                v["constructors"] = json!(names(&i.ctors));
                v["params"] = json!(i.num_params);
                v["indices"] = json!(i.num_indices);
            }
            Kind::Ctor(c) => {
                v["inductive"] = json!(env.display(c.induct));
                v["params"] = json!(c.num_params);
                v["fields"] = json!(c.num_fields);
            }
            _ => {}
        }
        Ok(v.to_string())
    })
}

/// One node of a term as JSON, its subterms as ids.
#[no_mangle]
pub unsafe extern "C" fn olean_expr(l: *const Lib, id: u32) -> *mut c_char {
    string(|| {
        let lib = lib(l)?;
        let env = &lib.env;
        let ix = |e: ExprId| e.index();
        let binder = |b: Binder| match b {
            Binder::Default => "default",
            Binder::Implicit => "implicit",
            Binder::StrictImplicit => "strictImplicit",
            Binder::InstImplicit => "instImplicit",
        };
        let bind = |kind: &str, n, ty, body, b| {
            json!({"kind": kind, "name": env.display(n), "binder": binder(b),
                   "type": ix(ty), "body": ix(body)})
        };
        let v: Value = match &env.exprs[lib.expr(id)?] {
            Expr::BVar(i) => json!({"kind": "bvar", "index": i}),
            Expr::Sort(u) => json!({"kind": "sort", "level": level(env, *u)}),
            Expr::Const(n, us) => {
                let us: Vec<_> = env.univs[*us].0.iter().map(|&u| level(env, u)).collect();
                json!({"kind": "const", "name": env.display(*n), "levels": us})
            }
            Expr::App(f, a) => json!({"kind": "app", "fn": ix(*f), "arg": ix(*a)}),
            Expr::Lam(n, ty, body, b) => bind("lam", *n, *ty, *body, *b),
            Expr::Pi(n, ty, body, b) => bind("pi", *n, *ty, *body, *b),
            Expr::Let(l) => json!({"kind": "let", "name": env.display(l.0), "type": ix(l.1),
                                   "value": ix(l.2), "body": ix(l.3)}),
            Expr::Nat(n) => json!({"kind": "nat", "value": ***n}),
            Expr::Str(s) => json!({"kind": "str", "value": ***s}),
            Expr::Bytes(b) => json!({"kind": "bytes", "value": ***b}),
            Expr::Proj(s, i, x) => {
                json!({"kind": "proj", "struct": env.display(*s), "index": i, "expr": ix(*x)})
            }
        };
        Ok(v.to_string())
    })
}

/// A term as text, for reading if `pretty` and exactly otherwise.
#[no_mangle]
pub unsafe extern "C" fn olean_expr_str(
    l: *const Lib,
    id: u32,
    pretty: bool,
    max: usize,
) -> *mut c_char {
    string(|| {
        let lib = lib(l)?;
        Ok(lib.printer(pretty, max).term(lib.expr(id)?))
    })
}

/// The names of the constants a term mentions, as a JSON array.
#[no_mangle]
pub unsafe extern "C" fn olean_expr_constants(l: *const Lib, id: u32) -> *mut c_char {
    string(|| {
        let lib = lib(l)?;
        let mut names: Vec<_> = tables::mentioned(&lib.env, &[lib.expr(id)?])
            .into_iter()
            .map(|n| lib.env.display(n))
            .collect();
        names.sort_unstable();
        Ok(serde_json::to_string(&names)?)
    })
}

/// A declaration as text: keyword, name, type, and the value of a definition.
#[no_mangle]
pub unsafe extern "C" fn olean_declaration_str(
    l: *const Lib,
    name: *const c_char,
    pretty: bool,
    max: usize,
) -> *mut c_char {
    string(|| {
        let (lib, name) = (lib(l)?, text(name)?);
        let c = lib
            .env
            .find_name(name)
            .filter(|c| lib.env.consts.contains_key(c));
        let c = c.ok_or_else(|| format!("unknown constant {name}"))?;
        Ok(lib.printer(pretty, max).decl(c))
    })
}

#[no_mangle]
pub unsafe extern "C" fn olean_table_len(t: *const Table) -> usize {
    t.as_ref().map_or(0, |t| t.0.len())
}

/// A new `ArrowArray` over the table, to free with `olean_array_free`.
#[no_mangle]
pub unsafe extern "C" fn olean_table_array(t: *const Table) -> *mut ArrowArray {
    boxed(|| Ok(arrow::array(&t.as_ref().ok_or("null table")?.0)))
}

/// A new `ArrowSchema` for the table, to free with `olean_schema_free`.
#[no_mangle]
pub unsafe extern "C" fn olean_table_schema(t: *const Table) -> *mut ArrowSchema {
    boxed(|| Ok(arrow::schema(&t.as_ref().ok_or("null table")?.0)))
}

/// Release the array unless a consumer took it, and free the struct.
#[no_mangle]
pub unsafe extern "C" fn olean_array_free(a: *mut ArrowArray) {
    arrow::free_array(a);
}

#[no_mangle]
pub unsafe extern "C" fn olean_schema_free(s: *mut ArrowSchema) {
    arrow::free_schema(s);
}

#[no_mangle]
pub unsafe extern "C" fn olean_table_free(t: *mut Table) {
    if !t.is_null() {
        drop(Box::from_raw(t));
    }
}
