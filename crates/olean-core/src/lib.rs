//! Read Lean 4 `.olean` files without starting Lean.
//!
//! - [`Env`] loads modules with their imports and decodes declarations on demand into
//!   [`Expr`] terms.
//! - [`Module`] opens one olean: its [`extension`] data (docstrings, source ranges,
//!   attributes, structures) and every other object it holds, as a checked [`Obj`].
//! - [`Summary`] is the header, imports and constant list alone.
//! - [`Printer`] writes terms as text, exactly or for reading.
//!
//! A file is refused unless its Lean version is in [`SUPPORTED`] or [`allow_unknown_lean`]
//! is on. Malformed input is an [`Error`], never a panic or undefined behaviour, with one
//! caveat: with the default `mmap` feature a file must not be rewritten while it is open.
//!
//! Without `mmap` the crate has no unsafe code, and [`Module::from_bytes`] reads an olean
//! already in memory. That much runs on wasm; [`Env`] needs threads and does not yet.
//!
//! The `olean-export` crate builds on this one to write the lean4export stream.
#![allow(
    clippy::missing_errors_doc,
    clippy::redundant_pub_crate,
    clippy::too_many_lines,
    clippy::missing_panics_doc,
    clippy::module_name_repetitions,
    clippy::similar_names,
    clippy::many_single_char_names
)]

mod env;
mod error;
pub mod extension;
mod inspect;
pub mod object;
mod olean;
mod print;

pub use env::{
    project_path, resolve, search_path, Binder, Body, Const, Ctor, Defn, Env, Expr, ExprId, Exprs,
    Graph, Hints, Id, IndFlags, Inductive, Ix, Kind, LetNode, Level, LevelId, Name, NameId, Node,
    QuotKind, Rec, Refs, Reload, Rule, Shape, Table, Theorem, Univs, UnivsId, ANON, ZERO,
};
pub use error::{Error, Result};
pub use extension::Extensions;
pub use inspect::{Decl, Import, Section, Summary};
pub use object::{Module, Obj};
pub use olean::{allow_unknown_lean, allows_unknown_lean, Header, FORMATS, SUPPORTED};
pub use print::{Names, Printer};

/// What `olean-export` needs beyond the public API. Not covered by semver.
#[doc(hidden)]
pub mod internal {
    pub use crate::{
        env::{escape, hash, Builtins, Dep, Depth, Family},
        error::{at, corrupt},
        olean::{is_scalar, small_nat, Image},
    };
}
