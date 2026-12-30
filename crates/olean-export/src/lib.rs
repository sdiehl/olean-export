//! Read Lean 4 `.olean` files without starting Lean.
//!
//! - [`Env`] loads modules with their imports and decodes declarations on demand, into
//!   [`Expr`] terms or through an [`Exporter`] as the lean4export stream, NDJSON or blean.
//! - [`Module`] opens one olean: its [`extension`] data (docstrings, source ranges,
//!   attributes, structures) and every other object it holds, as a checked [`Obj`].
//! - [`Summary`] is the header, imports and constant list alone.
//!
//! A file is refused unless its Lean version is in [`SUPPORTED`] or [`allow_unknown_lean`]
//! is on. Malformed input is an [`Error`], never a panic or undefined behaviour, with one
//! caveat: with the default `mmap` feature a file must not be rewritten while it is open.
//!
//! Without `mmap` the crate has no unsafe code, and [`Module::from_bytes`] reads an olean
//! already in memory. That much runs on wasm; [`Env`] needs threads and does not yet.
//!
//! Output is checked against the official exporter with `just conform`, up to record order
//! and id numbering, which is what [`compare()`] decides.
#![cfg_attr(
    feature = "wide-ids",
    allow(
        clippy::cast_possible_truncation,
        clippy::useless_conversion,
        reason = "ids are u64 and the target is 64-bit"
    )
)]
#![allow(
    clippy::missing_errors_doc,
    clippy::redundant_pub_crate,
    clippy::too_many_lines,
    clippy::missing_panics_doc,
    clippy::module_name_repetitions,
    clippy::similar_names,
    clippy::many_single_char_names
)]

pub mod accepted;
pub mod audit;
pub mod blean;
pub mod compare;
mod error;
mod export;
pub mod info;
pub mod join;
pub mod key;
pub mod ndjson;
pub mod record;
pub mod statement;
pub mod zst;

pub use compare::{compare, Diff};
pub use export::{Exporter, Mark};
pub use info::Info;
pub use olean_core::*;
pub use record::{Counts, Record, Sink};
pub use zst::read;
