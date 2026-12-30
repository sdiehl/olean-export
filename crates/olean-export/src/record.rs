//! One line of the export stream with every reference resolved to an output id. The
//! traversal in [`crate::Exporter`] produces these and every output format consumes them.
//!
//! The derived serde layout is also the blean format (see [`crate::blean`]), so variant
//! and field order are part of the format and must not change. [`IndType::flags`] is the
//! one field outside it, which blean writes after the record.

use crate::error::{corrupt, Error, Result};
pub use olean_core::IndFlags;
use olean_core::{Binder, Hints, Ix, QuotKind};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;

/// Ids are implicit: names and levels count from 1 (0 is the anonymous name and the zero
/// level), expressions from 0, each in record order. Records only refer to earlier ones.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Record<'a> {
    /// The `meta` object as JSON. Always first.
    Meta(#[serde(borrow)] Cow<'a, str>),
    NameStr {
        pre: Ix,
        #[serde(borrow)]
        str: Cow<'a, str>,
    },
    NameNum {
        pre: Ix,
        i: u64,
    },
    Succ(Ix),
    Max(Ix, Ix),
    IMax(Ix, Ix),
    Param(Ix),
    BVar(u64),
    Sort(Ix),
    Const {
        name: Ix,
        us: Vec<Ix>,
    },
    App {
        fun: Ix,
        arg: Ix,
    },
    Lam(Binding),
    Pi(Binding),
    Let {
        name: Ix,
        ty: Ix,
        value: Ix,
        body: Ix,
        nondep: bool,
    },
    /// Decimal digits.
    Nat(#[serde(borrow)] Cow<'a, str>),
    Str(#[serde(borrow)] Cow<'a, str>),
    Proj {
        type_name: Ix,
        idx: u64,
        struct_: Ix,
    },
    /// lean4export's metadata wrapper, which kernels read as the wrapped term.
    MData(Ix),
    Decl(Decl),
    /// Always last.
    End(Counts),
    /// A byte array literal, from format 3.2.0 on. Declared last to keep the blean tags.
    Bytes(#[serde(borrow)] Cow<'a, [u8]>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Binding {
    pub info: Binder,
    pub name: Ix,
    pub ty: Ix,
    pub body: Ix,
}

/// Records written so far for each table, which is also the next id each hands out. Fixed
/// width on the wire, so a blean file ends with these as three little-endian integers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counts {
    #[serde(with = "postcard::fixint::le")]
    pub names: Ix,
    #[serde(with = "postcard::fixint::le")]
    pub levels: Ix,
    #[serde(with = "postcard::fixint::le")]
    pub exprs: Ix,
}

impl Default for Counts {
    fn default() -> Self {
        Self {
            names: 1,
            levels: 1,
            exprs: 0,
        }
    }
}

impl Record<'_> {
    /// Which table the record adds to, if any.
    #[must_use]
    pub const fn table(&self) -> Option<Table> {
        match self {
            Self::NameStr { .. } | Self::NameNum { .. } => Some(Table::Names),
            Self::Succ(_) | Self::Max(..) | Self::IMax(..) | Self::Param(_) => Some(Table::Levels),
            Self::Meta(_) | Self::Decl(_) | Self::End(_) => None,
            _ => Some(Table::Exprs),
        }
    }
}

impl Record<'_> {
    /// Rewrite every id the record refers to with `f`, given the table it points into.
    pub fn map_ids(&mut self, f: &impl Fn(Table, Ix) -> Ix) {
        let n = |x: &mut Ix| *x = f(Table::Names, *x);
        let l = |x: &mut Ix| *x = f(Table::Levels, *x);
        let e = |x: &mut Ix| *x = f(Table::Exprs, *x);
        let head = |h: &mut Head| {
            n(&mut h.name);
            h.level_params.iter_mut().for_each(n);
            e(&mut h.ty);
        };
        match self {
            Self::Meta(_)
            | Self::BVar(_)
            | Self::Nat(_)
            | Self::Str(_)
            | Self::Bytes(_)
            | Self::End(_) => {}
            Self::NameStr { pre, .. } | Self::NameNum { pre, .. } => n(pre),
            Self::Succ(a) | Self::Sort(a) => l(a),
            Self::Max(a, b) | Self::IMax(a, b) => {
                l(a);
                l(b);
            }
            Self::Param(p) => n(p),
            Self::Const { name, us } => {
                n(name);
                us.iter_mut().for_each(l);
            }
            Self::App { fun, arg } => {
                e(fun);
                e(arg);
            }
            Self::Lam(b) | Self::Pi(b) => {
                n(&mut b.name);
                e(&mut b.ty);
                e(&mut b.body);
            }
            Self::Let {
                name,
                ty,
                value,
                body,
                ..
            } => {
                n(name);
                e(ty);
                e(value);
                e(body);
            }
            Self::Proj {
                type_name, struct_, ..
            } => {
                n(type_name);
                e(struct_);
            }
            Self::MData(x) => e(x),
            Self::Decl(d) => match d {
                Decl::Axiom { head: h, all, .. } => {
                    head(h);
                    all.iter_mut().flatten().for_each(n);
                }
                Decl::Def {
                    head: h,
                    value,
                    all,
                    ..
                }
                | Decl::Thm {
                    head: h,
                    value,
                    all,
                } => {
                    head(h);
                    e(value);
                    all.iter_mut().for_each(n);
                }
                Decl::Opaque {
                    head: h,
                    value,
                    all,
                    ..
                } => {
                    head(h);
                    e(value);
                    all.iter_mut().flatten().for_each(n);
                }
                Decl::Quot { head: h, .. } => head(h),
                Decl::Inductive { types, ctors, recs } => {
                    for t in types {
                        head(&mut t.head);
                        t.all.iter_mut().for_each(n);
                        t.ctors.iter_mut().for_each(n);
                    }
                    for c in ctors {
                        head(&mut c.head);
                        n(&mut c.induct);
                    }
                    for r in recs {
                        head(&mut r.head);
                        r.all.iter_mut().for_each(n);
                        for rule in &mut r.rules {
                            n(&mut rule.ctor);
                            e(&mut rule.rhs);
                        }
                    }
                }
            },
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Table {
    Names,
    Levels,
    Exprs,
}

/// The error for an export with more records of one kind than ids.
pub(crate) fn too_many() -> Error {
    corrupt(if size_of::<Ix>() == 4 {
        "more than 2^32 names, levels or expressions: export a cone or per module, or build with wide-ids"
    } else {
        "more names, levels or expressions than 64-bit ids"
    })
}

impl Counts {
    /// Take the id of `r` if it defines a name, level or expression. Fails rather than
    /// wrap once a table is past the `Ix` ids of the format.
    pub fn assign(&mut self, r: &Record<'_>) -> Result<Option<Ix>> {
        let Some(table) = r.table() else {
            return Ok(None);
        };
        let next = match table {
            Table::Names => &mut self.names,
            Table::Levels => &mut self.levels,
            Table::Exprs => &mut self.exprs,
        };
        let id = *next;
        *next = id.checked_add(1).ok_or_else(too_many)?;
        Ok(Some(id))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Safety {
    Safe,
    Unsafe,
    Partial,
}

/// The fields every declaration starts with.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Head {
    pub name: Ix,
    pub level_params: Vec<Ix>,
    pub ty: Ix,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Decl {
    /// `all` is never written by olean-export, but some lean4export versions write it.
    Axiom {
        head: Head,
        is_unsafe: bool,
        all: Option<Vec<Ix>>,
    },
    Def {
        head: Head,
        value: Ix,
        hints: Hints,
        safety: Safety,
        all: Vec<Ix>,
    },
    Thm {
        head: Head,
        value: Ix,
        all: Vec<Ix>,
    },
    Opaque {
        head: Head,
        value: Ix,
        is_unsafe: bool,
        all: Option<Vec<Ix>>,
    },
    Quot {
        head: Head,
        kind: QuotKind,
    },
    Inductive {
        types: Vec<IndType>,
        ctors: Vec<IndCtor>,
        recs: Vec<IndRec>,
    },
}

impl Decl {
    /// The declared name, the first type's for an inductive block.
    #[must_use]
    pub fn name(&self) -> Option<Ix> {
        match self {
            Self::Axiom { head, .. }
            | Self::Def { head, .. }
            | Self::Thm { head, .. }
            | Self::Opaque { head, .. }
            | Self::Quot { head, .. } => Some(head.name),
            Self::Inductive { types, .. } => types.first().map(|t| t.head.name),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndType {
    pub head: Head,
    pub is_unsafe: bool,
    pub num_params: u64,
    pub num_indices: u64,
    pub all: Vec<Ix>,
    pub ctors: Vec<Ix>,
    pub num_nested: u64,
    pub is_rec: bool,
    /// Not written from format 3.2.0 on.
    pub is_reflexive: bool,
    /// Written from format 3.2.0 on, `None` before.
    #[serde(skip)]
    pub flags: Option<IndFlags>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndCtor {
    pub head: Head,
    pub is_unsafe: bool,
    pub induct: Ix,
    pub cidx: u64,
    pub num_params: u64,
    pub num_fields: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndRec {
    pub head: Head,
    pub is_unsafe: bool,
    pub all: Vec<Ix>,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub rules: Vec<IndRule>,
    pub k: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndRule {
    pub ctor: Ix,
    pub nfields: u64,
    pub rhs: Ix,
}

/// A destination for records. `id` is the id `r` defines, if it defines a name, level or
/// expression; ids count from where the stream started, also across a resumed export.
pub trait Sink {
    type Output;
    fn record(&mut self, id: Option<Ix>, r: &Record<'_>) -> Result<()>;
    fn finish(self) -> Result<Self::Output>;
}
