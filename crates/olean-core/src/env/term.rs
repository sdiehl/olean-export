use serde::{Deserialize, Serialize};
use std::{
    fmt,
    hash::{Hash, Hasher},
    marker::PhantomData,
};

/// The id of a `T` in its table.
#[derive(PartialEq, Eq, Hash)]
pub struct Id<T>(pub(super) u32, PhantomData<fn() -> T>);

impl<T> Id<T> {
    pub(super) const fn new(i: u32) -> Self {
        Self(i, PhantomData)
    }

    /// The id as an index, for arrays sized by a table's `bound`.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl<T> Clone for Id<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Id<T> {}

impl<T> fmt::Debug for Id<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}

pub type NameId = Id<Name>;

pub type LevelId = Id<Level>;

/// The id of an expression: an [`Id`], or 40 bits with the `wide-ids` feature.
#[cfg(not(feature = "wide-ids"))]
pub type ExprId = Id<Expr>;

/// The id of an expression. With `wide-ids` it is 40 bits, packed so that [`Expr`] stays
/// 16 bytes, where the default 32 bits stop a load at four billion distinct terms.
#[cfg(feature = "wide-ids")]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExprId([u8; 5]);

#[cfg(all(feature = "wide-ids", not(target_pointer_width = "64")))]
compile_error!("wide-ids needs a 64-bit target");

#[cfg(feature = "wide-ids")]
impl ExprId {
    /// The id as an index, for arrays sized by a table's `bound`.
    #[must_use]
    #[allow(clippy::cast_possible_truncation)]
    pub const fn index(self) -> usize {
        let [a, b, c, d, e] = self.0;
        u64::from_le_bytes([a, b, c, d, e, 0, 0, 0]) as usize
    }
}

#[cfg(feature = "wide-ids")]
impl fmt::Debug for ExprId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.index())
    }
}

/// The integer an expression id fits in: `u32`, or `u64` with the `wide-ids` feature. The
/// ids of an export are this wide too.
#[cfg(not(feature = "wide-ids"))]
pub type Ix = u32;
#[cfg(feature = "wide-ids")]
pub type Ix = u64;

/// How many expressions a load can hold. The decoder's memo keeps an id plus one and a
/// pending mark in an [`Ix`], so the last two values are not ids.
#[cfg(not(feature = "wide-ids"))]
pub(super) const EXPRS: usize = u32::MAX as usize - 1;
#[cfg(feature = "wide-ids")]
pub(super) const EXPRS: usize = (1 << 40) - 1;

/// An id as the integer a memo table keeps.
pub(super) trait Key: Copy {
    fn raw(self) -> Ix;
    fn of(i: Ix) -> Self;
}

#[cfg(not(feature = "wide-ids"))]
impl<T> Key for Id<T> {
    fn raw(self) -> Ix {
        self.0
    }

    fn of(i: Ix) -> Self {
        Self::new(i)
    }
}

#[cfg(feature = "wide-ids")]
impl<T> Key for Id<T> {
    fn raw(self) -> Ix {
        Ix::from(self.0)
    }

    fn of(i: Ix) -> Self {
        Self::new(u32::try_from(i).expect("the id of a name or level"))
    }
}

#[cfg(feature = "wide-ids")]
impl Key for ExprId {
    fn raw(self) -> Ix {
        self.index() as Ix
    }

    /// `i` is below [`EXPRS`], which the table checks before it hands out an id.
    fn of(i: Ix) -> Self {
        let [a, b, c, d, e, ..] = i.to_le_bytes();
        Self([a, b, c, d, e])
    }
}

/// Hash two ids at once.
#[cfg(not(feature = "wide-ids"))]
fn pair<H: Hasher>(h: &mut H, a: impl Key, b: impl Key) {
    h.write_u64(u64::from(a.raw()) << 32 | u64::from(b.raw()));
}

#[cfg(feature = "wide-ids")]
fn pair<H: Hasher>(h: &mut H, a: impl Key, b: impl Key) {
    h.write_u64(a.raw());
    h.write_u64(b.raw());
}

#[cfg(not(feature = "wide-ids"))]
fn single<H: Hasher>(h: &mut H, a: impl Key) {
    h.write_u32(a.raw());
}

#[cfg(feature = "wide-ids")]
fn single<H: Hasher>(h: &mut H, a: impl Key) {
    h.write_u64(a.raw());
}

/// The universe levels of a constant, interned so that a `Const` node holds only an id.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Univs(pub Box<[LevelId]>);

pub type UnivsId = Id<Univs>;

/// The name, type, value, body and `nondep` flag of a `let`, boxed to keep `Expr` at 16
/// bytes. The flag is always false before Lean 4.39, whose exporter is the first to keep it.
#[derive(Debug, Clone)]
pub struct LetNode(pub NameId, pub ExprId, pub ExprId, pub ExprId, pub bool);

pub const ANON: NameId = Id::new(0);

pub const ZERO: LevelId = Id::new(0);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Name {
    Anon,
    Str(NameId, Box<str>),
    Num(NameId, u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Binder {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

/// Equality and hashing ignore binder names and annotations, matching Lean's `BEq Expr`,
/// so terms that differ only there share one id, as they do in lean4export.
///
/// From Lean 4.39 on the exporter tells them apart, and so do the ids.
#[derive(Debug, Clone)]
pub enum Expr {
    BVar(u64),
    Sort(LevelId),
    Const(NameId, UnivsId),
    App(ExprId, ExprId),
    Lam(NameId, ExprId, ExprId, Binder),
    Pi(NameId, ExprId, ExprId, Binder),
    Let(Box<LetNode>),
    Nat(Box<Box<str>>),
    Str(Box<Box<str>>),
    Proj(NameId, u32, ExprId),
    /// A byte array literal, from Lean 4.38 on.
    Bytes(Box<Box<[u8]>>),
}

const _: () = assert!(std::mem::size_of::<Expr>() == 16);

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::BVar(a), Self::BVar(b)) => a == b,
            (Self::Sort(a), Self::Sort(b)) => a == b,
            (Self::Const(n, us), Self::Const(m, vs)) => n == m && us == vs,
            (Self::App(f, a), Self::App(g, b)) => f == g && a == b,
            (Self::Lam(_, t, b, _), Self::Lam(_, u, c, _))
            | (Self::Pi(_, t, b, _), Self::Pi(_, u, c, _)) => t == u && b == c,
            (Self::Let(x), Self::Let(y)) => x.1 == y.1 && x.2 == y.2 && x.3 == y.3 && x.4 == y.4,
            (Self::Nat(a), Self::Nat(b)) | (Self::Str(a), Self::Str(b)) => a == b,
            (Self::Bytes(a), Self::Bytes(b)) => a == b,
            (Self::Proj(n, i, x), Self::Proj(m, j, y)) => n == m && i == j && x == y,
            _ => false,
        }
    }
}

impl Eq for Expr {}

impl Hash for Expr {
    fn hash<H: Hasher>(&self, h: &mut H) {
        match self {
            Self::BVar(i) => h.write_u64(*i),
            Self::Sort(l) => h.write_u32(l.0),
            Self::Const(n, us) => {
                h.write_u32(n.0);
                h.write_u32(us.0);
            }
            Self::App(f, a) => pair(h, *f, *a),
            Self::Lam(_, t, b, _) | Self::Pi(_, t, b, _) => pair(h, *t, *b),
            Self::Let(l) => {
                pair(h, l.1, l.2);
                single(h, l.3);
            }
            Self::Nat(v) | Self::Str(v) => h.write(v.as_bytes()),
            Self::Bytes(v) => h.write(v),
            Self::Proj(n, i, x) => {
                pair(h, *n, *x);
                h.write_u64(u64::from(*i));
            }
        }
        h.write_u8(self.tag());
    }
}

impl Expr {
    /// Equality that also compares binder names and annotations, Lean's `Expr.equal`.
    pub(super) fn equal(&self, other: &Self) -> bool {
        self == other
            && match (self, other) {
                (Self::Lam(n, _, _, i), Self::Lam(m, _, _, j))
                | (Self::Pi(n, _, _, i), Self::Pi(m, _, _, j)) => n == m && i == j,
                (Self::Let(x), Self::Let(y)) => x.0 == y.0,
                _ => true,
            }
    }

    const fn tag(&self) -> u8 {
        match self {
            Self::BVar(_) => 0,
            Self::Sort(_) => 1,
            Self::Const(..) => 2,
            Self::App(..) => 3,
            Self::Lam(..) => 4,
            Self::Pi(..) => 5,
            Self::Let(..) => 6,
            Self::Nat(_) => 7,
            Self::Str(_) => 8,
            Self::Proj(..) => 9,
            Self::Bytes(_) => 10,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

#[derive(Debug)]
pub struct Rule {
    pub ctor: NameId,
    pub nfields: u64,
    pub rhs: ExprId,
}

#[derive(Debug)]
pub struct Defn {
    pub value: ExprId,
    pub hints: Hints,
    pub all: Vec<NameId>,
}

/// The value of an opaque constant.
#[derive(Debug)]
pub struct Body {
    pub value: ExprId,
    pub all: Vec<NameId>,
}

/// A theorem. Its value is `None` when [`crate::Env::load_cone`] did not need it.
#[derive(Debug)]
pub struct Theorem {
    pub value: Option<ExprId>,
    pub all: Vec<NameId>,
}

#[derive(Debug)]
pub struct Inductive {
    pub num_params: u64,
    pub num_indices: u64,
    pub all: Vec<NameId>,
    pub ctors: Vec<NameId>,
    pub num_nested: u64,
    pub is_rec: bool,
    /// Always false from Lean 4.38 on, which no longer records it.
    pub is_reflexive: bool,
    /// What the kernel computed for the type, from Lean 4.38 on.
    pub flags: Option<IndFlags>,
}

#[derive(Debug)]
pub struct Ctor {
    pub induct: NameId,
    pub cidx: u64,
    pub num_params: u64,
    pub num_fields: u64,
}

#[derive(Debug)]
pub struct Rec {
    pub all: Vec<NameId>,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub rules: Vec<Rule>,
    pub k: bool,
}

#[derive(Debug)]
pub enum Kind {
    Axiom,
    Defn(Defn),
    Thm(Theorem),
    Opaque(Body),
    Quot(QuotKind),
    Induct(Inductive),
    Ctor(Ctor),
    Rec(Rec),
}

/// A declaration the kernel would accept. Unsafe and partial ones are dropped at load time.
#[derive(Debug)]
pub struct Const {
    pub name: NameId,
    pub level_params: Vec<NameId>,
    pub ty: ExprId,
    pub kind: Kind,
}

/// The per-type facts format 3.2.0 adds, as the exporting kernel computed them.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
#[allow(clippy::struct_excessive_bools)]
pub struct IndFlags {
    pub is_impredicative: bool,
    pub is_k: bool,
    pub has_projections: bool,
    pub has_eta: bool,
    pub has_large_elim: bool,
}

impl IndFlags {
    /// Bits 0 to 4 in field order.
    #[must_use]
    pub const fn bits(self) -> u8 {
        self.is_impredicative as u8
            | (self.is_k as u8) << 1
            | (self.has_projections as u8) << 2
            | (self.has_eta as u8) << 3
            | (self.has_large_elim as u8) << 4
    }

    /// The flags of [`Self::bits`], or `None` if a higher bit is set.
    #[must_use]
    pub const fn from_bits(b: u8) -> Option<Self> {
        if b >> 5 != 0 {
            return None;
        }
        Some(Self {
            is_impredicative: b & 1 != 0,
            is_k: b & 2 != 0,
            has_projections: b & 4 != 0,
            has_eta: b & 8 != 0,
            has_large_elim: b & 16 != 0,
        })
    }
}
