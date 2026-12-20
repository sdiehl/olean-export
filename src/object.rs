//! The objects of an olean as Lean laid them out, for reading what this crate has no decoder
//! for: environment extensions, compiler IR, anything a `ModuleData` reaches.
//!
//! An olean is a dump of Lean's heap, so an [`Obj`] is one runtime object and its meaning
//! comes from the Lean structure it was. Constructors hold their fields in declaration order
//! with the scalar ones (`Bool`, `UInt8` to `UInt64`, `Float`) moved to [`Obj::scalars`], and
//! a constructor without fields is a scalar, as are small `Nat`s. Every read is bounds and
//! tag checked, so a wrong guess is an error and never undefined behaviour.
//!
//! ```no_run
//! use olean_export::Module;
//!
//! let m = Module::open("Init/Prelude.olean".as_ref())?;
//! for (name, entries) in m.extensions()? {
//!     println!("{name}: {} entries", entries.len()?);
//! }
//! # Ok::<(), olean_export::Error>(())
//! ```

use crate::{
    error::{corrupt, Result},
    inspect::Import,
    olean::{self, Image},
    Header,
};
use std::{fmt, path::Path};

/// One module's olean, with the `.server` and `.private` parts of a module-system file.
#[derive(Debug)]
pub struct Module {
    pub(crate) img: Image,
}

impl Module {
    /// Open the `.olean` at `path`, and the parts beside it if it has them.
    pub fn open(path: &Path) -> Result<Self> {
        Image::peek_module(path).map(|img| Self { img })
    }

    /// The same from memory: the `.olean`, then a module's `.server` and `.private` parts.
    pub fn from_bytes(parts: impl IntoIterator<Item = Vec<u8>>) -> Result<Self> {
        Image::from_bytes(parts).map(|img| Self { img })
    }

    #[must_use]
    pub const fn header(&self) -> &Header {
        &self.img.header
    }

    /// The `ModuleData`: imports, constant names, constants, extra names, extension entries.
    /// For a module-system file it is the private part's, which sees everything.
    #[must_use]
    pub const fn root(&self) -> Obj<'_> {
        self.at(self.img.root)
    }

    /// The `ModuleData` of the `.olean` itself, which is what importers see.
    #[must_use]
    pub const fn public(&self) -> Obj<'_> {
        self.at(self.img.public)
    }

    const fn at(&self, at: u64) -> Obj<'_> {
        Obj { img: &self.img, at }
    }

    pub fn imports(&self) -> Result<Vec<Import>> {
        self.img.imports()
    }

    /// Every `ConstantInfo`, unsafe ones included.
    pub fn constants(&self) -> Result<Vec<Obj<'_>>> {
        self.root().field(2)?.as_array()
    }

    /// Each environment extension with its array of exported entries.
    pub fn extensions(&self) -> Result<Vec<(String, Obj<'_>)>> {
        self.root()
            .field(4)?
            .as_array()?
            .into_iter()
            .map(|e| Ok((e.field(0)?.as_name()?, e.field(1)?)))
            .collect()
    }

    /// The entries of the extension called `name`, if the module has any.
    pub fn extension(&self, name: &str) -> Result<Option<Obj<'_>>> {
        for e in self.root().field(4)?.as_array()? {
            if e.field(0)?.as_name()? == name {
                return e.field(1).map(Some);
            }
        }
        Ok(None)
    }
}

/// What kind of runtime object an [`Obj`] is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Kind {
    /// A boxed number: a fieldless constructor, a small `Nat`, a `Bool`, a `Char`.
    Scalar,
    Ctor,
    Closure,
    Array,
    /// `ByteArray`, `FloatArray`, and from Lean 4.38 a big `Nat` or `Int`.
    ScalarArray,
    String,
    /// A big `Nat` or `Int` before Lean 4.38.
    BigNum,
    Thunk,
    Task,
    Ref,
}

/// A Lean object in a [`Module`]: a pointer into the file, or a boxed scalar.
#[derive(Clone, Copy)]
pub struct Obj<'a> {
    img: &'a Image,
    at: u64,
}

impl fmt::Debug for Obj<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.scalar() {
            Some(n) => write!(f, "Obj({n})"),
            None => write!(f, "Obj({:#x})", self.at),
        }
    }
}

impl<'a> Obj<'a> {
    const fn to(self, at: u64) -> Self {
        Self { img: self.img, at }
    }

    /// The word itself: an address in the file's own address space, or a scalar shifted left
    /// with the low bit set. Equal words are the same object.
    #[must_use]
    pub const fn addr(self) -> u64 {
        self.at
    }

    #[must_use]
    pub const fn scalar(self) -> Option<u64> {
        if olean::is_scalar(self.at) {
            Some(self.at >> 1)
        } else {
            None
        }
    }

    pub fn kind(self) -> Result<Kind> {
        if self.scalar().is_some() {
            return Ok(Kind::Scalar);
        }
        Ok(match self.img.tag(self.at)? {
            0..=244 => Kind::Ctor,
            245 => Kind::Closure,
            246 => Kind::Array,
            248 => Kind::ScalarArray,
            249 => Kind::String,
            250 => Kind::BigNum,
            251 => Kind::Thunk,
            252 => Kind::Task,
            253 => Kind::Ref,
            t => {
                return Err(corrupt(format!(
                    "unexpected object tag {t} at {:#x}",
                    self.at
                )))
            }
        })
    }

    fn expect(self, kind: Kind, what: &str) -> Result<()> {
        if self.kind()? == kind {
            Ok(())
        } else {
            Err(corrupt(format!("expected {what} at {:#x}", self.at)))
        }
    }

    /// Which constructor of its inductive this is, with or without fields.
    pub fn ctor(self) -> Result<u64> {
        if let Some(n) = self.scalar() {
            return Ok(n);
        }
        self.expect(Kind::Ctor, "a constructor")?;
        self.img.tag(self.at).map(u64::from)
    }

    /// The object fields of a constructor, the elements of an array, else 0.
    pub fn len(self) -> Result<usize> {
        Ok(match self.kind()? {
            Kind::Ctor => self.img.u8(self.at + 6)?.into(),
            Kind::Array => usize::try_from(self.img.u64(self.at + 8)?).map_err(corrupt)?,
            _ => 0,
        })
    }

    pub fn is_empty(self) -> Result<bool> {
        self.len().map(|n| n == 0)
    }

    /// The `i`th object field of a constructor.
    pub fn field(self, i: usize) -> Result<Self> {
        self.expect(Kind::Ctor, "a constructor")?;
        if i >= self.len()? {
            return Err(corrupt(format!("no field {i} at {:#x}", self.at)));
        }
        self.img.field(self.at, i as u64).map(|o| self.to(o))
    }

    /// A constructor's scalar fields, packed after its object fields: `USize` first, then
    /// by decreasing size, each group in declaration order, little-endian.
    pub fn scalars(self) -> Result<&'a [u8]> {
        self.expect(Kind::Ctor, "a constructor")?;
        self.img.scalars(self.at)
    }

    /// The `k`th byte of [`Obj::scalars`] as a `Bool`.
    pub fn flag(self, k: usize) -> Result<bool> {
        match self.scalars()?.get(k) {
            Some(&b) => Ok(b != 0),
            None => Err(corrupt(format!("no scalar {k} at {:#x}", self.at))),
        }
    }

    pub fn as_array(self) -> Result<Vec<Self>> {
        let items = self.img.array(self.at)?;
        Ok(items.into_iter().map(|o| self.to(o)).collect())
    }

    pub fn as_list(self) -> Result<Vec<Self>> {
        let items = self.img.list(self.at)?;
        Ok(items.into_iter().map(|o| self.to(o)).collect())
    }

    pub fn as_option(self) -> Result<Option<Self>> {
        match self.scalar() {
            Some(_) => Ok(None),
            None => self.field(0).map(Some),
        }
    }

    pub fn as_str(self) -> Result<&'a str> {
        self.img.str(self.at)
    }

    /// The bytes of a `ByteArray`.
    pub fn as_bytes(self) -> Result<&'a [u8]> {
        self.img.sarray(self.at, "a byte array")
    }

    /// A `Nat` of any size, in decimal.
    pub fn as_nat(self) -> Result<String> {
        self.img.nat_decimal(self.at)
    }

    /// A `Nat` that fits a word, which is every scalar.
    pub fn as_u64(self) -> Result<u64> {
        olean::small_nat(self.at)
    }

    /// A `Name` with its components joined by dots, unescaped.
    pub fn as_name(self) -> Result<String> {
        self.img.str_name(self.at)
    }

    /// The object as an indented tree to `depth`, for working out what a structure holds.
    /// What looks like a `Name` prints as one.
    pub fn tree(self, depth: usize) -> Result<String> {
        let mut out = String::new();
        self.write_tree(&mut out, 0, depth)?;
        Ok(out)
    }

    fn write_tree(self, out: &mut String, indent: usize, depth: usize) -> Result<()> {
        use fmt::Write as _;
        let pad = "  ".repeat(indent);
        let kids = match self.kind()? {
            Kind::Scalar => return Ok(writeln!(out, "{pad}{}", self.at >> 1)?),
            Kind::String => return Ok(writeln!(out, "{pad}{:?}", self.as_str()?)?),
            Kind::BigNum => return Ok(writeln!(out, "{pad}{}", self.as_nat()?)?),
            Kind::ScalarArray => {
                let size = self.img.u64(self.at + 8)?;
                return Ok(writeln!(out, "{pad}<scalar array of {size}>")?);
            }
            Kind::Ctor if self.looks_like_name() => {
                return Ok(writeln!(out, "{pad}`{}", self.as_name()?)?)
            }
            Kind::Ctor => {
                let scalars = self.scalars()?;
                write!(out, "{pad}ctor {}", self.ctor()?)?;
                if !scalars.is_empty() {
                    write!(out, " scalars {scalars:02x?}")?;
                }
                (0..self.len()?)
                    .map(|i| self.field(i))
                    .collect::<Result<Vec<_>>>()?
            }
            Kind::Array => {
                write!(out, "{pad}array of {}", self.len()?)?;
                self.as_array()?
            }
            k => return Ok(writeln!(out, "{pad}<{k:?}>")?),
        };
        if depth == 0 && !kids.is_empty() {
            return Ok(writeln!(out, " ...")?);
        }
        writeln!(out)?;
        kids.into_iter()
            .try_for_each(|k| k.write_tree(out, indent + 1, depth - 1))
    }

    fn looks_like_name(self) -> bool {
        let mut o = self;
        for _ in 0..64 {
            if o.scalar() == Some(0) {
                return true;
            }
            let part = match (o.ctor(), o.len(), o.scalars().map(<[u8]>::len)) {
                (Ok(t @ 1..=2), Ok(2), Ok(8)) => o.field(1).map(|p| (t, p)),
                _ => return false,
            };
            match part.map(|(t, p)| (t, p.kind())) {
                Ok((1, Ok(Kind::String)) | (2, Ok(Kind::Scalar | Kind::BigNum))) => {}
                _ => return false,
            }
            let Ok(pre) = o.field(0) else { return false };
            o = pre;
        }
        false
    }
}
