//! What a module records about its declarations beside their terms: docstrings, source
//! ranges, attributes, structure and class data, read from its environment extensions.
//!
//! Each reader returns the entries the module itself added, in file order, and nothing when
//! the module has no such extension. Layouts follow the Lean structures of the same names
//! and are checked against the toolchains in [`crate::SUPPORTED`].
//!
//! ```no_run
//! use olean_export::Module;
//!
//! let m = Module::open("Init/Core.olean".as_ref())?;
//! for (name, doc) in m.docstrings()? {
//!     println!("{name}: {doc}");
//! }
//! # Ok::<(), olean_export::Error>(())
//! ```

use crate::{
    error::{corrupt, Result},
    object::{Module, Obj},
};
use serde::Serialize;

/// A source position: 1-based line, 0-based column in codepoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Pos {
    pub line: u64,
    pub column: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Range {
    pub start: Pos,
    pub end: Pos,
}

/// Where a declaration sits in its source file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DeclRange {
    pub name: String,
    /// The whole declaration, docstring and modifiers included.
    pub range: Range,
    /// Its name alone.
    pub selection: Range,
}

/// A `/-! ... -/` comment.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ModuleDoc {
    pub doc: String,
    pub range: Range,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
#[non_exhaustive]
pub enum Reducibility {
    Reducible,
    Semireducible,
    Irreducible,
    ImplicitReducible,
    InstanceReducible,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
#[non_exhaustive]
pub enum Inline {
    Inline,
    Noinline,
    MacroInline,
    InlineIfReduce,
    AlwaysInline,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Instance {
    /// `None` for an instance that is not a constant.
    pub name: Option<String>,
    pub priority: u64,
    /// The namespace a `scoped instance` is active in.
    pub scope: Option<String>,
}

/// An entry of the default simp set.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Simp {
    pub rule: SimpRule,
    /// The namespace a `scoped simp` is active in.
    pub scope: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
#[non_exhaustive]
pub enum SimpRule {
    #[serde(rename_all = "camelCase")]
    Lemma {
        name: String,
        priority: u64,
        /// Applied after subterms are simplified, the default, where `↓` is before.
        post: bool,
        /// Used right to left, `←`.
        inverted: bool,
    },
    /// `@[simp]` on a definition.
    Unfold(String),
    /// A definition with the equation lemmas that unfold it.
    UnfoldWith(String, Vec<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Class {
    pub name: String,
    /// Positions of the `outParam` arguments.
    pub out_params: Vec<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
#[non_exhaustive]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Field {
    pub name: String,
    pub projection: String,
    /// The parent structure this field embeds.
    pub subobject: Option<String>,
    pub binder_info: BinderInfo,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Parent {
    pub name: String,
    pub projection: String,
    /// Embedded as a field, where otherwise its fields are copied.
    pub subobject: bool,
}

/// A `structure` as declared, which the kernel sees only as an inductive.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Structure {
    pub name: String,
    /// Direct fields in declaration order.
    pub fields: Vec<Field>,
    pub parents: Vec<Parent>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Projection {
    pub name: String,
    pub ctor: String,
    pub num_params: u64,
    pub index: u64,
    pub from_class: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
#[non_exhaustive]
pub enum ExternEntry {
    Adhoc { backend: String },
    Inline { backend: String, pattern: String },
    Standard { backend: String, function: String },
    Opaque,
}

/// `@[extern]`: a constant whose compiled code is foreign.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Extern {
    pub name: String,
    pub entries: Vec<ExternEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Deprecated {
    pub name: String,
    pub new_name: Option<String>,
    pub text: Option<String>,
    pub since: Option<String>,
}

/// Every reader below at once.
#[derive(Debug, Clone, Default, Serialize)]
#[serde(rename_all = "camelCase")]
#[non_exhaustive]
pub struct Extensions {
    pub module_docs: Vec<ModuleDoc>,
    pub docstrings: Vec<(String, String)>,
    pub ranges: Vec<DeclRange>,
    pub reducibility: Vec<(String, Reducibility)>,
    pub inline: Vec<(String, Inline)>,
    pub instances: Vec<Instance>,
    pub simp: Vec<Simp>,
    pub classes: Vec<Class>,
    pub structures: Vec<Structure>,
    pub projections: Vec<Projection>,
    pub externs: Vec<Extern>,
    pub implemented_by: Vec<(String, String)>,
    pub deprecated: Vec<Deprecated>,
    pub protected: Vec<String>,
    pub noncomputable: Vec<String>,
    pub aux_recursors: Vec<String>,
    pub match_patterns: Vec<String>,
}

fn pos(o: Obj<'_>) -> Result<Pos> {
    Ok(Pos {
        line: o.field(0)?.as_u64()?,
        column: o.field(1)?.as_u64()?,
    })
}

fn range(o: Obj<'_>) -> Result<Range> {
    Ok(Range {
        start: pos(o.field(0)?)?,
        end: pos(o.field(2)?)?,
    })
}

fn name(o: Obj<'_>) -> Result<String> {
    o.as_name()
}

fn nats(o: Obj<'_>) -> Result<Vec<u64>> {
    o.as_array()?.into_iter().map(Obj::as_u64).collect()
}

fn names(o: Obj<'_>) -> Result<Vec<String>> {
    o.as_array()?.into_iter().map(Obj::as_name).collect()
}

fn opt<'a, T>(o: Obj<'a>, f: impl FnOnce(Obj<'a>) -> Result<T>) -> Result<Option<T>> {
    o.as_option()?.map(f).transpose()
}

fn pick<T: Copy>(o: Obj<'_>, all: &[T], what: &str) -> Result<T> {
    let n = o.ctor()?;
    usize::try_from(n)
        .ok()
        .and_then(|i| all.get(i).copied())
        .ok_or_else(|| corrupt(format!("unknown {what} {n}")))
}

fn extern_entry(o: Obj<'_>) -> Result<ExternEntry> {
    let backend = || o.field(0)?.as_name();
    let text = || Ok::<_, crate::Error>(o.field(1)?.as_str()?.to_owned());
    Ok(match (o.scalar(), o.ctor()?) {
        (None, 0) => ExternEntry::Adhoc {
            backend: backend()?,
        },
        (None, 1) => ExternEntry::Inline {
            backend: backend()?,
            pattern: text()?,
        },
        (None, 2) => ExternEntry::Standard {
            backend: backend()?,
            function: text()?,
        },
        (Some(_), _) => ExternEntry::Opaque,
        (None, n) => return Err(corrupt(format!("unknown extern entry {n}"))),
    })
}

/// A scoped extension's entry with the namespace it is scoped to.
fn scoped(o: Obj<'_>) -> Result<(Obj<'_>, Option<String>)> {
    Ok(match o.ctor()? {
        0 => (o.field(0)?, None),
        _ => (o.field(1)?, Some(o.field(0)?.as_name()?)),
    })
}

fn simp(o: Obj<'_>) -> Result<Simp> {
    let (o, scope) = scoped(o)?;
    Ok(Simp {
        rule: simp_rule(o)?,
        scope,
    })
}

fn simp_rule(o: Obj<'_>) -> Result<SimpRule> {
    let name = o.field(0)?;
    Ok(match o.ctor()? {
        0 => {
            let origin = name.field(4)?;
            let decl = origin.ctor()? == 0;
            SimpRule::Lemma {
                name: origin.field(0)?.as_name()?,
                priority: name.field(3)?.as_u64()?,
                post: if decl { origin.flag(0)? } else { name.flag(0)? },
                inverted: decl && origin.flag(1)?,
            }
        }
        1 => SimpRule::Unfold(name.as_name()?),
        2 => SimpRule::UnfoldWith(name.as_name()?, names(o.field(1)?)?),
        n => return Err(corrupt(format!("unknown simp entry {n}"))),
    })
}

fn field(o: Obj<'_>) -> Result<Field> {
    const INFO: [BinderInfo; 4] = [
        BinderInfo::Default,
        BinderInfo::Implicit,
        BinderInfo::StrictImplicit,
        BinderInfo::InstImplicit,
    ];
    Ok(Field {
        name: o.field(0)?.as_name()?,
        projection: o.field(1)?.as_name()?,
        subobject: opt(o.field(2)?, Obj::as_name)?,
        binder_info: INFO
            .get(usize::from(o.scalars()?.first().copied().unwrap_or(0)))
            .copied()
            .ok_or_else(|| corrupt("unknown binder info"))?,
    })
}

impl Module {
    /// The entries of a core extension, which Lean may register under a private name.
    fn entries<T>(&self, ext: &str, f: impl Fn(Obj<'_>) -> Result<T>) -> Result<Vec<T>> {
        for (name, entries) in self.extensions()? {
            let own = name.strip_suffix(ext).is_some_and(|pre| {
                pre.is_empty() || pre.starts_with("_private.") && pre.ends_with(".0.")
            });
            if own {
                return entries.as_array()?.into_iter().map(f).collect();
            }
        }
        Ok(Vec::new())
    }

    fn named<T>(&self, ext: &str, f: impl Fn(Obj<'_>) -> Result<T>) -> Result<Vec<(String, T)>> {
        self.entries(ext, |e| Ok((e.field(0)?.as_name()?, f(e.field(1)?)?)))
    }

    pub fn docstrings(&self) -> Result<Vec<(String, String)>> {
        self.named("Lean.docStringExt", |d| d.as_str().map(str::to_owned))
    }

    pub fn module_docs(&self) -> Result<Vec<ModuleDoc>> {
        self.entries("Lean.moduleDocExt", |e| {
            Ok(ModuleDoc {
                doc: e.field(0)?.as_str()?.to_owned(),
                range: range(e.field(1)?)?,
            })
        })
    }

    pub fn ranges(&self) -> Result<Vec<DeclRange>> {
        self.entries("Lean.declRangeExt", |e| {
            let r = e.field(1)?;
            Ok(DeclRange {
                name: e.field(0)?.as_name()?,
                range: range(r.field(0)?)?,
                selection: range(r.field(1)?)?,
            })
        })
    }

    /// Declarations whose reducibility was set; the rest are semireducible.
    pub fn reducibility(&self) -> Result<Vec<(String, Reducibility)>> {
        use Reducibility::{
            ImplicitReducible, InstanceReducible, Irreducible, Reducible, Semireducible,
        };
        const ALL: [Reducibility; 5] = [
            Reducible,
            Semireducible,
            Irreducible,
            ImplicitReducible,
            InstanceReducible,
        ];
        self.named("reducibilityCore", |s| pick(s, &ALL, "reducibility status"))
    }

    pub fn inline(&self) -> Result<Vec<(String, Inline)>> {
        use Inline::{AlwaysInline, InlineIfReduce, MacroInline, Noinline};
        const ALL: [Inline; 5] = [
            Inline::Inline,
            Noinline,
            MacroInline,
            InlineIfReduce,
            AlwaysInline,
        ];
        self.named("Lean.Compiler.inlineAttrs", |k| {
            pick(k, &ALL, "inline kind")
        })
    }

    pub fn instances(&self) -> Result<Vec<Instance>> {
        self.entries("Lean.Meta.instanceExtension", |e| {
            let (e, scope) = scoped(e)?;
            Ok(Instance {
                name: opt(e.field(3)?, Obj::as_name)?,
                priority: e.field(2)?.as_u64()?,
                scope,
            })
        })
    }

    /// The default simp set, which is `@[simp]` without a named set.
    pub fn simp(&self) -> Result<Vec<Simp>> {
        self.entries("Lean.Meta.simpExtension", simp)
    }

    pub fn classes(&self) -> Result<Vec<Class>> {
        self.entries("Lean.classExtension", |e| {
            Ok(Class {
                name: e.field(0)?.as_name()?,
                out_params: nats(e.field(1)?)?,
            })
        })
    }

    pub fn structures(&self) -> Result<Vec<Structure>> {
        self.entries("Lean.structureExt", |e| {
            let infos = e.field(2)?.as_array()?;
            let mut fields = infos.into_iter().map(field).collect::<Result<Vec<_>>>()?;
            // Lean keeps the infos sorted by name
            let order = names(e.field(1)?)?;
            fields.sort_by_key(|f| order.iter().position(|n| *n == f.name));
            let parent = |p: Obj<'_>| {
                Ok(Parent {
                    name: p.field(0)?.as_name()?,
                    projection: p.field(1)?.as_name()?,
                    subobject: p.flag(0)?,
                })
            };
            Ok(Structure {
                name: e.field(0)?.as_name()?,
                fields,
                parents: e
                    .field(3)?
                    .as_array()?
                    .into_iter()
                    .map(parent)
                    .collect::<Result<_>>()?,
            })
        })
    }

    pub fn projections(&self) -> Result<Vec<Projection>> {
        self.entries("Lean.projectionFnInfoExt", |e| {
            let p = e.field(1)?;
            Ok(Projection {
                name: e.field(0)?.as_name()?,
                ctor: p.field(0)?.as_name()?,
                num_params: p.field(1)?.as_u64()?,
                index: p.field(2)?.as_u64()?,
                from_class: p.flag(0)?,
            })
        })
    }

    pub fn externs(&self) -> Result<Vec<Extern>> {
        self.entries("Lean.externAttr", |e| {
            let entries = e.field(1)?.as_list()?;
            Ok(Extern {
                name: e.field(0)?.as_name()?,
                entries: entries
                    .into_iter()
                    .map(extern_entry)
                    .collect::<Result<_>>()?,
            })
        })
    }

    /// `@[implemented_by]`: each constant with the one compiled in its place.
    pub fn implemented_by(&self) -> Result<Vec<(String, String)>> {
        self.named("Lean.Compiler.implementedByAttr", name)
    }

    pub fn deprecated(&self) -> Result<Vec<Deprecated>> {
        let text = |o: Obj<'_>| opt(o, |s| s.as_str().map(str::to_owned));
        self.entries("Lean.Linter.deprecatedAttr", |e| {
            let d = e.field(1)?;
            Ok(Deprecated {
                name: e.field(0)?.as_name()?,
                new_name: opt(d.field(0)?, Obj::as_name)?,
                text: text(d.field(1)?)?,
                since: text(d.field(2)?)?,
            })
        })
    }

    pub fn protected(&self) -> Result<Vec<String>> {
        self.entries("Lean.protectedExt", name)
    }

    pub fn noncomputable(&self) -> Result<Vec<String>> {
        self.entries("Lean.noncomputableExt", name)
    }

    /// The generated `casesOn`, `recOn` and `below` definitions.
    pub fn aux_recursors(&self) -> Result<Vec<String>> {
        self.entries("Lean.auxRecExt", name)
    }

    pub fn match_patterns(&self) -> Result<Vec<String>> {
        self.entries("Lean.matchPatternAttr", name)
    }

    pub fn decoded(&self) -> Result<Extensions> {
        Ok(Extensions {
            module_docs: self.module_docs()?,
            docstrings: self.docstrings()?,
            ranges: self.ranges()?,
            reducibility: self.reducibility()?,
            inline: self.inline()?,
            instances: self.instances()?,
            simp: self.simp()?,
            classes: self.classes()?,
            structures: self.structures()?,
            projections: self.projections()?,
            externs: self.externs()?,
            implemented_by: self.implemented_by()?,
            deprecated: self.deprecated()?,
            protected: self.protected()?,
            noncomputable: self.noncomputable()?,
            aux_recursors: self.aux_recursors()?,
            match_patterns: self.match_patterns()?,
        })
    }
}
