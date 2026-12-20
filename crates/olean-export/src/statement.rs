//! What a theorem's statement rests on, printed as raw terms for a person to review.
//!
//! Notation, coercions and macros never reach an olean, so the terms print as the kernel
//! sees them, in Lean syntax but without notation. A name Lean would not read back as itself
//! goes in `«»`. Binder names are only labels, from one of the copies of a shared term, so
//! they are renamed apart from each other and from the first component of every constant,
//! and no name reads as something it is not.

use crate::error::Result;
use olean_core::{
    internal::{small_nat, Image},
    resolve, Env, Kind, NameId, Printer,
};
use rustc_hash::FxHashMap;
use std::{
    collections::hash_map::Entry,
    io::Write,
    path::{Path, PathBuf},
};

/// Print the statements of `roots` and what they rest on, outside the modules `trust` names.
///
/// Every definition, inductive, opaque, axiom and theorem reached prints in load order with
/// the lines of source it came from, theorems without their proofs. A module is trusted if a
/// name in `trust` is it or a prefix of it. Every axiom is named in the header, trusted or
/// not, but trusted theorems are only counted. Each term stops after `max` characters, if
/// not 0.
pub fn report(
    env: &Env,
    search: &[PathBuf],
    roots: &[NameId],
    trust: &[String],
    max: usize,
    out: &mut dyn Write,
) -> Result<()> {
    let cone = env.statement(roots)?;
    let trusted = |m: usize| trusted(&env.modules[m], trust);
    // constructors and recursors print with their inductive
    let listed = |&(_, c): &(usize, NameId)| {
        !roots.contains(&c) && !matches!(env.consts[&c].kind, Kind::Ctor(_) | Kind::Rec(_))
    };
    let (hidden, shown): (Vec<_>, Vec<_>) = cone
        .iter()
        .copied()
        .filter(listed)
        .partition(|&(m, _)| trusted(m));
    let named = |pick: fn(&Kind) -> bool, all: bool| {
        let (mut names, mut more) = (Vec::new(), 0);
        for &(m, c) in &cone {
            if roots.contains(&c) || !pick(&env.consts[&c].kind) {
            } else if all || !trusted(m) {
                names.push(env.display(c));
            } else {
                more += 1;
            }
        }
        if more > 0 {
            names.push(format!("{more} more in {}", trust.join(", ")));
        }
        if names.is_empty() {
            "none".into()
        } else {
            names.join(", ")
        }
    };
    let axioms = named(|k| matches!(k, Kind::Axiom), true);
    let assumed = named(|k| matches!(k, Kind::Thm(_)), false);
    let mut modules: Vec<usize> = shown.iter().map(|&(m, _)| m).collect();
    modules.dedup();
    let names: Vec<String> = roots.iter().map(|&c| env.display(c)).collect();
    let plural = |n: usize, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "s" });
    write!(
        out,
        "-- {} rests on {} in {}",
        names.join(", "),
        plural(shown.len(), "declaration"),
        plural(modules.len(), "module"),
    )?;
    if !trust.is_empty() {
        write!(out, ", and {} more in {}", hidden.len(), trust.join(", "))?;
    }
    writeln!(
        out,
        "\n-- axioms: {axioms}\n-- theorems taken as stated: {assumed}"
    )?;
    let mut p = Printer::new(env, max);
    let mut lines = FxHashMap::default();
    let module: FxHashMap<NameId, usize> = cone.iter().map(|&(m, c)| (c, m)).collect();
    let roots = roots.iter().map(|&c| (module[&c], c));
    for (m, c) in roots.chain(shown) {
        let module = &env.modules[m];
        if let Entry::Vacant(e) = lines.entry(m) {
            e.insert(ranges(&resolve(search, module)?)?);
        }
        let at = at(module, lines[&m].get(&env.display(c)).copied());
        writeln!(out, "\n-- {at}\n{}", p.decl(c))?;
    }
    Ok(())
}

/// Whether a name in `trust` is `module` or a prefix of it.
pub(crate) fn trusted(module: &str, trust: &[String]) -> bool {
    trust.iter().any(|t| {
        module == t
            || module
                .strip_prefix(t.as_str())
                .is_some_and(|r| r.starts_with('.'))
    })
}

/// `File.lean:a-b`, the source file of `module` and a line range in it.
pub(crate) fn at(module: &str, lines: Option<(u64, u64)>) -> String {
    let file = format!("{}.lean", module.replace('.', "/"));
    match lines {
        Some((a, b)) if a == b => format!("{file}:{a}"),
        Some((a, b)) => format!("{file}:{a}-{b}"),
        None => file,
    }
}

/// The first and last source line of each declaration of a module, from `declRangeExt`.
pub(crate) fn ranges(path: &Path) -> Result<FxHashMap<String, (u64, u64)>> {
    let img = Image::peek_module(path)?;
    let mut out = FxHashMap::default();
    for e in img.array(img.field(img.root, 4)?)? {
        if img.str_name(img.field(e, 0)?)? != "Lean.declRangeExt" {
            continue;
        }
        for d in img.array(img.field(e, 1)?)? {
            let range = img.field(img.field(d, 1)?, 0)?;
            let line = |pos| img.field(pos, 0).and_then(small_nat);
            let span = (line(img.field(range, 0)?)?, line(img.field(range, 2)?)?);
            out.insert(img.display_name(img.field(d, 0)?)?, span);
        }
    }
    Ok(out)
}
