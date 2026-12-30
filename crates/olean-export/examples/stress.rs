//! Write a synthetic export, to measure the tools at sizes no library reaches.
//!
//!     stress EXPRS PER_DECL SPINE OUT [MODULES]
//!
//! Theorems of `PER_DECL` expressions each: a few leaves, then applications, binders and
//! lets over earlier terms of the same theorem. With `SPINE` percent chance a term's first
//! child is the term before it, so 100 makes every theorem one term `PER_DECL` deep. `OUT`
//! is a zstd compressed NDJSON file, or with `MODULES` a directory of that many per-module
//! files, each importing the one before, for `join`. Nothing here typechecks: the terms
//! are for the exporter's tools, not for a kernel.

#![cfg_attr(
    feature = "wide-ids",
    allow(clippy::useless_conversion, reason = "ids are u64")
)]

use olean_export::{
    ndjson::Ndjson,
    record::{Binding, Counts, Decl, Head, Record, Sink},
    Binder, Ix,
};
use std::{
    collections::HashMap,
    error::Error,
    fs::File,
    io::{self, BufWriter, Write},
    path::Path,
};

type Res<T> = Result<T, Box<dyn Error>>;

struct Rng(u64);

impl Rng {
    const fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// Hashes the plain bytes on their way to the compressor.
struct Tee {
    inner: zstd::Encoder<'static, BufWriter<File>>,
    hash: blake3::Hasher,
}

impl Write for Tee {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.hash.update(buf);
        self.inner.write_all(buf)?;
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

struct Shape {
    per: u64,
    spine: u64,
}

/// One export file and the ids it has handed out.
struct Writer {
    sink: Ndjson<BufWriter<Tee>>,
    next: Counts,
    /// Theorem numbers to the ids of their names in this file.
    names: HashMap<u64, Ix>,
    root: Ix,
    x: Ix,
}

impl Writer {
    fn create(path: &Path, module: Option<serde_json::Value>) -> Res<Self> {
        let mut inner = zstd::Encoder::new(BufWriter::new(File::create(path)?), 3)?;
        inner.multithread(4)?;
        let hash = blake3::Hasher::new();
        let mut w = Self {
            sink: Ndjson::new(BufWriter::with_capacity(1 << 20, Tee { inner, hash })),
            next: Counts::default(),
            names: HashMap::new(),
            root: 0,
            x: 0,
        };
        let mut meta = serde_json::json!({
            "exporter": {"name": "stress", "version": "0"},
            "format": {"version": "3.2.0"},
            "lean": {"githash": "", "version": "4.38.0"},
        });
        if let Some(m) = module {
            meta["module"] = m;
        }
        w.put(&Record::Meta(meta.to_string().into()))?;
        w.root = w.put(&Record::NameStr {
            pre: 0,
            str: "T".into(),
        })?;
        w.x = w.put(&Record::NameStr {
            pre: 0,
            str: "x".into(),
        })?;
        Ok(w)
    }

    fn put(&mut self, r: &Record<'_>) -> Res<Ix> {
        let id = self.next.assign(r)?;
        self.sink.record(id, r)?;
        Ok(id.unwrap_or(0))
    }

    fn name(&mut self, n: u64) -> Res<Ix> {
        if let Some(&id) = self.names.get(&n) {
            return Ok(id);
        }
        let id = self.put(&Record::NameNum {
            pre: self.root,
            i: n,
        })?;
        self.names.insert(n, id);
        Ok(id)
    }

    /// Theorem `n`, which may mention any theorem before it.
    fn theorem(&mut self, index: u64, shape: &Shape, rng: &mut Rng) -> Res<()> {
        let name = self.name(index)?;
        let first = self.put(&Record::Sort(0))?;
        self.put(&Record::BVar(rng.below(8)))?;
        let mut last = self.put(&Record::Nat(index.to_string().into()))?;
        for _ in 0..index.min(4) {
            let name = self.name(rng.below(index))?;
            last = self.put(&Record::Const { name, us: vec![] })?;
        }
        while u64::from(last - first) + 1 < shape.per {
            let span = u64::from(last - first) + 1;
            let mut pick = || Ok::<_, Box<dyn Error>>(first + Ix::try_from(rng.below(span))?);
            let (ty, value, other) = (pick()?, pick()?, pick()?);
            let body = if rng.below(100) < shape.spine {
                last
            } else {
                other
            };
            let name = self.x;
            let node = match rng.below(10) {
                0 | 1 => {
                    let binding = Binding {
                        info: Binder::Default,
                        name,
                        ty,
                        body,
                    };
                    if rng.below(2) == 0 {
                        Record::Lam(binding)
                    } else {
                        Record::Pi(binding)
                    }
                }
                2 => Record::Let {
                    name,
                    ty,
                    value,
                    body,
                    nondep: false,
                },
                _ => Record::App { fun: body, arg: ty },
            };
            last = self.put(&node)?;
        }
        let head = Head {
            name,
            level_params: vec![],
            ty: first,
        };
        let all = vec![name];
        self.put(&Record::Decl(Decl::Thm {
            head,
            value: last,
            all,
        }))?;
        Ok(())
    }

    /// End the file and give the blake3 of its plain bytes.
    fn finish(mut self) -> Res<String> {
        self.sink.record(None, &Record::End(self.next))?;
        let tee = self
            .sink
            .finish()?
            .into_inner()
            .map_err(io::IntoInnerError::into_error)?;
        tee.inner.finish()?.flush()?;
        Ok(tee.hash.finalize().to_hex().to_string())
    }
}

fn main() -> Res<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [exprs, per, spine, out, modules @ ..] = &args[..] else {
        return Err("usage: stress EXPRS PER_DECL SPINE OUT [MODULES]".into());
    };
    let (exprs, per): (u64, u64) = (exprs.parse()?, per.parse()?);
    let shape = Shape {
        per: per.max(4),
        spine: spine.parse()?,
    };
    let modules: Option<u64> = modules.first().map(|m| m.parse()).transpose()?;
    let decls = exprs.div_ceil(shape.per);
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let Some(modules) = modules else {
        let mut w = Writer::create(Path::new(out), None)?;
        for n in 0..decls {
            w.theorem(n, &shape, &mut rng)?;
        }
        w.finish()?;
        return Ok(());
    };
    std::fs::create_dir_all(out)?;
    let each = decls.div_ceil(modules);
    let mut before: Option<(String, String)> = None;
    for m in 0..modules {
        let name = format!("M{m}");
        let imports: Vec<_> = before
            .iter()
            .map(|(name, hash)| serde_json::json!({"name": name, "blake3": hash}))
            .collect();
        let module = serde_json::json!({"name": name, "imports": imports});
        let path = Path::new(out).join(format!("{name}.ndjson.zst"));
        let mut w = Writer::create(&path, Some(module))?;
        for n in m * each..decls.min((m + 1) * each) {
            w.theorem(n, &shape, &mut rng)?;
        }
        before = Some((name, w.finish()?));
    }
    Ok(())
}
