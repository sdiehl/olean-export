//! blean, the binary export format.
//!
//! [`MAGIC`], then every [`Record`] in order, postcard encoded, each expression record
//! followed by its [`Info`], ending with [`Record::End`]. Strings decode without copying,
//! so a memory-mapped file is read in place.
//!
//! Version 2 ([`MAGIC_V2`]), written when the meta declares format 3.2.0 or later, also
//! follows each inductive record with one byte per type: 0 for no flags, else `0x20` or'd
//! with [`IndFlags::bits`]. Otherwise the two versions agree.
//!
//! [`read`] takes a whole file, [`read_from`] a stream, holding only a window of it.
//!
//! A `wide-ids` build sets [`WIDE`] in the version byte and ends the file with 64-bit
//! counts. It reads both forms; a default build reads only the narrow one.

use crate::{
    error::{blean, corrupt, Result},
    info::{Info, Tracker},
    record::{Counts, Decl, IndFlags, IndType, Record, Sink, Table},
};
use olean_core::Ix;
use std::{
    io::{Read, Write},
    mem,
};

/// File signature; the final byte is the format version.
pub const MAGIC: [u8; 8] = *b"BLEAN\0\0\x01";

/// The signature of a file that carries inductive flags.
pub const MAGIC_V2: [u8; 8] = *b"BLEAN\0\0\x02";

/// Set in the version byte of a file whose end record holds 64-bit counts.
pub const WIDE: u8 = 0x80;

const WIDE_IDS: bool = size_of::<Ix>() == 8;
const HAS_FLAGS: u8 = 0x20;
const END: u8 = 19;

/// The version a signature declares, as (carries inductive flags, wide), and what follows.
fn header(bytes: &[u8]) -> Option<(bool, bool, &[u8])> {
    let (head, rest) = bytes.split_first_chunk::<8>()?;
    let v2 = match head[7] & !WIDE {
        1 => false,
        2 => true,
        _ => return None,
    };
    (head[..7] == MAGIC[..7]).then_some((v2, head[7] & WIDE != 0, rest))
}

fn open(bytes: &[u8]) -> Result<(bool, bool, &[u8])> {
    match header(bytes) {
        Some((_, true, _)) if !WIDE_IDS => Err(corrupt(
            "blean with 64-bit ids, read it with a build that enables wide-ids",
        )),
        Some(h) => Ok(h),
        None => Err(corrupt("not a blean file")),
    }
}

/// The 32-bit counts of a narrow end record.
#[allow(clippy::useless_conversion, reason = "Ix is u32 by default")]
fn narrow(tail: &[u8]) -> Option<Counts> {
    let word = |i: usize| Some(u32::from_le_bytes(*tail.get(i..)?.first_chunk()?).into());
    Some(Counts {
        names: word(0)?,
        levels: word(4)?,
        exprs: word(8)?,
    })
}

/// Whether a `meta` object declares format 3.2.0 or later.
fn flagged(meta: &str) -> bool {
    let v: serde_json::Value = serde_json::from_str(meta).unwrap_or_default();
    let mut parts = v["format"]["version"]
        .as_str()
        .unwrap_or_default()
        .split('.')
        .map(|p| p.parse::<u32>().unwrap_or(0));
    let major = parts.next().unwrap_or(0);
    let minor = parts.next().unwrap_or(0);
    (major, minor) >= (3, 2)
}

fn flag_byte(t: &IndType) -> u8 {
    t.flags.map_or(0, |f| HAS_FLAGS | f.bits())
}

/// Writes records as blean.
#[derive(Debug)]
pub struct Blean<W: Write> {
    out: W,
    buf: Vec<u8>,
    info: Tracker,
    started: bool,
    v2: bool,
}

impl<W: Write> Blean<W> {
    pub fn new(out: W) -> Self {
        Self {
            out,
            buf: Vec::new(),
            info: Tracker::new(),
            started: false,
            v2: false,
        }
    }
}

impl<W: Write> Sink for Blean<W> {
    type Output = W;

    fn record(&mut self, _: Option<Ix>, r: &Record<'_>) -> Result<()> {
        if !self.started {
            self.v2 = matches!(r, Record::Meta(m) if flagged(m));
            let mut magic = if self.v2 { MAGIC_V2 } else { MAGIC };
            magic[7] |= if WIDE_IDS { WIDE } else { 0 };
            self.out.write_all(&magic)?;
            self.started = true;
        }
        let mut buf = postcard::to_extend(r, mem::take(&mut self.buf)).map_err(blean)?;
        if let Some(info) = self.info.observe(r)? {
            buf = postcard::to_extend(&info, buf).map_err(blean)?;
        }
        if let Record::Decl(Decl::Inductive { types, .. }) = r {
            if self.v2 {
                buf.extend(types.iter().map(flag_byte));
            } else if types.iter().any(|t| t.flags.is_some()) {
                return Err(corrupt(
                    "inductive flags in an export whose meta predates format 3.2.0",
                ));
            }
        }
        self.out.write_all(&buf)?;
        buf.clear();
        self.buf = buf;
        Ok(())
    }

    fn finish(mut self) -> Result<W> {
        self.out.flush()?;
        Ok(self.out)
    }
}

/// Whether `bytes` starts like a blean file.
#[must_use]
pub fn sniff(bytes: &[u8]) -> bool {
    header(bytes).is_some()
}

/// The table sizes a complete blean file declares in its last 12 bytes, or 24 when wide,
/// for presizing before reading. [`entries`] checks them against the records.
pub fn counts(bytes: &[u8]) -> Result<Counts> {
    let (_, wide, rest) = open(bytes)?;
    let tail = |n: usize| rest.len().checked_sub(n).map(|at| &rest[at..]);
    if wide == WIDE_IDS {
        let tail = tail(size_of::<Counts>()).ok_or_else(|| corrupt("blean: no end record"))?;
        postcard::from_bytes(tail).map_err(blean)
    } else {
        tail(12)
            .and_then(narrow)
            .ok_or_else(|| corrupt("blean: no end record"))
    }
}

/// The records of a complete blean file with each expression's info.
///
/// Strings borrow from `bytes`. Fails on a missing signature, a truncated stream, bytes
/// after the end, or end counts that disagree with the records before them.
pub fn entries(bytes: &[u8]) -> Result<Entries<'_>> {
    let (v2, wide, rest) = open(bytes)?;
    Ok(Entries {
        rest,
        next: Counts::default(),
        done: false,
        v2,
        wide,
    })
}

/// Iterator returned by [`entries`].
#[derive(Debug)]
pub struct Entries<'b> {
    rest: &'b [u8],
    next: Counts,
    done: bool,
    v2: bool,
    wide: bool,
}

impl<'b> Entries<'b> {
    /// The end record of a narrow file read by a wide build, whose counts postcard would
    /// take as 64-bit.
    fn narrow_end(&self) -> Option<Counts> {
        match self.rest.split_first() {
            Some((&END, tail)) if WIDE_IDS && !self.wide && tail.len() == 12 => narrow(tail),
            _ => None,
        }
    }

    fn step(&mut self) -> Result<(Record<'b>, Option<Info>)> {
        if let Some(counts) = self.narrow_end() {
            self.done = true;
            self.rest = &[];
            return if counts == self.next {
                Ok((Record::End(counts), None))
            } else {
                Err(corrupt("blean: bad end record"))
            };
        }
        let (mut r, rest) = postcard::take_from_bytes::<Record<'b>>(self.rest).map_err(blean)?;
        self.rest = rest;
        if let (true, Record::Decl(Decl::Inductive { types, .. })) = (self.v2, &mut r) {
            let (bytes, rest) = self
                .rest
                .split_at_checked(types.len())
                .ok_or_else(|| corrupt("blean: truncated inductive flags"))?;
            for (t, &b) in types.iter_mut().zip(bytes) {
                t.flags = match b {
                    0 => None,
                    0x20..=0x3f => IndFlags::from_bits(b ^ HAS_FLAGS),
                    _ => return Err(corrupt("blean: bad inductive flags")),
                };
            }
            self.rest = rest;
        }
        if let Record::End(counts) = r {
            self.done = true;
            if counts != self.next || !rest.is_empty() {
                return Err(corrupt("blean: bad end record"));
            }
            return Ok((r, None));
        }
        self.next.assign(&r)?;
        let info = if r.table() == Some(Table::Exprs) {
            let (info, rest) = postcard::take_from_bytes::<Info>(self.rest).map_err(blean)?;
            self.rest = rest;
            Some(info)
        } else {
            None
        };
        Ok((r, info))
    }
}

impl<'b> Iterator for Entries<'b> {
    type Item = Result<(Record<'b>, Option<Info>)>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }
        let r = self.step();
        self.done |= r.is_err();
        Some(r)
    }
}

/// Replay a complete blean file into `sink`.
pub fn read<S: Sink>(bytes: &[u8], mut sink: S) -> Result<S::Output> {
    let mut next = Counts::default();
    for e in entries(bytes)? {
        let r = e?.0;
        sink.record(next.assign(&r)?, &r)?;
    }
    sink.finish()
}

/// How much of a stream [`read_from`] holds at least, short of its end.
const WINDOW: usize = 1 << 20;

/// Replay a blean stream into `sink`, holding a window of it rather than the whole.
pub fn read_from<S: Sink>(mut input: impl Read, mut sink: S) -> Result<S::Output> {
    let (mut buf, mut at, mut eof) = (Vec::new(), 0, false);
    // drop what was read and hold at least `want` bytes, or all that is left
    let mut fill = |buf: &mut Vec<u8>, at: &mut usize, eof: &mut bool, want: usize| {
        buf.drain(..mem::take(at));
        while !*eof && buf.len() < want {
            *eof = input.by_ref().take(WINDOW as u64).read_to_end(buf)? == 0;
        }
        Ok::<_, std::io::Error>(())
    };
    fill(&mut buf, &mut at, &mut eof, WINDOW)?;
    let (v2, wide, rest) = open(&buf)?;
    at = buf.len() - rest.len();
    let (mut next, mut ids, mut want) = (Counts::default(), Counts::default(), WINDOW);
    loop {
        if !eof && buf.len() - at < want {
            fill(&mut buf, &mut at, &mut eof, want)?;
        }
        let mut e = Entries {
            rest: &buf[at..],
            next,
            done: false,
            v2,
            wide,
        };
        match e.step() {
            Ok((r, _)) => {
                sink.record(ids.assign(&r)?, &r)?;
                if e.done {
                    return sink.finish();
                }
                (next, at, want) = (e.next, buf.len() - e.rest.len(), WINDOW);
            }
            // a record longer than the window: hold more and read it again
            Err(_) if !eof => want = (buf.len() - at) * 2,
            Err(e) => return Err(e),
        }
    }
}
