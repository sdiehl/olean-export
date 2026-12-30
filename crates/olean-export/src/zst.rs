//! Exports in any form: NDJSON or blean, plain or zstd compressed.
//!
//! A compressed export is read as a stream, never held whole.

use crate::{blean, error::Result, ndjson, record::Sink};
use std::{
    fs::File,
    io::{self, BufRead, BufWriter, Read, Write},
    path::Path,
};

const MAGIC: [u8; 4] = [0x28, 0xb5, 0x2f, 0xfd];

/// Whether `bytes` starts like a zstd frame.
#[must_use]
pub fn sniff(bytes: &[u8]) -> bool {
    bytes.starts_with(&MAGIC)
}

#[cfg(feature = "zstd")]
fn decoder(bytes: &[u8]) -> Result<impl BufRead + '_> {
    let stream = zstd::Decoder::with_buffer(bytes)?;
    Ok(std::io::BufReader::with_capacity(1 << 20, stream))
}

#[cfg(not(feature = "zstd"))]
fn decoder(_: &[u8]) -> Result<std::io::Empty> {
    Err(crate::error::corrupt(
        "zstd compressed export, read it with a build that enables zstd",
    ))
}

/// Open a zstd compressed export as a stream, with whether its first bytes say blean.
pub(crate) fn plain(bytes: &[u8]) -> Result<(bool, impl BufRead + '_)> {
    let mut stream = decoder(bytes)?;
    let mut head = Vec::with_capacity(blean::MAGIC.len());
    Read::by_ref(&mut stream)
        .take(blean::MAGIC.len() as u64)
        .read_to_end(&mut head)?;
    Ok((
        blean::sniff(&head),
        std::io::Cursor::new(head).chain(stream),
    ))
}

/// Whether an export, compressed or not, is blean rather than NDJSON.
pub fn is_blean(bytes: &[u8]) -> Result<bool> {
    if !sniff(bytes) {
        return Ok(blean::sniff(bytes));
    }
    let mut head = [0; 8];
    let n = decoder(bytes)?.read(&mut head)?;
    Ok(blean::sniff(&head[..n]))
}

/// Replay an export into `sink`, whichever form it is in.
pub fn read<S: Sink>(bytes: &[u8], sink: S) -> Result<S::Output> {
    if blean::sniff(bytes) {
        blean::read(bytes, sink)
    } else if sniff(bytes) {
        match plain(bytes)? {
            (true, r) => blean::read_from(r, sink),
            (false, r) => ndjson::read(r, sink),
        }
    } else {
        ndjson::read(bytes, sink)
    }
}

/// A file written plain, or zstd compressed at a level.
pub(crate) enum Packed {
    Plain(BufWriter<File>),
    #[cfg(feature = "zstd")]
    Zstd(Box<zstd::Encoder<'static, BufWriter<File>>>),
}

impl Packed {
    pub(crate) fn create(path: &Path, level: Option<i32>) -> Result<Self> {
        let file = BufWriter::with_capacity(1 << 20, File::create(path)?);
        match level {
            None => Ok(Self::Plain(file)),
            #[cfg(feature = "zstd")]
            Some(level) => Ok(Self::Zstd(Box::new(zstd::Encoder::new(file, level)?))),
            #[cfg(not(feature = "zstd"))]
            Some(_) => Err(crate::error::corrupt(
                "this build cannot write zstd, enable the zstd feature",
            )),
        }
    }

    /// End the frame, if any, and flush.
    pub(crate) fn finish(self) -> io::Result<()> {
        match self {
            Self::Plain(mut w) => w.flush(),
            #[cfg(feature = "zstd")]
            Self::Zstd(w) => w.finish()?.flush(),
        }
    }
}

impl Write for Packed {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match self {
            Self::Plain(w) => w.write(buf),
            #[cfg(feature = "zstd")]
            Self::Zstd(w) => w.write(buf),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        match self {
            Self::Plain(w) => w.flush(),
            #[cfg(feature = "zstd")]
            Self::Zstd(w) => w.flush(),
        }
    }
}
