//! Exports in any form: NDJSON or blean, plain or zstd compressed.
//!
//! Compressed NDJSON is read as a stream, never held whole. Compressed blean is
//! decompressed into memory first, since its reader borrows from the bytes.

use crate::{blean, error::Result, ndjson, record::Sink};
use std::io::{BufRead, Read};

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

/// What a compressed export holds.
pub(crate) enum Plain<R> {
    Blean(Vec<u8>),
    Ndjson(R),
}

/// Open a zstd compressed export, telling its form from its first bytes.
pub(crate) fn plain(bytes: &[u8]) -> Result<Plain<impl BufRead + '_>> {
    let mut stream = decoder(bytes)?;
    let mut head = Vec::with_capacity(blean::MAGIC.len());
    stream
        .by_ref()
        .take(blean::MAGIC.len() as u64)
        .read_to_end(&mut head)?;
    if blean::sniff(&head) {
        stream.read_to_end(&mut head)?;
        return Ok(Plain::Blean(head));
    }
    Ok(Plain::Ndjson(std::io::Cursor::new(head).chain(stream)))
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
            Plain::Blean(b) => blean::read(&b, sink),
            Plain::Ndjson(r) => ndjson::read(r, sink),
        }
    } else {
        ndjson::read(bytes, sink)
    }
}
