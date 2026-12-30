use crate::olean::SUPPORTED;
use std::{
    fmt::Display,
    io,
    path::{Path, PathBuf},
};

/// Everything that can go wrong loading oleans or writing an export.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum Error {
    #[error(transparent)]
    Io(#[from] io::Error),
    #[error("module {0} not found on the search path")]
    ModuleNotFound(String),
    #[error("unknown constant {0}")]
    UnknownConstant(String),
    #[error("not an olean file")]
    NotOlean,
    #[error("unsupported olean format {0}")]
    Format(u8),
    #[error(
        "built by Lean {0}, but only 4.{lo} to 4.{hi} are supported (--allow-unknown-lean reads it anyway)",
        lo = SUPPORTED.start(),
        hi = SUPPORTED.end()
    )]
    UnsupportedLean(String),
    /// The library was called in a way it does not support.
    #[error("{0}")]
    Misuse(&'static str),
    /// The file is malformed, or the environment it describes is inconsistent.
    #[error("{0}")]
    Corrupt(String),
    #[error("{}: {source}", path.display())]
    File { path: PathBuf, source: Box<Self> },
    #[error(transparent)]
    Json(Box<dyn std::error::Error + Send + Sync>),
    #[error(transparent)]
    Fmt(#[from] std::fmt::Error),
    #[error("blean: {0}")]
    Postcard(Box<dyn std::error::Error + Send + Sync>),
    #[error(transparent)]
    Threads(#[from] rayon::ThreadPoolBuildError),
}

pub type Result<T, E = Error> = std::result::Result<T, E>;

pub fn corrupt(msg: impl Display) -> Error {
    Error::Corrupt(msg.to_string())
}

pub fn at(path: &Path) -> impl FnOnce(Error) -> Error + '_ {
    move |e| Error::File {
        path: path.to_owned(),
        source: Box::new(e),
    }
}
