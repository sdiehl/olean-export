pub(crate) use olean_core::{internal::corrupt, Error, Result};

pub(crate) fn json(e: serde_json::Error) -> Error {
    Error::Json(e.into())
}

pub(crate) fn blean(e: postcard::Error) -> Error {
    Error::Postcard(e.into())
}
