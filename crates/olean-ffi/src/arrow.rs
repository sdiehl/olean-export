//! Columns in Arrow's layout and their export through the Arrow C data interface.

use std::{
    ffi::{c_char, c_void, CStr, CString},
    ptr,
    sync::Arc,
};

#[repr(C)]
#[derive(Debug)]
pub struct ArrowSchema {
    format: *const c_char,
    name: *const c_char,
    metadata: *const c_char,
    flags: i64,
    n_children: i64,
    children: *mut *mut Self,
    dictionary: *mut Self,
    release: Option<unsafe extern "C" fn(*mut Self)>,
    private_data: *mut c_void,
}

#[repr(C)]
#[derive(Debug)]
pub struct ArrowArray {
    length: i64,
    null_count: i64,
    offset: i64,
    n_buffers: i64,
    n_children: i64,
    buffers: *mut *const c_void,
    children: *mut *mut Self,
    dictionary: *mut Self,
    release: Option<unsafe extern "C" fn(*mut Self)>,
    private_data: *mut c_void,
}

const NULLABLE: i64 = 2;

/// One column, or the struct of columns that a table is.
#[derive(Debug)]
pub(crate) struct Col {
    name: CString,
    format: &'static CStr,
    len: usize,
    nulls: usize,
    /// Validity first, then what the format asks for. Words keep every buffer aligned.
    buffers: Vec<Option<Vec<u64>>>,
    children: Vec<Self>,
}

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks(8)
        .map(|c| {
            let mut w = [0; 8];
            w[..c.len()].copy_from_slice(c);
            u64::from_ne_bytes(w)
        })
        .collect()
}

/// A bitmap, least significant bit first, and how many bits are off.
fn bits(items: impl Iterator<Item = bool>) -> (Vec<u64>, usize) {
    let (mut bytes, mut off) = (Vec::new(), 0);
    for (i, on) in items.enumerate() {
        if i % 8 == 0 {
            bytes.push(0u8);
        }
        if on {
            bytes[i / 8] |= 1 << (i % 8);
        } else {
            off += 1;
        }
    }
    (words(&bytes), off)
}

impl Col {
    fn new(name: &str, format: &'static CStr, len: usize) -> Self {
        Self {
            name: CString::new(name).expect("column names have no NUL"),
            format,
            len,
            nulls: 0,
            buffers: vec![None],
            children: Vec::new(),
        }
    }

    fn valid(mut self, present: impl Iterator<Item = bool>) -> Self {
        let (map, nulls) = bits(present);
        if nulls > 0 {
            self.nulls = nulls;
            self.buffers[0] = Some(map);
        }
        self
    }

    pub(crate) fn strs<S: AsRef<str>>(name: &str, items: &[Option<S>]) -> Self {
        let mut data = Vec::new();
        let mut offsets = vec![0u64];
        for s in items {
            data.extend_from_slice(s.as_ref().map_or("", AsRef::as_ref).as_bytes());
            offsets.push(data.len() as u64);
        }
        let mut col = Self::new(name, c"U", items.len());
        col.buffers.extend([Some(offsets), Some(words(&data))]);
        col.valid(items.iter().map(Option::is_some))
    }

    pub(crate) fn u32s(name: &str, items: &[Option<u32>]) -> Self {
        let bytes: Vec<u8> = items
            .iter()
            .flat_map(|v| v.unwrap_or(0).to_ne_bytes())
            .collect();
        let mut col = Self::new(name, c"I", items.len());
        col.buffers.push(Some(words(&bytes)));
        col.valid(items.iter().map(Option::is_some))
    }

    pub(crate) fn bools(name: &str, items: &[bool]) -> Self {
        let mut col = Self::new(name, c"b", items.len());
        col.buffers.push(Some(bits(items.iter().copied()).0));
        col
    }

    pub(crate) fn table(cols: Vec<Self>) -> Self {
        let mut col = Self::new("", c"+s", cols.first().map_or(0, |c| c.len));
        col.children = cols;
        col
    }

    pub(crate) const fn len(&self) -> usize {
        self.len
    }
}

/// What an exported struct points into, alive until its `release`.
struct Held<T> {
    _root: Arc<Col>,
    buffers: Vec<*const c_void>,
    children: Vec<*mut T>,
}

#[allow(clippy::unnecessary_box_returns)]
fn hold<T>(root: &Arc<Col>, col: &Col, child: impl Fn(&Col) -> T) -> Box<Held<T>> {
    Box::new(Held {
        _root: Arc::clone(root),
        buffers: col
            .buffers
            .iter()
            .map(|b| b.as_ref().map_or(ptr::null(), |v| v.as_ptr().cast()))
            .collect(),
        children: col
            .children
            .iter()
            .map(|c| Box::into_raw(Box::new(child(c))))
            .collect(),
    })
}

pub(crate) fn array(root: &Arc<Col>) -> ArrowArray {
    fn export(root: &Arc<Col>, col: &Col) -> ArrowArray {
        let mut held = hold(root, col, |c| export(root, c));
        ArrowArray {
            length: col.len as i64,
            null_count: col.nulls as i64,
            offset: 0,
            n_buffers: held.buffers.len() as i64,
            n_children: held.children.len() as i64,
            buffers: held.buffers.as_mut_ptr(),
            children: held.children.as_mut_ptr(),
            dictionary: ptr::null_mut(),
            release: Some(release_array),
            private_data: Box::into_raw(held).cast(),
        }
    }
    export(root, root)
}

pub(crate) fn schema(root: &Arc<Col>) -> ArrowSchema {
    fn export(root: &Arc<Col>, col: &Col) -> ArrowSchema {
        let mut held = hold(root, col, |c| export(root, c));
        ArrowSchema {
            format: col.format.as_ptr(),
            name: col.name.as_ptr(),
            metadata: ptr::null(),
            // stable across libraries: whether a column may hold nulls is not up to the data
            flags: if col.buffers[0].is_some() || col.format != c"b" {
                NULLABLE
            } else {
                0
            },
            n_children: held.children.len() as i64,
            children: held.children.as_mut_ptr(),
            dictionary: ptr::null_mut(),
            release: Some(release_schema),
            private_data: Box::into_raw(held).cast(),
        }
    }
    export(root, root)
}

macro_rules! release {
    ($name:ident, $free:ident, $t:ty) => {
        /// The struct's `release` callback: frees what [`hold`] made and its children.
        unsafe extern "C" fn $name(this: *mut $t) {
            let held = Box::from_raw((*this).private_data.cast::<Held<$t>>());
            for &child in &held.children {
                $free(child);
            }
            (*this).release = None;
        }

        /// Release a boxed struct unless a consumer already moved it out, then free the box.
        pub(crate) unsafe fn $free(this: *mut $t) {
            if this.is_null() {
                return;
            }
            if let Some(release) = (*this).release {
                release(this);
            }
            drop(Box::from_raw(this));
        }
    };
}

release!(release_array, free_array, ArrowArray);
release!(release_schema, free_schema, ArrowSchema);
