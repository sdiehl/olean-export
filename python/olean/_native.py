"""The shared library: where it is found, its functions, and the Arrow structs."""

import ctypes as C
import os
import sys
from pathlib import Path


class OleanError(Exception):
    """A library could not be read."""


def _load():
    name = {"darwin": "libolean.dylib", "win32": "olean.dll"}.get(
        sys.platform, "libolean.so"
    )
    here = Path(__file__).parent
    bundled = [p for p in here.iterdir() if p.suffix in (".so", ".pyd")]
    for path in [
        os.environ.get("OLEAN_LIB"),
        *bundled,
        here.parents[1] / "target" / "release" / name,
    ]:
        if path and Path(path).exists():
            return C.CDLL(str(path))
    raise OSError(
        f"{name} not found; build it with `cargo build --release -p olean-ffi`"
    )


class Schema(C.Structure):
    pass


Schema._fields_ = [
    ("format", C.c_char_p),
    ("name", C.c_char_p),
    ("metadata", C.c_void_p),
    ("flags", C.c_int64),
    ("n_children", C.c_int64),
    ("children", C.POINTER(C.POINTER(Schema))),
    ("dictionary", C.c_void_p),
    ("release", C.c_void_p),
    ("private_data", C.c_void_p),
]


class Array(C.Structure):
    pass


Array._fields_ = [
    ("length", C.c_int64),
    ("null_count", C.c_int64),
    ("offset", C.c_int64),
    ("n_buffers", C.c_int64),
    ("n_children", C.c_int64),
    ("buffers", C.POINTER(C.c_void_p)),
    ("children", C.POINTER(C.POINTER(Array))),
    ("dictionary", C.c_void_p),
    ("release", C.c_void_p),
    ("private_data", C.c_void_p),
]

ffi = _load()
_H, _S, _Z, _P = C.c_void_p, C.c_char_p, C.c_size_t, C.c_void_p
_SS = C.POINTER(C.c_char_p)
for fn, res, args in [
    ("olean_error", _S, []),
    ("olean_string_free", None, [_P]),
    ("olean_allow_unknown_lean", None, [C.c_bool]),
    ("olean_load", _H, [_SS, _Z, _SS, _Z]),
    ("olean_free", None, [_H]),
    ("olean_lean_version", _P, [_H]),
    ("olean_len", _Z, [_H]),
    ("olean_contains", C.c_bool, [_H, _S]),
    ("olean_declarations", _H, [_H, C.c_uint32, _Z]),
    ("olean_dependencies", _H, [_H]),
    ("olean_modules", _H, [_H]),
    ("olean_imports", _H, [_H]),
    ("olean_extensions", _P, [_H, _S]),
    ("olean_file_extensions", _P, [_S]),
    ("olean_declaration", _P, [_H, _S]),
    ("olean_declaration_str", _P, [_H, _S, C.c_bool, _Z]),
    ("olean_expr", _P, [_H, C.c_uint32]),
    ("olean_expr_str", _P, [_H, C.c_uint32, C.c_bool, _Z]),
    ("olean_expr_constants", _P, [_H, C.c_uint32]),
    ("olean_table_len", _Z, [_H]),
    ("olean_table_array", C.POINTER(Array), [_H]),
    ("olean_table_schema", C.POINTER(Schema), [_H]),
    ("olean_array_free", None, [_P]),
    ("olean_schema_free", None, [_P]),
    ("olean_table_free", None, [_H]),
]:
    f = getattr(ffi, fn)
    f.restype, f.argtypes = res, args


def check(result):
    if not result:
        raise OleanError(ffi.olean_error().decode("utf-8", "replace"))
    return result


def string(ptr):
    try:
        return C.string_at(check(ptr)).decode()
    finally:
        ffi.olean_string_free(ptr)


def strings(items):
    items = [os.fspath(s).encode() for s in items]
    return (C.c_char_p * len(items))(*items), len(items)


_py = C.pythonapi
_py.PyCapsule_New.restype = C.py_object
_py.PyCapsule_New.argtypes = [C.c_void_p, C.c_char_p, C.c_void_p]
_py.PyCapsule_GetPointer.restype = C.c_void_p
_py.PyCapsule_GetPointer.argtypes = [C.c_void_p, C.c_char_p]
_DESTRUCTOR = C.CFUNCTYPE(None, C.c_void_p)


def _capsule(name, free):
    # the capsule owns the struct: a consumer moves the contents out, and we free the rest
    destroy = _DESTRUCTOR(lambda cap: free(_py.PyCapsule_GetPointer(cap, name)))
    return lambda ptr: _py.PyCapsule_New(C.cast(ptr, C.c_void_p), name, destroy)


array_capsule = _capsule(b"arrow_array", ffi.olean_array_free)
schema_capsule = _capsule(b"arrow_schema", ffi.olean_schema_free)
