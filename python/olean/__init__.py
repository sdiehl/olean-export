"""Read compiled Lean 4 libraries (`.olean` files) without running Lean.

    import olean

    lib = olean.load("Mathlib", project="path/to/project")
    decls = lib.declarations().to_polars()
    edges = lib.dependencies().to_polars()
    print(lib["Nat.add_comm"].type)

Tables implement the Arrow PyCapsule interface, so pyarrow, Polars, pandas and DuckDB take
them without copying. Nothing here needs any of those installed.
"""

import ctypes as C
import html
import json
import os
import sys
from pathlib import Path

__all__ = [
    "Decl",
    "Expr",
    "Library",
    "OleanError",
    "Table",
    "allow_unknown_lean",
    "extensions",
    "load",
    "search_path",
    "toolchain_path",
]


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


class _Schema(C.Structure):
    pass


_Schema._fields_ = [
    ("format", C.c_char_p),
    ("name", C.c_char_p),
    ("metadata", C.c_void_p),
    ("flags", C.c_int64),
    ("n_children", C.c_int64),
    ("children", C.POINTER(C.POINTER(_Schema))),
    ("dictionary", C.c_void_p),
    ("release", C.c_void_p),
    ("private_data", C.c_void_p),
]


class _Array(C.Structure):
    pass


_Array._fields_ = [
    ("length", C.c_int64),
    ("null_count", C.c_int64),
    ("offset", C.c_int64),
    ("n_buffers", C.c_int64),
    ("n_children", C.c_int64),
    ("buffers", C.POINTER(C.c_void_p)),
    ("children", C.POINTER(C.POINTER(_Array))),
    ("dictionary", C.c_void_p),
    ("release", C.c_void_p),
    ("private_data", C.c_void_p),
]

_lib = _load()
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
    ("olean_table_array", C.POINTER(_Array), [_H]),
    ("olean_table_schema", C.POINTER(_Schema), [_H]),
    ("olean_array_free", None, [_P]),
    ("olean_schema_free", None, [_P]),
    ("olean_table_free", None, [_H]),
]:
    f = getattr(_lib, fn)
    f.restype, f.argtypes = res, args


def _check(result):
    if not result:
        raise OleanError(_lib.olean_error().decode("utf-8", "replace"))
    return result


def _str(ptr):
    try:
        return C.string_at(_check(ptr)).decode()
    finally:
        _lib.olean_string_free(ptr)


def _strs(items):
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


_array_capsule = _capsule(b"arrow_array", _lib.olean_array_free)
_schema_capsule = _capsule(b"arrow_schema", _lib.olean_schema_free)


def allow_unknown_lean(yes=True):
    """Read oleans from Lean releases newer than this build knows, at your own risk."""
    _lib.olean_allow_unknown_lean(yes)


def toolchain_path(toolchain):
    """Where elan keeps the oleans of a toolchain such as `leanprover/lean4:v4.35.0`."""
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    name = toolchain.strip().replace("/", "--").replace(":", "---")
    return home / "toolchains" / name / "lib" / "lean"


def search_path(project="."):
    """The olean directories of a Lake project: its build, its packages, its toolchain.

    Looks at what is on disk and runs neither `lake` nor `lean`, so the project has to be
    built already.
    """
    start = Path(project).expanduser().resolve()
    root = next(
        (d for d in [start, *start.parents] if (d / "lean-toolchain").is_file()), start
    )
    dirs = [root / ".lake" / "build" / "lib" / "lean"]
    dirs += sorted((root / ".lake" / "packages").glob("*/.lake/build/lib/lean"))
    if (root / "lean-toolchain").is_file():
        dirs.append(toolchain_path((root / "lean-toolchain").read_text()))
    return [d for d in dirs if d.is_dir()]


def load(roots, path=None, project=None):
    """Load modules and everything they import.

    `roots` is a module name or several. `path` lists the directories to find oleans in.
    Without it they come from the Lake project at `project`, or else from `LEAN_PATH`, or
    else from the project around the working directory.
    """
    roots = [roots] if isinstance(roots, str) else list(roots)
    if path is None:
        if project is not None or not os.environ.get("LEAN_PATH"):
            path = search_path(project or ".")
            if not path:
                raise OleanError(f"no oleans found for the project at {project or '.'}")
    elif isinstance(path, (str, os.PathLike)):
        path = [path]
    return Library(_check(_lib.olean_load(*_strs(path or []), *_strs(roots))))


def extensions(path):
    """What one olean file records beyond its declarations: docstrings, attributes, ranges."""
    return json.loads(_str(_lib.olean_file_extensions(os.fspath(path).encode())))


class Table:
    """A table of columns in Arrow's layout.

    Hand it to anything that speaks Arrow (`pyarrow.table(t)`, `polars.DataFrame(t)`), or
    use the `to_*` methods. `to_pydict` and `to_pylist` need no other package.
    """

    def __init__(self, handle):
        self._h = handle

    def __del__(self):
        _lib.olean_table_free(self._h)

    def __len__(self):
        return _lib.olean_table_len(self._h)

    def __repr__(self):
        return f"<olean.Table {len(self)} rows: {', '.join(self.columns)}>"

    def __arrow_c_schema__(self):
        return _schema_capsule(_check(_lib.olean_table_schema(self._h)))

    def __arrow_c_array__(self, requested_schema=None):
        return self.__arrow_c_schema__(), _array_capsule(
            _check(_lib.olean_table_array(self._h))
        )

    @property
    def columns(self):
        schema = _check(_lib.olean_table_schema(self._h))
        try:
            s = schema.contents
            return [s.children[i].contents.name.decode() for i in range(s.n_children)]
        finally:
            _lib.olean_schema_free(schema)

    def to_arrow(self):
        """A `pyarrow.Table` sharing this table's memory."""
        import pyarrow as pa

        return pa.Table.from_batches([pa.record_batch(self)])

    def to_polars(self):
        """A `polars.DataFrame` sharing this table's memory."""
        import polars as pl

        return pl.DataFrame(self)

    def to_pandas(self):
        """A `pandas.DataFrame`, through pyarrow if it is installed."""
        try:
            return self.to_arrow().to_pandas()
        except ImportError:
            import pandas as pd

            return pd.DataFrame(self.to_pydict())

    def write_parquet(self, path, **options):
        """Write the table as Parquet with pyarrow."""
        import pyarrow.parquet as pq

        pq.write_table(self.to_arrow(), os.fspath(path), **options)

    def to_pydict(self, limit=None):
        """Columns as lists, `{name: [values]}`, of at most `limit` rows."""
        schema = _check(_lib.olean_table_schema(self._h))
        array = _check(_lib.olean_table_array(self._h))
        try:
            s, a = schema.contents, array.contents
            n = a.length if limit is None else min(limit, a.length)
            return {
                s.children[i].contents.name.decode(): _column(
                    s.children[i].contents.format, a.children[i].contents, n
                )
                for i in range(s.n_children)
            }
        finally:
            _lib.olean_array_free(array)
            _lib.olean_schema_free(schema)

    def to_pylist(self, limit=None):
        """Rows as dictionaries, at most `limit` of them."""
        cols = self.to_pydict(limit)
        return [dict(zip(cols, row)) for row in zip(*cols.values())]

    def _repr_html_(self):
        def cell(v):
            return "" if v is None else html.escape(str(v)[:120])

        head = "".join(f"<th>{html.escape(c)}</th>" for c in self.columns)
        body = "".join(
            "<tr>" + "".join(f"<td>{cell(v)}</td>" for v in r.values()) + "</tr>"
            for r in self.to_pylist(10)
        )
        return f"<table><tr>{head}</tr>{body}</table><p>{len(self)} rows</p>"


def _bits(addr, n):
    data = C.string_at(addr, (n + 7) // 8)
    return [bool(data[i >> 3] >> (i & 7) & 1) for i in range(n)]


def _column(fmt, a, n):
    buffers = a.buffers
    if fmt == b"b":
        return _bits(buffers[1], n)
    if fmt == b"I":
        values = list((C.c_uint32 * n).from_address(buffers[1])) if n else []
    elif fmt == b"U":
        offsets = (C.c_int64 * (n + 1)).from_address(buffers[1])
        data = C.string_at(buffers[2], offsets[n]) if buffers[2] else b""
        values = [data[offsets[i] : offsets[i + 1]].decode() for i in range(n)]
    else:
        raise OleanError(f"unexpected column format {fmt!r}")
    if buffers[0]:
        values = [v if ok else None for v, ok in zip(values, _bits(buffers[0], n))]
    return values


class Library:
    """Loaded modules: tables over all their declarations, and each one by name."""

    def __init__(self, handle):
        self._h = handle

    def __del__(self):
        _lib.olean_free(self._h)

    def __len__(self):
        return _lib.olean_len(self._h)

    def __contains__(self, name):
        return _lib.olean_contains(self._h, name.encode())

    def __getitem__(self, name):
        try:
            info = _str(_lib.olean_declaration(self._h, name.encode()))
        except OleanError as e:
            raise KeyError(name) from e
        return Decl(self, json.loads(info))

    def get(self, name, default=None):
        return self[name] if name in self else default

    def __repr__(self):
        return f"<olean.Library {len(self)} declarations, Lean {self.lean_version}>"

    @property
    def lean_version(self):
        return _str(_lib.olean_lean_version(self._h))

    def declarations(self, exact=False, values=False, max_chars=0):
        """One row per declaration.

        Columns: `name`, `module`, `kind`, `type`, `doc`, `line`, `end_line`, `universes`,
        `internal`, `reducibility`, and the flags `simp`, `instance`, `class`, `structure`,
        `protected`, `noncomputable`, `deprecated`.

        `type` is written for reading: implicit arguments and universes are left out and
        common operators are infix, so it is not Lean source and does not round-trip.
        `exact=True` adds `type_exact` with nothing left out. `values=True` adds `value`,
        the bodies of definitions and the proofs of theorems, which can be very large;
        `max_chars` cuts every printed term off at that length.
        """
        flags = (1 if exact else 0) | (2 if values else 0)
        return Table(_check(_lib.olean_declarations(self._h, flags, max_chars)))

    def dependencies(self):
        """One row per use of one declaration by another.

        `source` and `target` are row numbers of `declarations()`. `in_type` and
        `in_value` say where the use is: the statement, or the body or proof.
        """
        return Table(_check(_lib.olean_dependencies(self._h)))

    def modules(self):
        """One row per module: `module`, `path`, `declarations`."""
        return Table(_check(_lib.olean_modules(self._h)))

    def imports(self):
        """One row per import: `module`, `import`."""
        return Table(_check(_lib.olean_imports(self._h)))

    def extensions(self, module):
        """What a module records beyond its declarations, decoded into a dictionary."""
        return json.loads(_str(_lib.olean_extensions(self._h, module.encode())))


class Decl:
    """One declaration. `type` and `value` are terms, read only when asked for."""

    def __init__(self, lib, info):
        self._lib, self._info = lib, info
        self.name = info["name"]
        self.kind = info["kind"]
        self.module = info["module"]
        self.row = info["row"]
        self.universes = info["universes"]
        self.type = Expr(lib, info["type"])
        self.value = None if info["value"] is None else Expr(lib, info["value"])

    def __getattr__(self, key):
        # what only some kinds have: constructors, inductive, params, indices, fields
        try:
            return self._info[key]
        except KeyError:
            raise AttributeError(key) from None

    def __repr__(self):
        return f"<olean.Decl {self.kind} {self.name}>"

    def __str__(self):
        return self.pretty()

    def pretty(self, max_chars=0):
        """The declaration written for reading."""
        return self._print(True, max_chars)

    def exact(self, max_chars=0):
        """The declaration with every argument and universe written out."""
        return self._print(False, max_chars)

    def _print(self, pretty, max_chars):
        h = self._lib._h
        return _str(
            _lib.olean_declaration_str(h, self.name.encode(), pretty, max_chars)
        )


class Expr:
    """A term of the kernel language.

    `kind` is one of `bvar`, `sort`, `const`, `app`, `lam`, `pi`, `let`, `nat`, `str`,
    `proj`, and the other attributes depend on it: `fn` and `arg` for an application,
    `name`, `binder`, `type` and `body` for a binder, `name` and `levels` for a constant.
    Subterms are terms too.
    """

    _TERMS = ("fn", "arg", "type", "body", "expr")

    def __init__(self, lib, id):
        self._lib, self.id = lib, id

    @property
    def _node(self):
        node = self.__dict__.get("_cached")
        if node is None:
            node = json.loads(_str(_lib.olean_expr(self._lib._h, self.id)))
            if node["kind"] != "let" and "value" in node:
                node["literal"] = node.pop("value")
            self.__dict__["_cached"] = node
        return node

    def __getattr__(self, key):
        if key.startswith("_"):
            raise AttributeError(key)
        node = self._node
        if key == "value" and "literal" in node:
            return node["literal"]
        if key not in node:
            raise AttributeError(f"a {node['kind']} term has no {key}")
        terms = self._TERMS + (("value",) if node["kind"] == "let" else ())
        return Expr(self._lib, node[key]) if key in terms else node[key]

    @property
    def children(self):
        """The immediate subterms, in order."""
        node = self._node
        keys = ("fn", "arg", "type", "value", "body", "expr")
        if node["kind"] != "let":
            keys = self._TERMS
        return [Expr(self._lib, node[k]) for k in keys if k in node]

    def spine(self):
        """An application as its head and arguments: `f a b` gives `(f, [a, b])`."""
        head, args = self, []
        while head.kind == "app":
            args.append(head.arg)
            head = head.fn
        return head, args[::-1]

    def constants(self):
        """The names of the constants the term mentions, sorted."""
        return json.loads(_str(_lib.olean_expr_constants(self._lib._h, self.id)))

    def pretty(self, max_chars=0):
        """The term written for reading."""
        return _str(_lib.olean_expr_str(self._lib._h, self.id, True, max_chars))

    def exact(self, max_chars=0):
        """The term with every argument and universe written out."""
        return _str(_lib.olean_expr_str(self._lib._h, self.id, False, max_chars))

    def __str__(self):
        return self.pretty()

    def __repr__(self):
        return f"<olean.Expr {self.kind} {self.pretty(60)}>"

    def __eq__(self, other):
        return (
            isinstance(other, Expr) and self._lib is other._lib and self.id == other.id
        )

    def __hash__(self):
        return hash(self.id)
