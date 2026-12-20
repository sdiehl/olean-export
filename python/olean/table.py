"""Tables in Arrow's layout."""

from __future__ import annotations

import ctypes as C
import html
import os
from typing import Any

from ._native import OleanError, array_capsule, check, ffi, schema_capsule


class Table:
    """A table of columns in Arrow's layout.

    Hand it to anything that speaks Arrow (`pyarrow.table(t)`, `polars.DataFrame(t)`), or
    use the `to_*` methods. `to_pydict` and `to_pylist` need no other package.
    """

    def __init__(self, handle):
        self._h = handle

    def __del__(self):
        ffi.olean_table_free(self._h)

    def __len__(self) -> int:
        return ffi.olean_table_len(self._h)

    def __repr__(self) -> str:
        return f"<olean.Table {len(self)} rows: {', '.join(self.columns)}>"

    def __arrow_c_schema__(self):
        return schema_capsule(check(ffi.olean_table_schema(self._h)))

    def __arrow_c_array__(self, requested_schema=None):
        return self.__arrow_c_schema__(), array_capsule(
            check(ffi.olean_table_array(self._h))
        )

    @property
    def columns(self) -> list[str]:
        schema = check(ffi.olean_table_schema(self._h))
        try:
            s = schema.contents
            return [s.children[i].contents.name.decode() for i in range(s.n_children)]
        finally:
            ffi.olean_schema_free(schema)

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

    def write_parquet(self, path: str | os.PathLike[str], **options: Any) -> None:
        """Write the table as Parquet with pyarrow."""
        import pyarrow.parquet as pq

        pq.write_table(self.to_arrow(), os.fspath(path), **options)

    def to_pydict(self, limit: int | None = None) -> dict[str, list[Any]]:
        """Columns as lists, `{name: [values]}`, of at most `limit` rows."""
        schema = check(ffi.olean_table_schema(self._h))
        array = check(ffi.olean_table_array(self._h))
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
            ffi.olean_array_free(array)
            ffi.olean_schema_free(schema)

    def to_pylist(self, limit: int | None = None) -> list[dict[str, Any]]:
        """Rows as dictionaries, at most `limit` of them."""
        cols = self.to_pydict(limit)
        return [dict(zip(cols, row)) for row in zip(*cols.values())]

    def _repr_html_(self) -> str:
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
