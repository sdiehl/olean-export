"""Read compiled Lean 4 libraries (`.olean` files) without running Lean.

    import olean

    lib = olean.load("Mathlib", project="path/to/project")
    decls = lib.declarations().to_polars()
    edges = lib.dependencies().to_polars()
    print(lib["Nat.add_comm"].type)

Tables implement the Arrow PyCapsule interface, so pyarrow, Polars, pandas and DuckDB take
them without copying. Nothing here needs any of those installed.
"""

from ._native import OleanError
from .library import Library, allow_unknown_lean, extensions, load
from .paths import search_path, toolchain_path
from .table import Table
from .term import Decl, Expr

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
