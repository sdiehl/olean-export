"""Loading libraries."""

from __future__ import annotations

import json
import os
from collections.abc import Iterable
from typing import Any, Union

from ._native import OleanError, check, ffi, string, strings
from .paths import search_path
from .table import Table
from .term import Decl

PathLike = Union[str, "os.PathLike[str]"]


def allow_unknown_lean(yes: bool = True) -> None:
    """Read oleans from Lean releases newer than this build knows, at your own risk."""
    ffi.olean_allow_unknown_lean(yes)


def load(
    roots: str | Iterable[str],
    path: PathLike | Iterable[PathLike] | None = None,
    project: PathLike | None = None,
) -> Library:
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
    return Library(check(ffi.olean_load(*strings(path or []), *strings(roots))))


def extensions(path: PathLike) -> dict[str, Any]:
    """What one olean file records beyond its declarations: docstrings, attributes, ranges."""
    return json.loads(string(ffi.olean_file_extensions(os.fspath(path).encode())))


class Library:
    """Loaded modules: tables over all their declarations, and each one by name."""

    def __init__(self, handle):
        self._h = handle

    def __del__(self):
        ffi.olean_free(self._h)

    def __len__(self) -> int:
        return ffi.olean_len(self._h)

    def __contains__(self, name: str) -> bool:
        return ffi.olean_contains(self._h, name.encode())

    def __getitem__(self, name: str) -> Decl:
        try:
            info = string(ffi.olean_declaration(self._h, name.encode()))
        except OleanError as e:
            raise KeyError(name) from e
        return Decl(self, json.loads(info))

    def get(self, name: str, default: Any = None) -> Decl | Any:
        return self[name] if name in self else default

    def __repr__(self) -> str:
        return f"<olean.Library {len(self)} declarations, Lean {self.lean_version}>"

    @property
    def lean_version(self) -> str:
        return string(ffi.olean_lean_version(self._h))

    def declarations(
        self, exact: bool = False, values: bool = False, max_chars: int = 0
    ) -> Table:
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
        return Table(check(ffi.olean_declarations(self._h, flags, max_chars)))

    def dependencies(self) -> Table:
        """One row per use of one declaration by another.

        `source` and `target` are row numbers of `declarations()`. `in_type` and
        `in_value` say where the use is: the statement, or the body or proof.
        """
        return Table(check(ffi.olean_dependencies(self._h)))

    def modules(self) -> Table:
        """One row per module: `module`, `path`, `declarations`."""
        return Table(check(ffi.olean_modules(self._h)))

    def imports(self) -> Table:
        """One row per import: `module`, `import`."""
        return Table(check(ffi.olean_imports(self._h)))

    def extensions(self, module: str) -> dict[str, Any]:
        """What a module records beyond its declarations, decoded into a dictionary."""
        return json.loads(string(ffi.olean_extensions(self._h, module.encode())))
