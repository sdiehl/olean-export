"""Where the oleans of a project or a toolchain are."""

from __future__ import annotations

import os
from pathlib import Path


def toolchain_path(toolchain: str) -> Path:
    """Where elan keeps the oleans of a toolchain such as `leanprover/lean4:v4.35.0`."""
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    name = toolchain.strip().replace("/", "--").replace(":", "---")
    return home / "toolchains" / name / "lib" / "lean"


def search_path(project: str | os.PathLike[str] = ".") -> list[Path]:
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
