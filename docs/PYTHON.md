# olean

Read compiled Lean 4 libraries from Python, without running Lean. A library loads into Arrow tables of its declarations and of the dependencies between them, and any single declaration can be opened and its terms walked.

The package is a thin `ctypes` layer over a Rust reader ([`olean-core`](https://github.com/sdiehl/olean-export/tree/main/crates/olean-core)). It has no required dependencies. Loading all of `Init` (65,000 declarations) and tabulating it takes under a second.

## Install

In a uv project:

```sh
uv add git+https://github.com/sdiehl/olean-export
```

which records the source in `pyproject.toml`:

```toml
[project]
dependencies = ["olean"]

[tool.uv.sources]
olean = { git = "https://github.com/sdiehl/olean-export" }
```

Add `--tag`, `--branch` or `--rev` to pin it. Without uv, the same thing is a direct reference:

```toml
dependencies = ["olean @ git+https://github.com/sdiehl/olean-export"]
```

Installing from git compiles the reader, so it needs a Rust toolchain ([rustup](https://rustup.rs)). Tagged releases build wheels for Linux and macOS that need neither Rust nor Lean.

The extras `olean[arrow]`, `olean[polars]` and `olean[pandas]` pull in a data frame library.

## Notebooks

A throwaway Jupyter session with everything in it:

```sh
uv run --with "olean @ git+https://github.com/sdiehl/olean-export" \
       --with polars --with jupyterlab jupyter lab
```

A single script carries its own requirements ([inline metadata](https://docs.astral.sh/uv/guides/scripts/)) and runs with `uv run script.py`:

```python
# /// script
# dependencies = ["olean @ git+https://github.com/sdiehl/olean-export", "polars"]
# ///
import olean

lib = olean.load("Mathlib", project="~/mathlib4")
print(lib.declarations().to_polars())
```

Tables display themselves in a notebook, showing their first rows.

## Loading

```python
import olean

lib = olean.load("Mathlib", project="~/mathlib4")
```

`load` takes one module name or several and reads them with everything they import. The oleans are found in one of three ways:

- `project=` names a Lake project. Its build directory, its packages and its toolchain (from `lean-toolchain`, under `~/.elan`) are searched. Nothing is run, so the project must already be built.
- `path=` lists the directories directly, as `LEAN_PATH` would.
- With neither, `LEAN_PATH` is used if set, and otherwise the project around the working directory.

A toolchain's own library needs no project:

```python
lib = olean.load("Init", path=olean.toolchain_path("leanprover/lean4:v4.35.0"))
```

Oleans from a Lean release newer than the reader knows are refused unless `olean.allow_unknown_lean()` is called first.

## Declarations

```python
decls = lib.declarations().to_polars()
```

One row per declaration:

| Column                                                                               | Type | Meaning                                                                      |
| ------------------------------------------------------------------------------------ | ---- | ---------------------------------------------------------------------------- |
| `name`                                                                               | str  | Full name                                                                    |
| `module`                                                                             | str  | Module that declares it                                                      |
| `kind`                                                                               | str  | `theorem`, `def`, `axiom`, `opaque`, `inductive`, `ctor`, `recursor`, `quot` |
| `type`                                                                               | str  | The statement, written for reading                                           |
| `doc`                                                                                | str  | Docstring, if any                                                            |
| `line`, `end_line`                                                                   | u32  | Source lines, if recorded                                                    |
| `universes`                                                                          | u32  | Number of universe parameters                                                |
| `internal`                                                                           | bool | Compiler generated or private detail, by its name                            |
| `reducibility`                                                                       | str  | `reducible`, `irreducible` and so on, if set                                 |
| `simp`, `instance`, `class`, `structure`, `protected`, `noncomputable`, `deprecated` | bool | Attributes                                                                   |

`type` leaves out implicit arguments and universe levels and writes common operators infix, so `Nat.add_comm` reads `∀ (n : Nat) (m : Nat), n + m = m + n`. It is for people and models to read. It is not Lean source and will not parse back. Two options add columns:

- `exact=True` adds `type_exact`, the term as the kernel has it, with nothing left out.
- `values=True` adds `value`, the bodies of definitions and the proofs of theorems. Proof terms get large, and `max_chars=` cuts every printed term off at a length.

```python
import polars as pl

theorems = decls.filter((pl.col("kind") == "theorem") & ~pl.col("internal"))
```

## Dependencies

```python
edges = lib.dependencies().to_polars()
```

One row for each use of one declaration by another. `source` and `target` are row numbers of the declarations table, and `in_type` and `in_value` say whether the use is in the statement or in the body or proof. So the premises of every proof are:

```python
names = pl.lit(decls["name"])
premises = edges.filter(pl.col("in_value")).select(
    theorem=names.gather(pl.col("source")),
    premise=names.gather(pl.col("target")),
)
```

`lib.modules()` and `lib.imports()` give the module table and the import graph the same way.

## Arrow

Every table implements the [Arrow PyCapsule interface](https://arrow.apache.org/docs/format/CDataInterface/PyCapsuleInterface.html), so libraries take it directly and share its memory instead of copying:

```python
table.to_polars()              # polars.DataFrame
table.to_arrow()               # pyarrow.Table
table.to_pandas()              # pandas.DataFrame
table.write_parquet("d.parquet")
pyarrow.record_batch(table)    # or anything else that accepts Arrow data
```

DuckDB queries the Arrow table in place:

```python
t = lib.declarations().to_arrow()
duckdb.sql("select module, count(*) from t where simp group by 1 order by 2 desc")
```

With nothing installed, `table.to_pydict()` and `table.to_pylist()` return plain Python lists.

## One declaration

```python
d = lib["Nat.add_comm"]
d.kind, d.module          # ('theorem', 'Init.Data.Nat.Basic')
print(d)                  # theorem Nat.add_comm : ∀ (n : Nat) (m : Nat), n + m = m + n
print(d.exact())          # ... Eq.{1} Nat (HAdd.hAdd.{0, 0, 0} Nat Nat Nat ...
d.type.constants()        # ['Eq', 'HAdd.hAdd', 'Nat', 'instAddNat', 'instHAdd']
```

`d.type` and `d.value` are terms. A term has a `kind` and the fields that go with it, and its subterms are terms again, read only when touched:

| `kind`       | Fields                           |
| ------------ | -------------------------------- |
| `const`      | `name`, `levels`                 |
| `app`        | `fn`, `arg`                      |
| `lam`, `pi`  | `name`, `binder`, `type`, `body` |
| `let`        | `name`, `type`, `value`, `body`  |
| `proj`       | `struct`, `index`, `expr`        |
| `bvar`       | `index`                          |
| `sort`       | `level`                          |
| `nat`, `str` | `value`                          |

```python
head, args = d.type.body.body.spine()   # an application as head and arguments
head.name                               # 'Eq'
[str(a) for a in args]                  # ['Nat', '#1 + #0', '#0 + #1']
```

Bound variables are de Bruijn indices, printed `#0`, `#1` when a subterm is shown outside its binders. `term.children` lists the subterms, `str(term)` is the readable form and `term.exact()` the full one.

Inductive types also have `constructors`, `params` and `indices`, and constructors have `inductive`, `params` and `fields`.

## Extensions

`lib.extensions("Mathlib.Data.Nat.Basic")` returns everything else one module records, as a dictionary: module docs, docstrings, declaration ranges, simp lemmas with their priorities, instances, classes, structures and their fields, deprecations and more. `olean.extensions(path)` does the same for one olean file.

## Recipes

A premise selection dataset, one row per theorem and each fact its proof uses, with both statements:

```python
decls = lib.declarations().to_polars().with_row_index("row")
public = decls.filter(~pl.col("internal"))
pairs = (
    lib.dependencies().to_polars()
    .filter(pl.col("in_value"))
    .join(
        public.filter(pl.col("kind") == "theorem")
        .select(source="row", theorem="name", statement="type"),
        on="source",
    )
    .join(public.select(target="row", premise="name", premise_statement="type"), on="target")
    .drop("source", "target", "in_type", "in_value")
)
pairs.write_parquet("premises.parquet")
```

Everything a declaration rests on, through a graph library:

```python
import networkx as nx

g = nx.from_edgelist(edges.select("source", "target").iter_rows(), create_using=nx.DiGraph)
cone = nx.descendants(g, lib["Nat.add_comm"].row)
decls["name"][sorted(cone)]
```

The axioms of a library, and how well each module is documented:

```python
decls.filter(pl.col("kind") == "axiom")["name"]
decls.group_by("module").agg(pl.len(), documented=pl.col("doc").is_not_null().mean())
```

A snapshot to share with people who have neither Lean nor this package:

```python
lib.declarations(exact=True).write_parquet("declarations.parquet")
lib.dependencies().write_parquet("dependencies.parquet")
```

## Performance

Measured on a laptop, with the Lean 4.38 compiler library (`Lean`, 232,000 declarations in 2,700 modules) and Mathlib on Lean 4.35 (793,000 declarations in 11,000 modules) as the large cases:

| Step                                                    | `Init`      | `Lean`      | `Mathlib` |
| ------------------------------------------------------- | ----------- | ----------- | --------- |
| `olean.load`                                            | 0.6 s       | 1.6 s       | 9 s       |
| `declarations()`                                        | 0.2 s       |             | 3.2 s     |
| `declarations(exact=True, values=True, max_chars=2000)` |             | 1.5 s       | 8.6 s     |
| `dependencies()`                                        | 0.1 s       | 0.2 s       | 1.8 s     |
| `to_polars()`, `to_arrow()`                             | under 10 ms | under 10 ms | 0.2 s     |

`dependencies()` is 1.3 million rows for `Init`, 4 million for `Lean` and 21 million for Mathlib. Loading and tabulating use every core. A loaded library holds all of its terms in memory, about 1 GB for `Lean` and 3 GB for Mathlib, and is freed when the `Library` object goes away. Mathlib with both tables peaks at 4 GB, and at 5.4 GB with exact statements and values. Tables keep their own memory, so a data frame made from one stays valid after the table and the library are gone. The Mathlib declarations table is 314 MB in Polars and 39 MB as Parquet.

## Threads

A `Library` is read-only and can be used from several threads at once. Calls release the GIL, so looking up and printing declarations from a thread pool runs in parallel.

## Limits

- The readable `type` and `value` are an approximation of Lean's own pretty printer. They know a fixed set of operators and nothing of notation a library declares for itself, which prints as plain application. Use `exact=True` when the text has to mean exactly one term.
- Tactic scripts and source text are not in an olean. A proof is the term the tactics produced.
- Rows are in the order the oleans store declarations, module by module in import order, which within a module is not source order. Sort by `line` for that.
- `simp` marks declarations in the default simp set. It says nothing of other simp sets.
- An olean format is tied to its Lean release, and the supported range moves with the reader.

## API

| Call                                                           | Returns                                       |
| -------------------------------------------------------------- | --------------------------------------------- |
| `olean.load(roots, path=None, project=None)`                   | `Library`                                     |
| `olean.search_path(project=".")`                               | Directories `load` would search for a project |
| `olean.toolchain_path(toolchain)`                              | A toolchain's olean directory under `~/.elan` |
| `olean.extensions(path)`                                       | One olean file's extensions, a dictionary     |
| `olean.allow_unknown_lean(yes=True)`                           | Nothing. Accepts newer Lean releases          |
| `len(lib)`, `name in lib`, `lib.lean_version`                  | Size, membership, the Lean version            |
| `lib[name]`, `lib.get(name)`                                   | `Decl`, or `KeyError`, or the default         |
| `lib.declarations(exact, values, max_chars)`                   | `Table`                                       |
| `lib.dependencies()`, `lib.modules()`, `lib.imports()`         | `Table`                                       |
| `lib.extensions(module)`                                       | A dictionary                                  |
| `table.columns`, `len(table)`                                  | Column names, row count                       |
| `table.to_polars()`, `to_arrow()`, `to_pandas()`               | A data frame sharing the table's memory       |
| `table.to_pydict(limit)`, `to_pylist(limit)`                   | Plain Python values                           |
| `table.write_parquet(path)`                                    | Nothing. Needs pyarrow                        |
| `decl.name`, `kind`, `module`, `row`, `universes`              | Fields of a declaration                       |
| `decl.type`, `decl.value`                                      | `Expr`, and `None` where there is no value    |
| `str(decl)`, `decl.pretty(max_chars)`, `decl.exact(max_chars)` | Text                                          |
| `expr.kind`, `expr.children`, `expr.spine()`                   | Structure of a term                           |
| `expr.constants()`                                             | Sorted names of the constants it mentions     |
| `str(expr)`, `expr.pretty(max_chars)`, `expr.exact(max_chars)` | Text                                          |

Failures raise `olean.OleanError`.

## Development

```sh
just py
```

builds the shared library and runs `python/tests`. The package is `python/olean`: `_native.py` loads the library and declares its functions, `table.py`, `library.py` and `term.py` hold the classes, and `paths.py` finds oleans on disk. The package looks for the library in `OLEAN_LIB`, then next to itself, then in `target/release`. The C API underneath is declared in [`include/olean.h`](https://github.com/sdiehl/olean-export/blob/main/include/olean.h).
