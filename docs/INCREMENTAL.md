# Incremental checking

Three pieces let external checkers skip work they have already done, and share that work across checkers:

1. A **key** per declaration that covers its whole dependency closure.
2. **Per-module exports** that are written once per module and joined on demand.
3. An **accepted store** that records, per checker, which keys it has accepted.

`olean-export keys FILE` prints every declaration's key, `--per-module DIR` writes one file per module, `join` puts them back together, and `accepted FILE` lists a store's sections. The reference code is [`src/key.rs`](../src/key.rs), [`src/join.rs`](../src/join.rs) and [`src/accepted.rs`](../src/accepted.rs).

## Keys

A unit is one declaration, or one whole inductive block (types, constructors and recursors). A unit's key is the blake3 hash of the byte encoding below. Each constant it mentions from an earlier unit is written as that unit's key, so the key changes exactly when the unit or anything it depends on changes, and does not depend on ids, record order or which file the unit came from.

A unit has no key, and neither does anything that mentions it, if any member is unsafe or partial, or if it mentions a constant that is not declared earlier in the export.

### Encoding

Integers are unsigned LEB128 unless noted. A record is a one-byte tag followed by its integer arguments. Names, levels and expressions are written once per unit, children first, and later records refer to them by index. Names, levels and expressions count their indices separately, from 0, in the order they were first written.

| Tag | Record | Arguments, then trailing bytes                                      |
| --- | ------ | ------------------------------------------------------------------- |
| 0   | anon   | (none)                                                              |
| 1   | str    | prefix; LEB length and UTF-8 bytes                                  |
| 2   | num    | prefix; the number as 8 bytes little-endian                         |
| 3   | zero   | (none)                                                              |
| 4   | succ   | level                                                               |
| 5   | max    | level, level                                                        |
| 6   | imax   | level, level                                                        |
| 7   | param  | name                                                                |
| 8   | var    | de Bruijn index                                                     |
| 9   | sort   | level                                                               |
| 10  | const  | level count, levels; constant ref                                   |
| 11  | app    | fn, arg                                                             |
| 12  | lam    | binder type, body                                                   |
| 13  | pi     | binder type, body                                                   |
| 14  | let    | type, value, body, nondep (0 or 1)                                  |
| 15  | proj   | field index, struct; constant ref of the structure                  |
| 16  | nat    | LEB length and the value's minimal little-endian bytes (0 is empty) |
| 17  | strlit | LEB length and UTF-8 bytes                                          |
| 18  | own    | position of the constant in this unit                               |
| 19  | dep    | 32-byte key of its unit, then LEB position in that unit             |
| 20  | axiom  | name, type, level param count, level params                         |
| 21  | quot   | as axiom                                                            |
| 22  | thm    | as axiom; value                                                     |
| 23  | def    | as axiom; value, then the hint as 8 bytes little-endian             |
| 24  | opaque | as axiom; value                                                     |
| 25  | ind    | as axiom, then a second 25 record, see below                        |
| 26  | ctor   | as axiom, then a second 26 record, see below                        |
| 27  | rec    | as axiom, then a second 27 record, see below                        |
| 28  | flags  | the format 3.2.0 flags of an inductive as one bit set               |
| 29  | bytes  | LEB length and the bytes of a byte array literal                    |

A constant ref is an `own` or `dep` record. Binder names, binder info and `mdata` are not part of a key: `mdata` is resolved to the expression it wraps.

Expressions are memoized by their export id, so a subterm shared in the export is written once. `var` records are never memoized and take a fresh index each time they appear. Level params are written as `param` levels, in declaration order.

For declarations with a value, the value is written before the header record, so `thm` is: value expression, name, level params, type, the `thm` record, then the value's index. The hint is 0 for opaque, 1 for abbrev and `h + 2` for regular height `h`.

An inductive block writes, for each type: the `ind` header, then `25` with is_rec, num_nested, is_reflexive, num_params, num_indices, then the `all` list and the constructor list as a LEB count of constant refs. An export in format 3.2.0 (Lean 4.38 on) follows with `28` and the bits is_impredicative (1), is_k (2), has_projections (4), has_eta (8), has_large_elim (16), so a key from 3.2.0 differs from the key of the same type in 3.1.0. For each constructor: the `ctor` header, then `26` with cidx, num_params, num_fields, then the inductive's constant ref. For each recursor: the `rec` header, then `27` with num_params, num_indices, num_motives, num_minors, k, rule count, then the `all` list, then per rule the rhs expression, `27` with nfields and the rhs index, and the constructor's constant ref.

A unit's members are numbered types, then constructors, then recursors, and `own` and `dep` positions use that numbering. Types and constructors keep their export order. Recursors are sorted by `Lean.Name.hash`, as `lean4export` writes them, whatever order the export has them in.

## Per-module exports

`--per-module DIR` writes `DIR/<Module>.ndjson` (or `.blean`) for every module in the closure, with `.zst` appended under `--zstd`. Import hashes are of the uncompressed bytes, so they do not depend on compression. Each file is a full export on its own numbering, whose `meta` has a `module` object:

```json
{
  "module": {
    "name": "Init.Core",
    "imports": [
      {
        "name": "Init.Prelude",
        "blake3": "…",
        "all": false,
        "public": true,
        "meta": false
      }
    ]
  }
}
```

Each import's `blake3` is the hex hash of that import's exported file, so a file pins the exact bytes it was written against. `all`, `public` and `meta` are the import's modifiers, and `public` is true for every import of a module outside the module system.

A file writes every constant its module declares, internal ones included, and any constant it needs that no module in its import closure declares. Other constants are referred to by name only. Lean can realize the same constant, such as an equation lemma, in several modules, so the same declaration can appear in more than one file.

`join` orders the files imports first, refuses missing imports, hash mismatches and cycles, shifts each file's ids past the files before it, and keeps the first copy of a declaration made in several files, matching declarations by name. Joining all of a closure's files gives the same declarations as a whole export, plus internal constants nothing reaches, with the same keys.

### Interfaces

With `--interfaces` the files follow the module system. A module that begins with `module` also gets `DIR/public/<Module>.ndjson`, its interface, which holds what its public olean exports:

- an inductive type, or a definition whose body is exposed, as it is,
- any other definition or opaque constant, and every theorem, as an axiom over its type,
- no private constants, unless Lean exported them.

An exported statement can mention a constant that no public olean shows, such as a private matcher in the statement of an equation lemma. Lean leaves the reference dangling. The interface states such a constant as an axiom too, so that the file is closed.

An interface's `meta` has `"public": true`, lists only the module's public imports, and names in `inside` the modules it saw the internals of. The module's own file records the interface's hash:

```json
{
  "module": {
    "name": "Init.Core",
    "interface": "…",
    "imports": [
      {
        "name": "Init.Prelude",
        "blake3": "…",
        "all": false,
        "public": true,
        "meta": false
      }
    ]
  }
}
```

An import's `blake3` is then the hash of the import's interface, so a module's file changes only when the statements it can see change, not when a proof or a hidden body does. Three kinds of import are still pinned to the whole file: an `import all`, any import of a module outside the module system, and an import that is itself outside the module system.

A module's own file is written against what Lean showed it. It refers by name to a constant when an import under `import all` declares it or another import exports it, following Lean's rule that `import all` reaches through an `import all` and a plain import reaches through public imports only.

`join` accepts a pin that names either a module's file or its interface, so joining the modules' own files still gives the whole export. `join -m MODULE` gives the module's view instead: it starts at the module's file, follows the pins, and joins only the files it reaches. A module reached both as a whole and through its interface is joined whole, ahead of any interface that states its internals. The view is a closed export in which the module's declarations carry their proofs and everything hidden from the module is an axiom, so checking the view of every module checks the library one module at a time. A module outside the module system sees all of every module under it.

A view's meta carries `"view": {"module": NAME, "imported": N}`: the first `N` declarations come from imports and the rest are the module's own. A checker should take the imported ones as given and check only the module's own. Lean checks a declaration where the bodies its module can see unfold, and never again where they are hidden, so a few exported declarations are well typed only by unfolding a hidden body. That is sound, since each is checked in its own module's view and unfolding more only adds equalities. A checker that rechecks imports rejects them: in Std for Lean 4.35.0 that is eight declarations, seven statements such as `Std.DHashMap.Internal.Raw₀.get_eq_getₘ` and the exposed body of `Std.CloseableChannel.Flavors.ctorElim`, which reach 177 of the 1,012 views.

Checking one view trusts the axioms in it. Each is discharged by the view of the module that declares it, where it appears with its body, as long as the pins between the files match.

## Accepted store

Little-endian throughout:

| Field         | Size           |
| ------------- | -------------- |
| magic         | `ACCEPT\0\x01` |
| section count | u32            |

Then per section:

| Field        | Size                  |
| ------------ | --------------------- |
| name length  | u32                   |
| checker name | UTF-8                 |
| tag          | 32 bytes              |
| key count    | u64                   |
| keys         | 32 bytes each, sorted |

A checker owns the section with its name and only trusts its keys while the tag equals its own, which it derives from whatever would invalidate past results (its build, its configuration, its trusted environment). A checker rewrites its own section and copies every other section through unchanged. Writers replace the file atomically (`accepted::save`), so a reader holding a map of the old file still sees it whole.
