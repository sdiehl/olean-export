# olean-core

Read Lean 4 `.olean` files without starting Lean. The reader behind [olean-export](https://github.com/sdiehl/olean-export), with no command line and few dependencies.

```rust
use olean_core::Module;

let m = Module::open("Hello.olean".as_ref())?;
for (name, doc) in m.docstrings()? {
    println!("{name}: {doc}");
}
```

- `Env` loads modules with their imports and decodes declarations on demand
- `Module` opens one olean: docstrings, source ranges, attributes, structures
- `Obj` is bounds-checked access to every other object in the file
- No unsafe code without the default `mmap` feature

MIT licensed.
