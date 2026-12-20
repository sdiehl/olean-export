# Regenerate crates/olean-export/tests/cases/lean4export from the committed fixture oleans. lean4export must be
# built for the same Lean release as the fixtures.
lean4export bin="lean4export" toolchain="leanprover/lean4:v4.35.0-rc3":
    #!/usr/bin/env bash
    set -euo pipefail
    export LEAN_PATH=crates/olean-export/tests/cases/build:$(lean +{{toolchain}} --print-libdir)
    out=crates/olean-export/tests/cases/lean4export
    for m in Base Extra Top; do {{bin}} $m > $out/$m.ndjson; done
    {{bin}} Top -- Even.below.casesOn letty > $out/Top-cone.ndjson

# Rebuild the fixture oleans in crates/olean-export/tests/cases/build. Edited modules build from inside edit/, so
# that their private names match the originals.
fixtures toolchain="leanprover/lean4:v4.35.0-rc3":
    #!/usr/bin/env bash
    set -euo pipefail
    cd crates/olean-export/tests/cases
    lean() { command lean +{{toolchain}} "$@"; }
    mkdir -p build/edit
    for m in Base $(ls *.lean | sed 's/\.lean$//' | grep -vx Base); do
        LEAN_PATH=build lean -o build/$m.olean $m.lean
    done
    for f in modules/*.lean; do
        LEAN_PATH=build lean -o build/$(basename $f .lean).olean $f
    done
    for f in edit/*.lean; do
        m=$(basename $f .lean)
        (cd edit && LEAN_PATH=../build lean -o ../build/edit/$m.olean $m.lean)
    done
    rm -f build/*.ir build/*.ir.sig build/edit/*.ir build/edit/*.ir.sig

# Rebuild crates/olean-export/tests/cases/eras, one olean and its official export per olean layout. `exporter` is
# lean4export built for `toolchain`, or core's leanexport from Lean 4.38 on.
era toolchain exporter:
    #!/usr/bin/env bash
    set -euo pipefail
    v={{toolchain}}
    out=crates/olean-export/tests/cases/eras/${v##*:v}
    mkdir -p $out
    (cd crates/olean-export/tests/cases/eras && lean +$v -o ${out#crates/olean-export/tests/cases/eras/}/Era.olean Era.lean)
    LEAN_PATH=$out {{exporter}} Era > $out/Era.ndjson

# Export `modules` of a toolchain's own library and diff them against the official exporter.
conform toolchain exporter +modules="Init":
    #!/usr/bin/env bash
    set -euo pipefail
    cargo build -q --release
    lib=$(lean +{{toolchain}} --print-libdir)
    tmp=$(mktemp -d)
    for m in {{modules}}; do
        ELAN_TOOLCHAIN={{toolchain}} LEAN_PATH=$lib {{exporter}} $m > $tmp/$m.ref.ndjson
        ./target/release/olean-export $m -L $lib -q -o $tmp/$m.ndjson
        ./target/release/olean-export compare $tmp/$m.ndjson $tmp/$m.ref.ndjson
    done
    rm -r $tmp

# Check the statement cone of each fixture theorem with a kernel, theorems taken as axioms.
kernel checker="nl-fast":
    #!/usr/bin/env bash
    set -euo pipefail
    cargo build -q --release
    for c in Top:N.add_zero Top:letty Top:Even Pinned:pinned Pinned:shadow 'Pinned:«fun»'; do
        ./target/release/olean-export statement -L crates/olean-export/tests/cases/build -f ndjson \
            -c "${c#*:}" "${c%%:*}" | {{checker}} -
    done

# Rebuild crates/olean-export/tests/cases/ext, the olean the extension readers are tested on, for one toolchain.
ext toolchain:
    #!/usr/bin/env bash
    set -euo pipefail
    v={{toolchain}}
    mkdir -p crates/olean-export/tests/cases/ext/${v##*:v}
    cd crates/olean-export/tests/cases/ext && lean +$v -o ${v##*:v}/Attrs.olean Attrs.lean

# Decode the extensions of every olean a toolchain ships.
sweep toolchain:
    #!/usr/bin/env bash
    set -euo pipefail
    cargo build -q --release
    find "$(lean +{{toolchain}} --print-libdir)" -name '*.olean' -print0 |
        xargs -0 -n 1 -P 8 ./target/release/olean-export extensions > /dev/null

# Compile examples/Hello.lean and export one theorem from it.
hello:
    #!/usr/bin/env bash
    set -euo pipefail
    cd crates/olean-export/examples && mkdir -p build
    lean -o build/Hello.olean Hello.lean
    LEAN_PATH=build:$(lean --print-libdir) cargo run -q --release -- Hello -c double_two -o build/hello.ndjson
    head -3 build/hello.ndjson

# Build the shared library and run the Python tests against it, with the Arrow consumers installed.
py:
    cargo build -q --release -p olean-ffi
    PYTHONPATH=python uv run -q --no-project --with pyarrow --with polars --with pandas \
        python -m unittest discover -s python/tests
