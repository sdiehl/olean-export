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

# Export `modules` of a toolchain's own library and diff them, and their keys, against the official
# exporter.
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
        diff <(./target/release/olean-export keys $tmp/$m.ndjson | sort) \
            <(./target/release/olean-export keys $tmp/$m.ref.ndjson | sort) > /dev/null || { echo "$m: keys differ"; exit 1; }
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

# Time and peak memory of each tool on synthetic exports of SIZES million expressions
stress sizes="20 50 100" dir="target/stress":
    #!/usr/bin/env bash
    set -euo pipefail
    cargo build --release -q -p olean-export --bin olean-export --example stress
    bin=target/release/olean-export gen=target/release/examples/stress
    mkdir -p {{dir}}
    measure() {
        local label=$1 log
        shift
        log=$(mktemp)
        if [[ $(uname) == Darwin ]]; then
            /usr/bin/time -l "$@" >/dev/null 2>"$log" || { cat "$log"; exit 1; }
            awk -v l="$label" '/ real /{t=$1} /peak memory footprint/{m=$1/1e9}
                END{printf "%-26s %7.1f s %6.2f GB\n", l, t, m}' "$log"
        else
            /usr/bin/time -v "$@" >/dev/null 2>"$log" || { cat "$log"; exit 1; }
            awk -v l="$label" '/Elapsed/{t=$NF} /Maximum resident/{m=$NF/1e6}
                END{printf "%-26s %9s %6.2f GB\n", l, t, m}' "$log"
        fi
        rm -f "$log"
    }
    for m in {{sizes}}; do
        n=$((m * 1000000)) f={{dir}}/w$m
        echo "== ${m}M expressions"
        measure "generate" "$gen" $n 1000 50 $f.ndjson.zst
        measure "convert to blean" "$bin" convert $f.ndjson.zst -o $f.blean
        measure "convert to blean.zst" "$bin" convert $f.ndjson.zst -o $f.blean.zst
        measure "keys" "$bin" keys $f.ndjson.zst
        measure "compare ndjson.zst blean" "$bin" compare $f.ndjson.zst $f.blean
        measure "compare blean blean.zst" "$bin" compare $f.blean $f.blean.zst
        measure "generate 64 modules" "$gen" $n 1000 50 $f.d 64
        measure "join" "$bin" join $f.d -o $f.joined.blean
        measure "compare whole joined" "$bin" compare $f.ndjson.zst $f.joined.blean
        rm -rf $f.ndjson.zst $f.blean $f.blean.zst $f.d $f.joined.blean
    done
    echo "== one term 50M deep"
    f={{dir}}/deep
    measure "generate" "$gen" 50000000 50000000 100 $f.ndjson.zst
    measure "convert to blean" "$bin" convert $f.ndjson.zst -o $f.blean
    measure "keys" "$bin" keys $f.ndjson.zst
    measure "compare ndjson.zst blean" "$bin" compare $f.ndjson.zst $f.blean
    rm -f $f.ndjson.zst $f.blean
