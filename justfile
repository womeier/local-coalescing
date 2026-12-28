default: build

build:
    dune build

foo: build
    dune exec ./src/main.exe -- examples/foo.wasm examples/foo_opt.wasm
    (cd examples && node foo.js)

sha: build
    @echo
    @echo "The wasmcert parser is quite slow (sha.wasm ~ 175KB), this may take ~20s..."
    dune exec ./src/main.exe -- examples/sha.wasm examples/sha_opt.wasm
    (cd examples && node sha.js)

sha_check: build
    @echo
    @echo "The wasmcert parser is quite slow (sha.wasm ~ 175KB), this may take ~20s..."
    dune exec ./src/main.exe -- examples/sha.wasm examples/sha_opt.wasm
    (cd examples && python3 compare_output.py sha.js sha_output.txt)

# Same example, but for CI: skips the `build` prerequisite on the
# assumption that `nix build` already produced the extraction at result/.
sha_ci:
    @echo
    @echo "The wasmcert parser is quite slow (sha.wasm ~ 175KB), this may take ~20s..."
    result/bin/wasm-opt-cert examples/sha.wasm examples/sha_opt.wasm
    (cd examples && node sha.js)

# Same, for CI, on the same `nix build` assumption as sha_ci.
sha_wat_diff_ci:
    result/bin/wasm-opt-cert examples/sha.wasm examples/sha_opt.wasm
    python3 examples/wat_diff.py examples/sha.wasm examples/sha_opt.wasm

certirocq_ci binaries:
    #!/usr/bin/env bash
    set -euo pipefail
    shopt -s failglob
    inputs="{{binaries}}"
    out=$(mktemp -d)
    trap 'rm -rf "$out"' EXIT

    # color needs a larger parser stack and sm_gauss_nat needs a larger V8 stack.
    ulimit -s unlimited
    run() {
        if ! node --stack-size=262144 "$inputs/../../run-node.js" "$1" "$2" > "$out/log"; then
            cat "$out/log" >&2
            exit 1
        fi
        # Ignore the runner's timing summary.
        sed '/^Benchmark /d' "$out/log"
    }

    echo '| Input | Parsing | Coalescing | Total wall time |'
    echo '|---|---:|---:|---:|'
    for input in "$inputs"/*.wasm; do
        file=${input##*/}
        program=${file#CertiRocq.Tests.wasm.tests.}
        program=${program%.wasm}
        start=$EPOCHREALTIME
        result/bin/wasm-opt-cert-timed "$input" "$out/$file" > "$out/timings"
        end=$EPOCHREALTIME
        wasm-tools validate "$out/$file"
        run "$inputs" "$program" > "$out/before"
        run "$out" "$program" > "$out/after"
        grep -q '^====> .' "$out/before"
        cmp "$out/before" "$out/after"
        awk -v name="$program" -v start="$start" -v end="$end" '
            function seconds(t) { return t < 0.1 ? "<0.1" : sprintf("%.1f", t) }
            $1 == "parse"    { parsing = $2 + 0 }
            $1 == "coalesce" { coalescing = $2 + 0 }
            END {
                printf "| %s | %s | %s | %s |\n", name, seconds(parsing), seconds(coalescing), seconds(end - start)
            }
        ' "$out/timings"
    done

clean:
    dune clean

opencode:
    nix develop -c opencode

claude:
    nix develop -c claude-sandbox

# Guard regression cases: every optimized output must validate, and the
# behaviour of the two runnable cases must be unchanged.
regress: build
    #!/usr/bin/env bash
    set -euo pipefail
    cd examples/regression
    for f in ssa nonssa loop branch types arms shadow loopdef; do
      dune exec ../../src/main.exe -- $f.wasm $f.opt.wasm > /dev/null
      wasm-tools validate $f.opt.wasm || { echo "  $f: OUTPUT INVALID"; exit 1; }
      echo "  $f: output validates"
    done
    for f in ssa branch arms shadow loopdef; do node equiv.js $f.wasm $f.opt.wasm; done
    echo "regression cases OK"

# What the top-level theorem actually rests on.
#
# Expect WasmCert's own and nothing else -- classical logic and the
# classical reals (via Flocq, for the float operations), functional
# extensionality, and the five SIMD op-string axioms.  Anything named
# Wasmopt.* is a regression.
print_assumptions: build
    #!/usr/bin/env bash
    set -euo pipefail
    printf 'From Wasmopt Require Import toplevel_correct.\nPrint Assumptions coalesce_module_correct.\n' \
      | dune rocq top theories/pipeline.v 2>&1 \
      | grep -vE '^(Fetching opaque|\[Loading ML|Welcome to Rocq|Rocq <|$)'

# Lemmas nothing in the development depends on -- see prune_unused.py, which
# explains what it counts as unused and why the answer comes in two halves.
# Needs the dpdgraph the nix shell provides.
unused: build
    python3 prune_unused.py

# Delete the ones it found nothing referring to, and repeat: deleting cascades,
# since a lemma whose only users were themselves dead becomes visible only once
# they are gone.  Rebuilds between rounds; `git checkout theories/` undoes it.
prune: build
    python3 prune_unused.py --prune
