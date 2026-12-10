#!/bin/sh
# Build every test program natively with clang's AddressSanitizer
# (`GLORIOUS_SANITIZE=address`) and run it: say which read or write memory
# they should not (out of a block, after it is freed, a block freed twice),
# and how much each leaves allocated at its end that nothing reaches. Run
# from the repository's root after `lake build glorious` and `cargo build
# --release` in `vm`. Needs clang. `JOBS` programs at a time; `KEEP=DIR`
# keeps the programs and the sanitizer's reports in DIR (`N.asan`). A
# program that reads after a free under `unsafe` on purpose is reported too.
set -eu
root=$(pwd)
glorious=${GLORIOUS:-}
if [ -z "$glorious" ]; then
    if [ -x "$root/build/bootstrap/glorious2" ]; then glorious="$root/build/bootstrap/glorious2"
    elif command -v glorious2-base >/dev/null 2>&1; then glorious=$(command -v glorious2-base)
    elif command -v glorious2 >/dev/null 2>&1; then glorious=$(command -v glorious2)
    else glorious="$root/build/bootstrap/glorious2"; fi
fi

if [ "${1:-}" = "--one" ]; then
    stem=${2%.gbc}
    input=$(cat "$stem.in")
    # (From the IR `glorious natives` wrote for it, where it did.)
    from=$stem.glorious
    [ -e "$stem.ll" ] && from=$stem.ll
    if GLORIOUS_SANITIZE=address "$glorious" native "$from" "$stem.asan.nat" > /dev/null 2>&1; then
        rm -f "$stem.ll"
        # shellcheck disable=SC2086
        (set +e; ASAN_OPTIONS=detect_leaks=1:detect_stack_use_after_return=1:fast_unwind_on_malloc=0:malloc_context_size=6 \
            timeout 300 "$stem.asan.nat" $input > /dev/null 2> "$stem.asan"; true)
        if grep -q "ERROR: AddressSanitizer" "$stem.asan"; then
            echo "errors: $stem $(grep -o 'ERROR: AddressSanitizer: [a-z-]*' "$stem.asan" | head -1 | cut -d' ' -f3)"
        fi
        lost=$(grep -o 'SUMMARY: AddressSanitizer: [0-9]* byte(s) leaked' "$stem.asan" | head -1 | sed 's/[^0-9]//g')
        if [ -n "$lost" ]; then echo "leaks $lost bytes: $stem"; fi
        rm -f "$stem.asan.nat" "$stem.asan.nat.ll"
    fi
    exit 0
fi

if [ -n "${KEEP:-}" ]; then dir=$KEEP; mkdir -p "$dir"; else
    dir=$(mktemp -d)
    trap 'rm -rf "$dir"' EXIT
fi
"$glorious" cases "$dir" > /dev/null
# (The programs compiled in one process, `glorious natives`, each built and
# run as its IR is written.)
ls "$dir"/*.gbc | GLORIOUS_JOBS=${GLORIOUS_JOBS:-${JOBS:-}} "$glorious" natives |
    xargs -P "${JOBS:-$(nproc)}" -n 1 "$0" --one > "$dir/memory" 2>&1 || true
total=$(ls "$dir"/*.gbc | wc -l)
errors=$(grep -c '^errors' "$dir/memory" || true)
leaks=$(grep -c '^leaks' "$dir/memory" || true)
echo "$total programs: $errors with memory errors, $leaks leaving memory nothing reaches"
grep '^errors' "$dir/memory" | sort | head -50 || true
grep '^leaks' "$dir/memory" | sort -t' ' -k2 -rn | head -30 || true
