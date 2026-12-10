#!/bin/sh
# Run every test program on the VM, and built ahead of time (`--bundle`),
# and say which differ. (Native code is checked by `check-native.sh`; the
# machines against each other and Core by `glorious selftest`.) Run from the
# repository's root after `lake build glorious` and `cargo build --release`
# in `vm`. `CASES=DIR`: the test programs a `glorious cases DIR` wrote
# before, not written again.
set -eu
root=$(pwd)
glorious=${GLORIOUS:-}
if [ -z "$glorious" ]; then
    if [ -x "$root/build/bootstrap/glorious2" ]; then glorious="$root/build/bootstrap/glorious2"
    elif command -v glorious2-base >/dev/null 2>&1; then glorious=$(command -v glorious2-base)
    elif command -v glorious2 >/dev/null 2>&1; then glorious=$(command -v glorious2)
    else glorious="$root/build/bootstrap/glorious2"; fi
fi
vm="${GLORIOUS_VM:-$root/compiler/vm/target/release/glorious-vm}"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
if [ -n "${CASES:-}" ]; then
    for f in "$(cd "$CASES" && pwd)"/*; do ln -s "$f" "$dir/"; done
else
    "$glorious" cases "$dir" > /dev/null
fi
# A program that agreed on every engine is not run again while its bytecode,
# its input, the VM and the compiler are what they were: each is remembered
# by a hash of all of them. `GLORIOUS_BACKENDS_CACHE=` (empty) runs everything.
cache=${GLORIOUS_BACKENDS_CACHE-${XDG_CACHE_HOME:-$HOME/.cache}/glorious-backends}
[ -z "$cache" ] || mkdir -p "$cache"
engines=$( (sha256sum "$vm"; echo ahead) | sha256sum | cut -d' ' -f1)

one() {
    gbc=$1
    stem=${gbc%.gbc}
    input=$(cat "$stem.in")
    seen=
    if [ -n "$cache" ]; then
        seen=$cache/$( (echo "$engines"; sha256sum < "$gbc"; sha256sum < "$stem.in") | sha256sum | cut -d' ' -f1)
        [ -e "$seen" ] && return 0
    fi
    differs=$(one_run "$gbc" "$stem" "$input")
    if [ -n "$differs" ]; then echo "$differs"; elif [ -n "$seen" ]; then : > "$seen"; fi
}

one_run() {
    gbc=$1
    stem=$2
    input=$3
    # shellcheck disable=SC2086
    want=$("$vm" "$gbc" $input 2>&1; echo "exit $?")
    # Built ahead of time: loaded once, into an executable.
    if "$vm" --bundle "$gbc" "$stem.aot" 2> "$stem.err"; then
        # shellcheck disable=SC2086
        got=$("$stem.aot" $input 2>&1; echo "exit $?")
        [ "$got" = "$want" ] || echo "$gbc: built ahead of time, differs"
        rm -f "$stem.aot"
    else
        echo "$gbc: building ahead of time failed"
    fi
}

export vm cache engines
count=0
for gbc in "$dir"/*.gbc; do
    one "$gbc" &
    count=$((count + 1))
    [ $((count % 16)) -eq 0 ] && wait
done
wait
echo "$count programs on the interpreter and built ahead of time"
