#!/bin/sh
# Build every test program natively (`glorious native`: LLVM IR from its
# lowered Core, docs/abi-3.md) and run it; say which give other than the
# interpreter running the bytecode as it was written, and why the rest are
# not built. Run from the repository's root after `lake build glorious` and
# `cargo build --release` in `vm`. Needs clang. `JOBS` programs at a time
# (default: as many as there are cores); `KEEP=DIR` keeps the programs, and
# what each gave, in DIR.
set -eu
root=$(pwd)
glorious="$root/.lake/build/bin/glorious"
vm="$root/vm/target/release/glorious-vm"

# One program: `--one STEM.gbc`.
if [ "${1:-}" = "--one" ]; then
    gbc=$2
    stem=${gbc%.gbc}
    input=$(cat "$stem.in")
    if "$glorious" native "$stem.glorious" "$stem.nat" > /dev/null 2> "$stem.nerr"; then
        # shellcheck disable=SC2086
        want=$(set +e; "$vm" --no-opt --backend=interp "$gbc" $input 2>&1; echo "exit $?")
        # shellcheck disable=SC2086
        got=$(set +e; timeout 60 "$stem.nat" $input 2>&1; echo "exit $?")
        if [ "$got" = "$want" ]; then
            echo "same"
            rm -f "$stem.nat.ll"
        else
            echo "$want" > "$stem.want"
            echo "$got" > "$stem.got"
            echo "differs: $stem"
        fi
        rm -f "$stem.nat"
    else
        # (Why, without the path: what is not built yet, by kind.)
        echo "not built: $(sed -e "s|^$stem.glorious: ||" "$stem.nerr" | head -1 | cut -c1-120)"
    fi
    exit 0
fi

if [ -n "${KEEP:-}" ]; then dir=$KEEP; mkdir -p "$dir"; else
    dir=$(mktemp -d)
    trap 'rm -rf "$dir"' EXIT
fi
"$glorious" cases "$dir" > /dev/null
ls "$dir"/*.gbc | xargs -P "${JOBS:-$(nproc)}" -n 1 "$0" --one > "$dir/results" 2>&1 || true
total=$(wc -l < "$dir/results")
same=$(grep -c '^same$' "$dir/results" || true)
echo "$total programs: $same native as interpreted"
grep '^differs' "$dir/results" | sort | head -50 || true
grep '^not built' "$dir/results" | sort | uniq -c | sort -rn | head -30 || true
