#!/usr/bin/env bash
# End-to-end CI verification suite for True Per-Package & Per-Shard Incremental Compilation:
#   1. Pre-SSA Core-IR shard caching (`objs/core-v1-*.o`) skips SSA lowering/opt/bitcode/clang
#      for unchanged shards while remaining 100% sound on:
#        - root function body edits
#        - dependency helper edits (normal AND `#[inline(always)]`)
#        - dependency struct layout & enum variant edits
#   2. Front-end incremental caching (`vtype-v1-*.ok`, `vuses-v1-*.ok`) accelerates both
#      `glorious2 check` and `glorious2 native` while NEVER returning false cache passes on:
#        - borrow / use-after-move errors in root or dependency packages
#        - type errors in root or dependency packages
#   3. `glorious-build` multi-package incremental pipeline (`app -> depA -> depB`):
#        - preserves mtimes of unchanged staged files under `target/src/...`
#        - shares persistent `target/.glorious-cache` across `build` and `check`
#        - achieves high pre-SSA shard skip rate and measurable speedup on 1-line edits
#        - matches `--no-cache` execution output identically
set -euo pipefail

ulimit -c 0 2>/dev/null || true
export SKIP_GPU=1
unset GLORIOUS_CACHE_DIR GLORIOUS_NO_CACHE || true

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"

if [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
    g2="$GLORIOUS"
elif [ -n "${GLORIOUS2:-}" ] && [ -x "$GLORIOUS2" ]; then
    g2="$GLORIOUS2"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
elif command -v glorious2-base >/dev/null 2>&1; then
    g2=$(command -v glorious2-base)
else
    echo "FAIL: glorious2 compiler not found" >&2
    exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-inc-cache.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export GLORIOUS="$g2"
export GLORIOUS2="$g2"
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    rt="$GLORIOUS_RT"
elif [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    rt="$root/compiler/runtime/libglorious_rt.a"
else
    rt="$tmp/libglorious_rt.a"
    nice -n 19 ionice -c 3 sh "$root/compiler/runtime/build.sh" "$rt" > "$tmp/rt.log" 2>&1 || {
        echo "FAIL: could not build runtime archive:" >&2
        cat "$tmp/rt.log" >&2
        exit 1
    }
fi
export GLORIOUS_RT="$rt"

if [ -n "${GLORIOUS_BUILD:-}" ] && [ -x "$GLORIOUS_BUILD" ]; then
    gb="$GLORIOUS_BUILD"
else
    gb="$tmp/glorious-build"
    nice -n 19 ionice -c 3 "$g2" native "$root/packages/tools/build/build.glorious" -o "$gb" --library "$GLORIOUS_LIBRARY" --cache-dir "$tmp/gb-cache" > "$tmp/gb.log" 2>&1 || {
        echo "FAIL: could not build glorious-build:" >&2
        cat "$tmp/gb.log" >&2
        exit 1
    }
fi

pass=0
fail=0
ok() { pass=$((pass + 1)); printf '  PASS  %s\n' "$1"; }
bad() { fail=$((fail + 1)); printf '  FAIL  %s\n' "$1" >&2; }

now_ms() {
    python3 -c 'import time; print(int(time.monotonic() * 1000))'
}

parse_core_skip() {
    sed -n 's/.* \([0-9][0-9]*\)\/\([0-9][0-9]*\) shards skipped via core cache.*/\1 \2/p' "$1" | tail -n 1
}

parse_check_cache() {
    sed -n 's/.*; \([0-9][0-9]*\)\/\([0-9][0-9]*\) type-cached, \([0-9][0-9]*\)\/\([0-9][0-9]*\) uses-cached.*/\1 \2 \3 \4/p' "$1" | tail -n 1
}

echo "=== test-incremental-cache ($g2) ==="

# -----------------------------------------------------------------------------
# Build a multi-package project: app -> depa -> depb
# -----------------------------------------------------------------------------
ws="$tmp/ws"
mkdir -p "$ws/depb/src" "$ws/depa/src" "$ws/app/src"

cat > "$ws/depb/Glorious.toml" << 'EOF'
[package]
name = "depb"
version = "0.1.0"
entry = "src/lib.glorious"
EOF

cat > "$ws/depa/Glorious.toml" << 'EOF'
[package]
name = "depa"
version = "0.1.0"
entry = "src/lib.glorious"

[dependencies]
depb = { path = "../depb" }
EOF

cat > "$ws/app/Glorious.toml" << 'EOF'
[package]
name = "app"
version = "0.1.0"
entry = "src/main.glorious"

[dependencies]
depa = { path = "../depa" }
depb = { path = "../depb" }
EOF

python3 - "$ws" << 'PY'
import os, sys

ws = sys.argv[1]

# depb: 6 non-trivial computation modules + types/helpers module
for m in range(6):
    lines = [f"// depb module b{m}"]
    for k in range(12):
        c1 = 3 + ((m + k) % 7)
        c2 = 7 + ((m * 5 + k) % 13)
        lines.append(f"pub fn compute_b{m}_{k}(mut x: i64, y: i64) -> i64 {{")
        lines.append(f"    let mut acc = i64::wrapping_add(x, i64::wrapping_mul(y, {c1}));")
        lines.append(f"    let mut i: i64 = 0;")
        lines.append(f"    while({{ i < 5 }}) {{")
        lines.append(f"        let t = i64::wrapping_add(i64::wrapping_mul(acc, {c2}), int_xor(i, {k}));")
        lines.append(f"        acc = if(int_and(t, 1) == 0) {{ i64::wrapping_add(t, x) }} else {{ i64::wrapping_sub(t, y) }};")
        lines.append(f"        x = i64::wrapping_add(x, 1);")
        lines.append(f"        i = i + 1")
        lines.append(f"    }};")
        lines.append(f"    acc")
        lines.append(f"}}")
    with open(os.path.join(ws, f"depb/src/b{m}.glorious"), "w") as f:
        f.write("\n".join(lines) + "\n")

with open(os.path.join(ws, "depb/src/lib.glorious"), "w") as f:
    f.write("""pub mod b0;
pub mod b1;
pub mod b2;
pub mod b3;
pub mod b4;
pub mod b5;

pub struct Pair {
    pub a: i64,
    pub b: i64
}

pub enum Choice {
    One(i64),
    Two(i64, i64)
}

pub fn helper_b(x: i64) -> i64 {
    x + 10i64
}

#[inline(always)]
pub fn fast_inline(x: i64) -> i64 {
    x * 2i64 + 1i64
}

pub fn score_pair(p: Pair) -> i64 {
    p.a * 100i64 + p.b
}

pub fn score_choice(c: Choice) -> i64 {
    match(c) {
        Choice::One(v) => v,
        Choice::Two(x, y) => x + y * 10i64
    }
}

pub fn heavy_b(seed: i64) -> i64 {
    let mut s = seed;
""")
    for m in range(6):
        for k in range(12):
            f.write(f"    s = i64::wrapping_add(s, b{m}::compute_b{m}_{k}(s, {m + k + 1}));\n")
    f.write("    s\n}\n")

# depa: 6 non-trivial computation modules calling depb
for m in range(6):
    lines = [f"// depa module a{m}", "use depb;"]
    for k in range(12):
        c1 = 5 + ((m + k) % 9)
        c2 = 11 + ((m * 3 + k) % 11)
        lines.append(f"pub fn compute_a{m}_{k}(mut x: i64, y: i64) -> i64 {{")
        lines.append(f"    let mut acc = i64::wrapping_add(x, i64::wrapping_mul(y, {c1}));")
        lines.append(f"    let mut i: i64 = 0;")
        lines.append(f"    while({{ i < 5 }}) {{")
        lines.append(f"        let t = i64::wrapping_add(i64::wrapping_mul(acc, {c2}), int_xor(i, {k}));")
        lines.append(f"        acc = if(int_and(t, 3) == 0) {{ i64::wrapping_add(t, x) }} else {{ i64::wrapping_sub(t, y) }};")
        lines.append(f"        x = i64::wrapping_add(x, 1);")
        lines.append(f"        i = i + 1")
        lines.append(f"    }};")
        lines.append(f"    acc")
        lines.append(f"}}")
    with open(os.path.join(ws, f"depa/src/a{m}.glorious"), "w") as f:
        f.write("\n".join(lines) + "\n")

with open(os.path.join(ws, "depa/src/lib.glorious"), "w") as f:
    f.write("""use depb;
pub mod a0;
pub mod a1;
pub mod a2;
pub mod a3;
pub mod a4;
pub mod a5;

pub fn combine_a(x: i64) -> i64 {
    let p = depb::Pair { a: 3i64, b: 7i64 };
    let c = depb::Choice::Two(4i64, 5i64);
    depb::helper_b(x) + depb::fast_inline(x) + depb::score_pair(p) + depb::score_choice(c)
}

pub fn heavy_a(seed: i64) -> i64 {
    let mut s = depb::heavy_b(seed);
""")
    for m in range(6):
        for k in range(12):
            f.write(f"    s = i64::wrapping_add(s, a{m}::compute_a{m}_{k}(s, {m + k + 2}));\n")
    f.write("    s\n}\n")

with open(os.path.join(ws, "app/src/main.glorious"), "w") as f:
    f.write("""use depa;
use depb;

fn root_tag() -> i64 {
    1000i64
}

fn main() {
    let h = depa::heavy_a(1i64);
    let c = depa::combine_a(5i64);
    let r = root_tag();
    let p = depb::Pair { a: 2i64, b: 9i64 };
    let ps = depb::score_pair(p);
    let msg = str_cat(("r=", to_string(&r).as_str(), ",c=", to_string(&c).as_str(), ",ps=", to_string(&ps).as_str(), ",h=", to_string(&h).as_str()));
    say(msg)
}
""")
PY

app="$ws/app"
# Note: helper_b(5)=15, fast_inline(5)=11, score_pair(3,7)=307, score_choice(Two(4,5))=54 => combine_a(5)=387; score_pair(2,9)=209

# -----------------------------------------------------------------------------
# 1. Cold `glorious-build build` & verify cache artifacts + runtime output
# -----------------------------------------------------------------------------
t0=$(now_ms)
(cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/cold-build.log" 2>&1) || {
    bad "1: cold glorious-build build failed"
    cat "$tmp/cold-build.log" >&2
    exit 1
}
t1=$(now_ms)
cold_build_ms=$((t1 - t0))

exe="$app/target/bin/app"
out_cold=$(timeout 30s "$exe")
case "$out_cold" in
    "r=1000,c=387,ps=209,h="*) ok "1a: cold multi-package build ran ($out_cold, ${cold_build_ms}ms)" ;;
    *) bad "1a: unexpected cold output: $out_cold" ;;
esac

if ls "$app/target/.glorious-cache/objs"/core-v1-*.o >/dev/null 2>&1; then
    ok "1b: persistent core-v1 shard cache populated in target/.glorious-cache/objs"
else
    bad "1b: missing core-v1-*.o in target/.glorious-cache/objs"
fi

if ls "$app/target/.glorious-cache/front"/vuses-v1-*.ok >/dev/null 2>&1; then
    ok "1c: persistent front-end cache populated in target/.glorious-cache/front"
else
    bad "1c: missing vuses-v1-*.ok in target/.glorious-cache/front"
fi

# Record mtime of an unchanged staged dependency file under target/src/...
staged_depb="$app/target/src/app/depb/b0.glorious"
if [ -f "$staged_depb" ]; then
    mtime_before=$(stat -c %Y.%N "$staged_depb" 2>/dev/null || stat -c %Y "$staged_depb")
else
    staged_depb=$(find "$app/target/src" -name "b0.glorious" | head -n 1)
    mtime_before=$(stat -c %Y.%N "$staged_depb" 2>/dev/null || stat -c %Y "$staged_depb")
fi

# -----------------------------------------------------------------------------
# 2. 1-line edit in app/src/main.glorious: mtime preservation, NEW output, shard skip & speedup
# -----------------------------------------------------------------------------
sleep 0.05
sed -i 's/1000i64/2000i64/' "$app/src/main.glorious"

t0=$(now_ms)
(cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/warm-build.log" 2>&1) || {
    bad "2: incremental glorious-build build failed after root edit"
    cat "$tmp/warm-build.log" >&2
    exit 1
}
t1=$(now_ms)
warm_build_ms=$((t1 - t0))

mtime_after=$(stat -c %Y.%N "$staged_depb" 2>/dev/null || stat -c %Y "$staged_depb")
if [ "$mtime_before" = "$mtime_after" ]; then
    ok "2a: unchanged staged dependency file preserved mtime ($staged_depb)"
else
    bad "2a: unchanged staged dependency file mtime changed ($mtime_before -> $mtime_after)"
fi

out_edit1=$(timeout 30s "$exe")
case "$out_edit1" in
    "r=2000,c=387,ps=209,h="*) ok "2b: root body edit produced NEW output ($out_edit1, warm ${warm_build_ms}ms vs cold ${cold_build_ms}ms)" ;;
    *) bad "2b: stale output after root body edit: $out_edit1" ;;
esac

# Verify direct pre-SSA shard skip rate on the staged root entry using target/.glorious-cache
staged_main="$app/target/src/app/main.glorious"
sed -i 's/2000i64/2001i64/' "$staged_main"
nice -n 19 ionice -c 3 "$g2" native "$staged_main" -o "$tmp/app-stats" --opt 0 --cache-dir "$app/target/.glorious-cache" --stats > "$tmp/native-stats.log" 2>&1 || {
    bad "2c: glorious2 native --stats failed"
    cat "$tmp/native-stats.log" >&2
}
read -r sk_h sk_t <<< "$(parse_core_skip "$tmp/native-stats.log" || echo "0 0")"
if [ -n "${sk_t:-}" ] && [ "$sk_t" -ge 8 ] && [ $((sk_h * 100 / sk_t)) -ge 75 ]; then
    ok "2c: pre-SSA core shard skip rate >= 75% ($sk_h/$sk_t shards skipped via core cache)"
else
    bad "2c: pre-SSA core shard skip rate too low ($sk_h/$sk_t): $(cat "$tmp/native-stats.log")"
fi
out_stats=$(timeout 30s "$tmp/app-stats")
case "$out_stats" in
    "r=2001,c=387,ps=209,h="*) ok "2d: pre-SSA cached native binary produced NEW output ($out_stats)" ;;
    *) bad "2d: unexpected output from pre-SSA cached binary: $out_stats" ;;
esac

# -----------------------------------------------------------------------------
# 3. Edit normal helper in dependency package (depb::helper_b)
# -----------------------------------------------------------------------------
sed -i 's/x + 10i64/x + 110i64/' "$ws/depb/src/lib.glorious"
(cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/dep-edit.log" 2>&1) || {
    bad "3: rebuild failed after depb::helper_b edit"
    cat "$tmp/dep-edit.log" >&2
    exit 1
}
out_dep1=$(timeout 30s "$exe")
# combine_a(5): 115 + 11 + 307 + 54 = 487
case "$out_dep1" in
    "r=2000,c=487,ps=209,h="*) ok "3: depb normal helper edit invalidated & produced NEW output ($out_dep1)" ;;
    *) bad "3: stale output after depb normal helper edit: $out_dep1" ;;
esac

# -----------------------------------------------------------------------------
# 4. Edit #[inline(always)] helper in dependency package (depb::fast_inline)
# -----------------------------------------------------------------------------
sed -i 's/x \* 2i64 + 1i64/x * 3i64 + 7i64/' "$ws/depb/src/lib.glorious"
(cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/inline-edit.log" 2>&1) || {
    bad "4: rebuild failed after #[inline(always)] depb::fast_inline edit"
    cat "$tmp/inline-edit.log" >&2
    exit 1
}
out_inl=$(timeout 30s "$exe")
# fast_inline(5)=22 (was 11, +11) => combine_a(5)=498
case "$out_inl" in
    "r=2000,c=498,ps=209,h="*) ok "4: #[inline(always)] dep helper edit invalidated callers & produced NEW output ($out_inl)" ;;
    *) bad "4: stale output after #[inline(always)] dep helper edit: $out_inl" ;;
esac

# Also test #[inline(always)] invalidation at --opt 3!
(cd "$app" && nice -n 19 ionice -c 3 "$gb" build --release > "$tmp/rel1.log" 2>&1)
out_rel1=$(timeout 30s "$exe")
sed -i 's/x \* 3i64 + 7i64/x * 4i64 + 9i64/' "$ws/depb/src/lib.glorious"
(cd "$app" && nice -n 19 ionice -c 3 "$gb" build --release > "$tmp/rel2.log" 2>&1)
out_rel2=$(timeout 30s "$exe")
# fast_inline(5)=29 (+7 over 22) => combine_a(5)=505
case "$out_rel2" in
    "r=2000,c=505,ps=209,h="*) ok "4b: #[inline(always)] dep helper edit invalidated at --release/-O3 ($out_rel2)" ;;
    *) bad "4b: stale output at --release/-O3 after #[inline(always)] edit: $out_rel2 (was $out_rel1)" ;;
esac

# -----------------------------------------------------------------------------
# 5. Edit struct field layout & enum variant in dependency package (depb)
# -----------------------------------------------------------------------------
python3 - "$ws" << 'PY'
import os, sys
ws = sys.argv[1]
with open(os.path.join(ws, "depb/src/lib.glorious"), "r") as f:
    s = f.read()
s = s.replace(
"""pub struct Pair {
    pub a: i64,
    pub b: i64
}""",
"""pub struct Pair {
    pub tag: u8,
    pub b: i64,
    pub a: i64
}"""
)
s = s.replace(
"""pub enum Choice {
    One(i64),
    Two(i64, i64)
}""",
"""pub enum Choice {
    Zero,
    One(i64),
    Two(i64, i64)
}"""
)
s = s.replace(
"""pub fn score_pair(p: Pair) -> i64 {
    p.a * 100i64 + p.b
}""",
"""pub fn score_pair(p: Pair) -> i64 {
    p.a * 100i64 + p.b + int(p.tag)
}"""
)
s = s.replace(
"""    match(c) {
        Choice::One(v) => v,
        Choice::Two(x, y) => x + y * 10i64
    }""",
"""    match(c) {
        Choice::Zero => 0i64,
        Choice::One(v) => v,
        Choice::Two(x, y) => x + y * 10i64 + 1000i64
    }"""
)
with open(os.path.join(ws, "depb/src/lib.glorious"), "w") as f:
    f.write(s)

with open(os.path.join(ws, "depa/src/lib.glorious"), "r") as f:
    sa = f.read()
sa = sa.replace("depb::Pair { a: 3i64, b: 7i64 }", "depb::Pair { tag: 5u8, b: 7i64, a: 3i64 }")
with open(os.path.join(ws, "depa/src/lib.glorious"), "w") as f:
    f.write(sa)

with open(os.path.join(ws, "app/src/main.glorious"), "r") as f:
    sm = f.read()
sm = sm.replace("depb::Pair { a: 2i64, b: 9i64 }", "depb::Pair { tag: 4u8, b: 9i64, a: 2i64 }")
with open(os.path.join(ws, "app/src/main.glorious"), "w") as f:
    f.write(sm)
PY

(cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/layout-edit.log" 2>&1) || {
    bad "5: rebuild failed after struct/enum layout edit"
    cat "$tmp/layout-edit.log" >&2
    exit 1
}
out_lay=$(timeout 30s "$exe")
# score_pair(tag=5,b=7,a=3)=312 (+5), score_choice(Two(4,5))=1054 (+1000) => combine_a(5)=1510; score_pair(tag=4,b=9,a=2)=213
case "$out_lay" in
    "r=2000,c=1510,ps=213,h="*) ok "5: struct field layout + enum variant edit invalidated & produced NEW output ($out_lay)" ;;
    *) bad "5: stale/wrong output after struct/enum layout edit: $out_lay" ;;
esac

# -----------------------------------------------------------------------------
# 6-9. Error detection soundness (NEVER return false cache pass!)
# -----------------------------------------------------------------------------
# Warm check cache first
(cd "$app" && nice -n 19 ionice -c 3 "$gb" check > "$tmp/check-warm0.log" 2>&1) || {
    bad "6pre: glorious-build check failed on valid project"
    cat "$tmp/check-warm0.log" >&2
    exit 1
}
if ls "$app/target/.glorious-cache/front"/vtype-v1-*.ok >/dev/null 2>&1; then
    ok "6pre: glorious-build check populated shared target/.glorious-cache/front"
else
    bad "6pre: glorious-build check did not populate shared target/.glorious-cache/front"
fi

cp "$app/src/main.glorious" "$tmp/main.good.glorious"
cp "$ws/depb/src/lib.glorious" "$tmp/depb.good.glorious"

# 6: Use-after-move / borrow error in root main.glorious
python3 - "$app/src/main.glorious" << 'PY'
import sys
p = sys.argv[1]
with open(p) as f:
    s = f.read()
s = s.replace("let msg =", "let s_err = String::from(\"abc\"); let s_err2 = s_err; let _s_bad = s_err; let msg =")
with open(p, "w") as f:
    f.write(s)
PY

if (cd "$app" && nice -n 19 ionice -c 3 "$gb" check > "$tmp/err-uam-chk.log" 2>&1); then
    bad "6a: glorious-build check FALSELY PASSED on use-after-move in main.glorious!"
else
    ok "6a: glorious-build check rejected use-after-move in main.glorious"
fi
if (cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/err-uam-bld.log" 2>&1); then
    bad "6b: glorious-build build FALSELY PASSED on use-after-move in main.glorious!"
else
    ok "6b: glorious-build build rejected use-after-move in main.glorious"
fi

# 7: Type error in root main.glorious
cp "$tmp/main.good.glorious" "$app/src/main.glorious"
sed -i 's/let r = root_tag();/let r: i64 = "not_an_int";/' "$app/src/main.glorious"

if (cd "$app" && nice -n 19 ionice -c 3 "$gb" check > "$tmp/err-ty-chk.log" 2>&1); then
    bad "7a: glorious-build check FALSELY PASSED on type error in main.glorious!"
else
    ok "7a: glorious-build check rejected type error in main.glorious"
fi
if (cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/err-ty-bld.log" 2>&1); then
    bad "7b: glorious-build build FALSELY PASSED on type error in main.glorious!"
else
    ok "7b: glorious-build build rejected type error in main.glorious"
fi

# 8: Borrow/use-after-move AND type error in dependency package (depb)
cp "$tmp/main.good.glorious" "$app/src/main.glorious"
sed -i 's/x + 110i64/{ let d_s = String::from("x"); let d_s2 = d_s; let _d_bad = d_s; x + 110i64 }/' "$ws/depb/src/lib.glorious"

if (cd "$app" && nice -n 19 ionice -c 3 "$gb" check > "$tmp/err-dep-uam.log" 2>&1); then
    bad "8a: glorious-build check FALSELY PASSED on use-after-move in depb!"
else
    ok "8a: glorious-build check rejected use-after-move in depb"
fi

cp "$tmp/depb.good.glorious" "$ws/depb/src/lib.glorious"
sed -i 's/x + 110i64/"bad_type"/' "$ws/depb/src/lib.glorious"

if (cd "$app" && nice -n 19 ionice -c 3 "$gb" check > "$tmp/err-dep-ty-chk.log" 2>&1); then
    bad "8b: glorious-build check FALSELY PASSED on type error in depb!"
else
    ok "8b: glorious-build check rejected type error in depb"
fi
if (cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/err-dep-ty-bld.log" 2>&1); then
    bad "8c: glorious-build build FALSELY PASSED on type error in depb!"
else
    ok "8c: glorious-build build rejected type error in depb"
fi

# 9: Fix errors (with a fresh edit so glorious-build performs a full recovery rebuild) -> builds & checks cleanly again
cp "$tmp/depb.good.glorious" "$ws/depb/src/lib.glorious"
cp "$tmp/main.good.glorious" "$app/src/main.glorious"
sed -i 's/2000i64/2005i64/' "$app/src/main.glorious"

(cd "$app" && nice -n 19 ionice -c 3 "$gb" check > "$tmp/recover-chk.log" 2>&1) || {
    bad "9a: glorious-build check failed after fixing errors"
    cat "$tmp/recover-chk.log" >&2
}
(cd "$app" && nice -n 19 ionice -c 3 "$gb" build > "$tmp/recover-bld.log" 2>&1) || {
    bad "9b: glorious-build build failed after fixing errors"
    cat "$tmp/recover-bld.log" >&2
}
out_rec=$(timeout 30s "$exe")
case "$out_rec" in
    "r=2005,c=1510,ps=213,h="*) ok "9: recovered cleanly after fixing errors ($out_rec)" ;;
    *) bad "9: unexpected output after recovery: $out_rec" ;;
esac

# -----------------------------------------------------------------------------
# 10. --no-cache equivalence
# -----------------------------------------------------------------------------
nice -n 19 ionice -c 3 "$g2" native "$staged_main" -o "$tmp/app-nocache" --opt 0 --no-cache > "$tmp/nocache.log" 2>&1 || {
    bad "10: glorious2 native --no-cache failed"
    cat "$tmp/nocache.log" >&2
}
out_nc=$(timeout 30s "$tmp/app-nocache")
if [ "$out_nc" = "$out_rec" ]; then
    ok "10: --no-cache output matches cached incremental build identically ($out_nc)"
else
    bad "10: --no-cache output mismatch: $out_nc vs $out_rec"
fi

# -----------------------------------------------------------------------------
# 11. Front-end `glorious2 check` cache hit ratio & speedup on 1-line edit
# -----------------------------------------------------------------------------
chk_cache="$tmp/chk-cache"
mkdir -p "$chk_cache"
t0=$(now_ms)
nice -n 19 ionice -c 3 "$g2" check "$staged_main" --cache-dir "$chk_cache" --stats > "$tmp/chk-cold.log" 2>&1
t1=$(now_ms)
chk_cold_ms=$((t1 - t0))

sed -i 's/2005i64/2006i64/' "$staged_main"
t0=$(now_ms)
nice -n 19 ionice -c 3 "$g2" check "$staged_main" --cache-dir "$chk_cache" --stats > "$tmp/chk-warm.log" 2>&1
t1=$(now_ms)
chk_warm_ms=$((t1 - t0))

read -r th tt uh ut <<< "$(parse_check_cache "$tmp/chk-warm.log" || echo "0 0 0 0")"
if [ -n "${tt:-}" ] && [ "$tt" -ge 10 ] && [ $((th * 100 / tt)) -ge 80 ] && [ $((uh * 100 / ut)) -ge 80 ]; then
    ok "11: check 1-line edit cached $th/$tt types & $uh/$ut uses (cold ${chk_cold_ms}ms -> warm ${chk_warm_ms}ms)"
else
    bad "11: check cache hit ratio too low ($th/$tt types, $uh/$ut uses): $(cat "$tmp/chk-warm.log")"
fi

echo "=== SUMMARY: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
