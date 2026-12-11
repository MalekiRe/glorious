#!/usr/bin/env bash
# End-to-end viability & soundness test suite for `glorious-verify`
# (pure-Glorious Lean 4 CIC Kernel + Core-IR Pure-Function Extractor + Certificate Checker).
set -euo pipefail

export SKIP_GPU=1

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
else
    G="$root/build/bootstrap/glorious2"
fi
export GLORIOUS="$G"
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"

if [ ! -x "$G" ]; then
    echo "FAIL: compiler binary not found at $G" >&2
    exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-verify-ci.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# Locate or build branch-matched libglorious_rt.a without touching compiler/
rt="${GLORIOUS_RT:-}"
if [ -n "${GLORIOUS_VERIFY_BIN:-}" ] && [ -x "${GLORIOUS_VERIFY_BIN}" ]; then
    :
elif [ -z "$rt" ] && [ -f "$root/compiler/runtime/libglorious_rt.a" ] && [ ! "$root/compiler/runtime/libglorious_rt.a" -ot "$G" ]; then
    rt="$root/compiler/runtime/libglorious_rt.a"
elif [ -z "$rt" ] && [ -f "$root/build/libglorious_rt.a" ] && [ ! "$root/build/libglorious_rt.a" -ot "$G" ]; then
    rt="$root/build/libglorious_rt.a"
elif [ -z "$rt" ]; then
    echo "=== Building temporary libglorious_rt.a in $tmp ==="
    rt="$tmp/libglorious_rt.a"
    ulimit -c 0
    nice -n 19 ionice -c 3 env SKIP_GPU=1 GLORIOUSC="$G" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" \
        sh "$root/compiler/runtime/build.sh" "$rt"
fi
export GLORIOUS_RT="$rt"
export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$root/build/tools-cache}"

pass=0
fail=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1: $2" >&2; }

assert_contains() {
    local name=$1 haystack=$2 needle=$3
    if printf '%s\n' "$haystack" | grep -Fq -- "$needle"; then
        ok "$name"
    else
        bad "$name" "missing expected substring: $needle"
        printf '%s\n' "$haystack" >&2
    fi
}

echo "=== [1/6] Zero-unsafe audit on packages/tools/verify/ ==="
if find "$root/packages/tools/verify" -name '*.glorious' -print0 | xargs -0 sed 's|//.*||' | grep -n '\bunsafe\b'; then
    bad "zero-unsafe audit" "found forbidden unsafe keyword in packages/tools/verify/"
else
    ok "zero unsafe in packages/tools/verify/"
fi

echo "=== [2/6] Building glorious-verify natively via packages/tools/build/tool.sh ==="
mkdir -p "$root/build/bootstrap"
if [ -n "${GLORIOUS_VERIFY_BIN:-}" ] && [ -x "${GLORIOUS_VERIFY_BIN}" ]; then
    bin="$GLORIOUS_VERIFY_BIN"
    ok "using prebuilt glorious-verify ($bin)"
else
    bin="$root/build/bootstrap/glorious-verify"
    ulimit -c 0
    nice -n 19 ionice -c 3 sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/verify" verify "$bin"
    ok "build glorious-verify"
fi

echo "=== [3/6] CIC Kernel Self-Test (5 Accept + 5 Adversarial Forgeries) ==="
st_out=$(timeout 30s "$bin" selftest 2>&1)
printf '%s\n' "$st_out"
assert_contains "selftest 10/10" "$st_out" "10/10 PASSED (5 accept + 5 adversarial reject)"
assert_contains "selftest accept poly_id" "$st_out" "PASS [accept 1/5]"
assert_contains "selftest accept compose" "$st_out" "PASS [accept 2/5]"
assert_contains "selftest accept Eq.refl" "$st_out" "PASS [accept 3/5]"
assert_contains "selftest accept Nat.rec induction" "$st_out" "PASS [accept 4/5]"
assert_contains "selftest accept proof irrelevance" "$st_out" "PASS [accept 5/5]"
assert_contains "selftest reject universe paradox" "$st_out" "PASS [reject 1/5]"
assert_contains "selftest reject fake Eq.refl" "$st_out" "PASS [reject 2/5]"
assert_contains "selftest reject ill-typed app" "$st_out" "PASS [reject 3/5]"
assert_contains "selftest reject unbound BVar & FVar" "$st_out" "PASS [reject 4/5]"
assert_contains "selftest reject tampered proof" "$st_out" "PASS [reject 5/5]"

echo "=== [4/6] Live Core-IR Pure-Function Extraction (--emit-lean) ==="
src="$root/packages/tools/verify/examples/pure_math.glorious"
for fn in double_add max_u64 clamp_u64 abs_diff align_up sum_to; do
    lean_out=$(timeout 30s "$bin" emit-lean "$src" --fn "$fn" --library "$GLORIOUS_LIBRARY" 2>&1)
    assert_contains "emit-lean $fn" "$lean_out" "def $fn "
done

# Reject impure function (/ {Console})
cat > "$tmp/impure.glorious" <<'EOF'
use std::host::{run_host, println, Console};

pub fn impure_add(a: usize, b: usize) -> usize / {Console} {
    println("side effect!");
    a + b
}

pub fn main() -> () {
    run_host({
        let _ = impure_add(1, 2);
        ()
    })
}
EOF
set +e
imp_out=$(timeout 30s "$bin" emit-lean "$tmp/impure.glorious" --fn impure_add --library "$GLORIOUS_LIBRARY" 2>&1)
imp_rc=$?
set -e
if [ "$imp_rc" -ne 0 ]; then
    ok "reject impure function exit non-zero ($imp_rc)"
    assert_contains "reject impure diagnostic" "$imp_out" "impure"
else
    bad "reject impure function" "expected non-zero exit for impure function"
fi

echo "=== [5/6] End-to-End Tamper-Evident Certificate Verification ==="
cert_da="$root/packages/tools/verify/examples/double_add.gproof"
cert_mx="$root/packages/tools/verify/examples/max_u64.gproof"

# Test 1a & 1b: Valid source + valid certificate -> PASS
chk_da=$(timeout 30s "$bin" check "$src" --fn double_add --cert "$cert_da" --library "$GLORIOUS_LIBRARY" 2>&1)
printf '%s\n' "$chk_da"
assert_contains "check valid double_add" "$chk_da" "VERIFIED:"
assert_contains "binding double_add structurally identical" "$chk_da" "structurally identical"

chk_mx=$(timeout 30s "$bin" check "$src" --fn max_u64 --cert "$cert_mx" --library "$GLORIOUS_LIBRARY" 2>&1)
printf '%s\n' "$chk_mx"
assert_contains "check valid max_u64" "$chk_mx" "VERIFIED:"
assert_contains "binding max_u64 structurally identical" "$chk_mx" "structurally identical"

# Test 2a: Mutate 1 token in Glorious `double_add` body (`a + b` -> `a + b + 1`) -> IMMEDIATE FAIL
sed 's/(a + b) + (a + b)/(a + b) + (a + b + 1)/' "$src" > "$tmp/mut_da.glorious"
set +e
mut_da_out=$(timeout 30s "$bin" check "$tmp/mut_da.glorious" --fn double_add --cert "$cert_da" --library "$GLORIOUS_LIBRARY" 2>&1)
mut_da_rc=$?
set -e
if [ "$mut_da_rc" -ne 0 ]; then
    ok "drift detection double_add exit non-zero ($mut_da_rc)"
    assert_contains "drift detection double_add msg" "$mut_da_out" "CODE-VS-PROOF DRIFT DETECTED"
else
    bad "drift detection double_add" "expected failure after mutating Glorious source"
fi

# Test 2b: Mutate 1 token in Glorious `max_u64` body (`{ b } else { a }` -> `{ a } else { b }`) -> IMMEDIATE FAIL
sed 's/if(a < b) { b } else { a }/if(a < b) { a } else { b }/' "$src" > "$tmp/mut_mx.glorious"
set +e
mut_mx_out=$(timeout 30s "$bin" check "$tmp/mut_mx.glorious" --fn max_u64 --cert "$cert_mx" --library "$GLORIOUS_LIBRARY" 2>&1)
mut_mx_rc=$?
set -e
if [ "$mut_mx_rc" -ne 0 ]; then
    ok "drift detection max_u64 exit non-zero ($mut_mx_rc)"
    assert_contains "drift detection max_u64 msg" "$mut_mx_out" "CODE-VS-PROOF DRIFT DETECTED"
else
    bad "drift detection max_u64" "expected failure after mutating max_u64"
fi

# Test 3a: Tamper 1 token in `double_add.gproof` (`#EN 11 2` -> `#EN 11 3`, claiming 2*(a+b) == 3*(a+b)) -> IMMEDIATE FAIL
sed 's/^#EN 11 2$/#EN 11 3/' "$cert_da" > "$tmp/tamper_da.gproof"
set +e
tmp_da_out=$(timeout 30s "$bin" check "$src" --fn double_add --cert "$tmp/tamper_da.gproof" --library "$GLORIOUS_LIBRARY" 2>&1)
tmp_da_rc=$?
set -e
if [ "$tmp_da_rc" -ne 0 ]; then
    ok "tampered cert double_add exit non-zero ($tmp_da_rc)"
    assert_contains "tampered cert double_add kernel rejection" "$tmp_da_out" "CERTIFICATE REJECTED by CIC kernel"
else
    bad "tampered cert double_add" "expected kernel rejection for tampered theorem"
fi

# Test 3b: Tamper 1 token in `max_u64.gproof` (claim max_u64 3 7 = 3) -> IMMEDIATE FAIL
sed 's/^#EA 43 42 8$/#EA 43 42 7/' "$cert_mx" > "$tmp/tamper_mx.gproof"
set +e
tmp_mx_out=$(timeout 30s "$bin" check "$src" --fn max_u64 --cert "$tmp/tamper_mx.gproof" --library "$GLORIOUS_LIBRARY" 2>&1)
tmp_mx_rc=$?
set -e
if [ "$tmp_mx_rc" -ne 0 ]; then
    ok "tampered cert max_u64 exit non-zero ($tmp_mx_rc)"
    assert_contains "tampered cert max_u64 kernel rejection" "$tmp_mx_out" "CERTIFICATE REJECTED by CIC kernel"
else
    bad "tampered cert max_u64" "expected kernel rejection for tampered max_u64 theorem"
fi

echo "=== [6/6] Custom Inductive (#IND/#CTOR/#REC) Certificate Parser Check ==="
cat > "$tmp/custom_ind.gproof" <<'EOF'
#PRELUDE
#NS 1 0 Switch
#NS 2 1 off
#NS 3 1 on
#NS 4 1 rec
#NS 5 0 Nat
#NS 6 0 Eq
#NS 7 6 refl
#NS 8 0 switch_to_nat
#NS 9 0 switch_on_eq_one
#NS 10 0 double_add

#US 1 0
#ES 1 1
#EC 2 1
#EC 3 2
#EC 4 3
#EC 5 5
#EC 6 6 1
#EC 7 7 1
#EN 8 0
#EN 9 1
#EV 10 0
#EV 11 1
#EV 12 2
#EV 13 3

-- Inductive Switch : Type 0 | off | on
#IND 1 1 0 0
#CTOR 2 2 1 0 0 0
#CTOR 3 2 1 1 0 0
-- Switch.rec : (m : Switch -> Type 0) -> m off -> m on -> (s : Switch) -> m s
#EP 20 0 2 1
#EA 21 10 3
#EA 22 11 4
#EA 23 13 10
#EP 24 0 2 23
#EP 25 0 22 24
#EP 26 0 21 25
#EP 27 0 20 26
-- rhs off := fun m f t => f; rhs on := fun m f t => t
#EL 30 0 22 11
#EL 31 0 21 30
#EL 32 0 20 31
#EL 33 0 22 10
#EL 34 0 21 33
#EL 35 0 20 34
#REC 4 27 1 0 0 1 2 0 2 2 0 32 3 0 35

-- def switch_to_nat (s : Switch) : Nat := Switch.rec (fun _ => Nat) 0 1 s
#EC 40 4
#EL 41 0 2 5
#EA 42 40 41
#EA 43 42 8
#EA 44 43 9
#EA 45 44 10
#EL 46 0 2 45
#EP 47 0 2 5
#DEF 8 47 46

-- theorem switch_on_eq_one : Eq.{1} Nat (switch_to_nat Switch.on) 1 := Eq.refl.{1} Nat 1
#EC 50 8
#EA 51 50 4
#EA 52 6 5
#EA 53 52 51
#EA 54 53 9
#EA 55 7 5
#EA 56 55 9
#THM 9 54 56

-- Bind double_add to satisfy check CLI
#NS 20 5 add
#EC 60 20
#EP 61 0 5 5
#EP 62 0 5 61
#EA 63 60 11
#EA 64 63 10
#EA 65 60 64
#EA 66 65 64
#EL 67 0 5 66
#EL 68 0 5 67
#DEF 10 62 68
#BIND 10 10
EOF
ind_out=$(timeout 30s "$bin" check "$src" --fn double_add --cert "$tmp/custom_ind.gproof" --library "$GLORIOUS_LIBRARY" 2>&1)
printf '%s\n' "$ind_out"
assert_contains "custom #IND/#CTOR/#REC iota reduction verified" "$ind_out" "VERIFIED:"

echo "=== Metrics Summary ==="
wc -l "$root/packages/tools/verify/kernel/kernel.glorious" \
      "$root/packages/tools/verify/cert/cert.glorious" \
      "$root/packages/tools/verify/extract/extract.glorious" \
      "$root/packages/tools/verify/verify.glorious"

echo ""
echo "=== Result: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
