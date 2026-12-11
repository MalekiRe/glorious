#!/bin/sh
# Comprehensive CPU-only test suite for Generic Index<Idx = usize> / IndexMut<Idx = usize> Slicing:
#   1. Sequence slicing (`Vec<T>`, `&[T]`, `&mut [T]`, `[T; N]`, `&Vec<T>`, `&mut Vec<T>`):
#      `a..b`, `a..=b`, empty & full slices, `&mut xs[a..b]` in-place mutation, chained slicing,
#      `for(xs[a..b])` & `for(&mut xs[a..b])`, non-Copy `Vec<String>`, lifetime preservation, NLL.
#   2. String slicing (`String`, `&String`, `&str`): ASCII + multi-byte UTF-8, `a..b` & `a..=b`,
#      empty slices, chained slices, lifetime preservation.
#   3. Map indexing (`HashMap<K, V>`, `BTreeMap<K, V>`): `map[&k]`, `&map[&k]`, `&mut map[&k]`,
#      `map[&k] = v`, `map[&k] += v`, `String` keys (`&k`, `&"lit"`, `"lit"`), non-Copy `String`
#      values, nested `HashMap<String, Vec<i64>>`, custom `IndexGet` / `IndexGetMut` struct.
#   4. Backends parity: LLVM native + C99 Clang ASan/LSan (0 leaks!) + x86-64 direct backend.
#   5. Runtime panic checks: OOB slice, inverted range, `0..=len`, `0..=usize::MAX`,
#      mid-UTF-8 char boundary, missing HashMap / BTreeMap key.
#   6. Compile-fail soundness tests: borrow conflicts, escaping local slices/map refs,
#      immutable mut-slicing, `&mut` on `&[T]` / `String`, direct slice assign, `String[usize]`.
set -eu

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
    G="$ROOT/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
else
    G="$ROOT/build/bootstrap/glorious2"
fi
LIB=${GLORIOUS_LIBRARY:-$ROOT/library}
RT=${GLORIOUS_RT:-$ROOT/compiler/runtime/libglorious_rt.a}
CC=${CC:-clang}
export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

WORK=$(mktemp -d "${TMPDIR:-/tmp}/glorious-index-slicing.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

PASS=0
FAIL=0

ok() {
    PASS=$((PASS + 1))
    printf '  PASS: %s\n' "$1"
}

bad() {
    FAIL=$((FAIL + 1))
    printf '  FAIL: %s (%s)\n' "$1" "$2" >&2
}

echo "=== Generic Index & Slicing Suite (GLORIOUS=$G) ==="

echo "--- [0] Building C99 runtime with Clang ASan + LSan ---"
(ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --raw-rt --library "$LIB" "$ROOT/compiler/runtime/rt.glorious" -o "$WORK/rt.c")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$WORK/rt.c" -o "$WORK/rt_asan.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -c "$ROOT/compiler/runtime/switch.S" -o "$WORK/switch.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/abi_shims.c" -o "$WORK/abi_shims_asan.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/intrinsics.c" -o "$WORK/intrinsics_asan.o")

run_all_backends() {
    name=$1
    src=$2
    marker=$3

    # 1. LLVM native
    bin="$WORK/${name}_llvm"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" native --library "$LIB" "$src" -o "$bin" >"$WORK/${name}.llvm.log" 2>&1); then
        bad "${name}_llvm_compile" "$(head -n 25 "$WORK/${name}.llvm.log")"
        return
    fi
    if ! timeout 30s "$bin" >"$WORK/${name}.llvm.out" 2>"$WORK/${name}.llvm.err"; then
        bad "${name}_llvm_run" "$(cat "$WORK/${name}.llvm.out" "$WORK/${name}.llvm.err")"
        return
    fi
    if grep -qF -- "$marker" "$WORK/${name}.llvm.out"; then
        ok "${name}_llvm"
    else
        bad "${name}_llvm_marker" "missing $marker: $(cat "$WORK/${name}.llvm.out")"
    fi

    # 2. C99 Clang ASan + LSan (0 leaks)
    csrc="$WORK/${name}.c"
    cbin="$WORK/${name}_asan"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --library "$LIB" "$src" -o "$csrc" >"$WORK/${name}.c.log" 2>&1); then
        bad "${name}_c99_codegen" "$(head -n 25 "$WORK/${name}.c.log")"
        return
    fi
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer \
        "$csrc" "$WORK/rt_asan.o" "$WORK/switch.o" "$WORK/abi_shims_asan.o" "$WORK/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$cbin" >"$WORK/${name}.cc.log" 2>&1); then
        bad "${name}_asan_compile" "$(head -n 25 "$WORK/${name}.cc.log")"
        return
    fi
    set +e
    ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" timeout 30s "$cbin" >"$WORK/${name}.asan.out" 2>"$WORK/${name}.asan.err"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] && grep -qF -- "$marker" "$WORK/${name}.asan.out"; then
        ok "${name}_asan_lsan_0leaks"
    else
        bad "${name}_asan_lsan" "rc=$rc $(cat "$WORK/${name}.asan.out" "$WORK/${name}.asan.err" | head -n 30)"
    fi

    # 3. Direct x86-64 backend parity
    xbin="$WORK/${name}_x86"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUS_BACKEND=x86 "$G" native --library "$LIB" "$src" -o "$xbin" >"$WORK/${name}.x86.log" 2>&1); then
        bad "${name}_x86_compile" "$(head -n 25 "$WORK/${name}.x86.log")"
        return
    fi
    if ! timeout 30s "$xbin" >"$WORK/${name}.x86.out" 2>"$WORK/${name}.x86.err"; then
        bad "${name}_x86_run" "$(cat "$WORK/${name}.x86.out" "$WORK/${name}.x86.err")"
        return
    fi
    if grep -qF -- "$marker" "$WORK/${name}.x86.out"; then
        ok "${name}_x86"
    else
        bad "${name}_x86_marker" "missing $marker: $(cat "$WORK/${name}.x86.out")"
    fi
}

run_panic() {
    name=$1
    src=$2
    pat=$3
    bin="$WORK/${name}_panic"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" native --library "$LIB" "$src" -o "$bin" >"$WORK/${name}.log" 2>&1); then
        bad "${name}_compile" "$(head -n 25 "$WORK/${name}.log")"
        return
    fi
    set +e
    timeout 30s "$bin" >"$WORK/${name}.out" 2>"$WORK/${name}.err"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        bad "$name" "expected non-zero panic exit, got rc=0"
    elif grep -qF -- "$pat" "$WORK/${name}.err" || grep -qF -- "$pat" "$WORK/${name}.out"; then
        ok "$name"
    else
        bad "$name" "rc=$rc missing '$pat' in: $(cat "$WORK/${name}.out" "$WORK/${name}.err" | head -n 10)"
    fi
}

run_compile_fail() {
    name=$1
    src=$2
    pat=$3
    if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" check --library "$LIB" "$src" >"$WORK/${name}.err" 2>&1); then
        bad "$name" "unexpectedly compiled!"
    elif [ -z "$pat" ] || grep -qF -- "$pat" "$WORK/${name}.err"; then
        ok "$name"
    else
        bad "$name" "failed, but missing '$pat': $(head -n 15 "$WORK/${name}.err")"
    fi
}

echo "--- [1] Sequence slicing (Vec, &[T], &mut [T], [T; N], for, non-Copy, NLL) ---"
cat << 'EOF' > "$WORK/t1_seq_slicing.glorious"
fn must(cond: Bool, msg: &str) {
    if(not(cond)) { abort(msg) } else { () }
}

fn head_vec<'a>(v: &'a Vec<i64>) -> &'a [i64] { v[0..2] }
fn tail_slice<'a>(s: &'a [i64]) -> &'a [i64] { s[1..s.len()] }
fn mid_mut<'a>(v: &'a mut Vec<i64>) -> &'a mut [i64] { &mut v[1..4] }

fn main() -> i64 {
    // Vec<i64> half-open & inclusive slicing
    let mut xs = Vec::from_array([10i64, 20, 30, 40, 50]);
    let s1 = xs[1..4];
    must(s1.len() == 3, "vec s1 len");
    must(s1[0] == 20 and { s1[1] == 30 } and { s1[2] == 40 }, "vec s1 elems");

    let s2 = xs[1..=3];
    must(s2.len() == 3 and { s2[0] == 20 } and { s2[2] == 40 }, "vec inclusive");

    // Empty and full slices
    let e0 = xs[0..0];
    let e2 = xs[2..2];
    let e5 = xs[5..5];
    let full = xs[0..5];
    let full_incl = xs[0..=4];
    must(e0.len() == 0 and { e2.len() == 0 } and { e5.len() == 0 }, "empty slices");
    must(full.len() == 5 and { full_incl.len() == 5 }, "full slices");

    let empty_v: Vec<i64> = Vec::new();
    must(empty_v[0..0].len() == 0, "empty vec 0..0");

    // Range variable
    let r = 2..5;
    let ri = 0..=2;
    must(xs[r].len() == 3 and { xs[r][0] == 30 }, "range var");
    must(xs[ri].len() == 3 and { xs[ri][2] == 30 }, "range incl var");

    // Chained slicing
    let ch = xs[1..5][1..3];
    must(ch.len() == 2 and { ch[0] == 30 } and { ch[1] == 40 }, "chained slice");

    // Borrowed &Vec and &[T] lifetime helpers
    let hv = head_vec(&xs);
    let ts = tail_slice(hv);
    must(ts.len() == 1 and { ts[0] == 20 }, "lifetime helpers");

    // Mutable slicing + NLL
    {
        let mut sub = &mut xs[1..4];
        sub[0] = 99;
        sub[2] += 5;
    };
    must(xs[1] == 99 and { xs[2] == 30 } and { xs[3] == 45 }, "mut slice write");

    // NLL without inner block: sub dies after last use
    let sub_nll = &mut xs[1..=3];
    sub_nll[1] = 77;
    must(xs[2] == 77, "nll after mut slice");

    // Direct indexing/mutation through &mut slice expression
    (&mut xs[0..2])[0] = 111;
    must(xs[0] == 111, "direct mut slice expr assign");

    // Nested mutable slice reborrow
    let sub_a = &mut xs[1..5];
    let sub_b = &mut sub_a[1..3];
    sub_b[0] = 222;
    sub_b[1] = 333;
    must(xs[2] == 222 and { xs[3] == 333 }, "nested mut slice");

    // Mutable slice via helper function
    let mm = mid_mut(&mut xs);
    mm[0] = 444;
    must(xs[1] == 444, "mid_mut helper");

    // for(xs[1..4]) and for(&mut xs[1..4])
    let mut sum = 0i64;
    for(xs[1..4]) { x => sum += *x };
    must(sum == 444 + 222 + 333, "for shared slice");

    for(&mut xs[1..4]) { x => *x += 1 };
    must(xs[1] == 445 and { xs[2] == 223 } and { xs[3] == 334 }, "for mut slice");

    // Fixed array [T; N] slicing (shared & mut)
    let mut arr = [1i64, 2, 3, 4, 5];
    let as1 = arr[1..4];
    let as2 = arr[2..=4];
    must(as1.len() == 3 and { as1[0] == 2 } and { as2.len() == 3 } and { as2[2] == 5 }, "fixed shared slice");
    let am = &mut arr[1..4];
    am[0] = 20;
    am[2] = 40;
    must(arr[1] == 20 and { arr[3] == 40 }, "fixed mut slice");

    // SliceMut -> shared slice & mut slice
    let sm = arr.as_mut_slice();
    let sm_shared = sm[0..3];
    must(sm_shared.len() == 3 and { sm_shared[1] == 20 }, "slicemut shared slice");
    let sm_sub = &mut sm[2..=4];
    sm_sub[0] = 300;
    must(arr[2] == 300, "slicemut mut slice");

    // Non-Copy Vec<String> slicing (ASan + LSan 0 leaks!)
    let mut strs = Vec::from_array([
        String::from("zero"),
        String::from("one"),
        String::from("two"),
        String::from("three")
    ]);
    let ss = strs[1..3];
    must(ss.len() == 2 and { ss[0].as_str() == "one" } and { (&strs[1..3][1]).as_str() == "two" }, "vec<String> shared slice");
    let sm_str = &mut strs[1..3];
    sm_str[0] = String::from("ONE");
    must(strs[1].as_str() == "ONE" and { strs[2].as_str() == "two" }, "vec<String> mut slice drop");

    println("SEQ_SLICING_OK");
    0
}
EOF
run_all_backends "t1_seq_slicing" "$WORK/t1_seq_slicing.glorious" "SEQ_SLICING_OK"

echo "--- [2] String & &str slicing (ASCII + UTF-8 + lifetimes) ---"
cat << 'EOF' > "$WORK/t2_str_slicing.glorious"
fn must(cond: Bool, msg: &str) {
    if(not(cond)) { abort(msg) } else { () }
}

fn static_prefix() -> &'static str { "hello world"[0..5] }
fn borrowed_prefix<'a>(s: &'a String) -> &'a str { s[0..5] }
fn ref_slice<'a>(s: &'a str) -> &'a str { s[1..=3] }

fn main() -> i64 {
    // ASCII String & &str
    let s = String::from("hello world");
    must(s[0..5] == "hello", "string 0..5");
    must(s[6..11] == "world", "string 6..11");
    must(s[0..=4] == "hello", "string 0..=4");
    must(s[0..0] == "" and { s[11..11] == "" } and { s[5..5] == "" }, "string empty");
    must(s[0..11] == "hello world", "string full");

    let lit = "abcdef";
    must(lit[1..4] == "bcd", "str 1..4");
    must(lit[1..=4] == "bcde", "str 1..=4");
    must(lit[0..5][1..4] == "bcd", "chained str slice");
    must(eq(&s[0..5], &"hello"), "eq(&s[0..5], &hello)");

    // Lifetime helpers
    must(static_prefix() == "hello", "static_prefix");
    must(borrowed_prefix(&s) == "hello", "borrowed_prefix");
    must(ref_slice(lit) == "bcd", "ref_slice");

    // Multi-byte UTF-8: 'h'(1) 'é'(2: 1..3) 'l'(1: 3..4) 'l'(1: 4..5) 'o'(1: 5..6) ' '(1: 6..7) '🌍'(4: 7..11) '!'(1: 11..12)
    let u = String::from("héllo 🌍!");
    must(u.len() == 12, "utf8 byte len");
    must(u[0..1] == "h", "utf8 h");
    must(u[1..3] == "é", "utf8 é");
    must(u[1..=2] == "é", "utf8 é incl");
    must(u[0..6] == "héllo", "utf8 héllo");
    must(u[7..11] == "🌍", "utf8 globe");
    must(u[7..=10] == "🌍", "utf8 globe incl");
    must(u[11..12] == "!", "utf8 bang");
    must(u[7..7] == "", "utf8 empty boundary");

    let uref = u.as_str();
    must(uref[1..3] == "é" and { uref[7..11] == "🌍" }, "utf8 &str slice");

    // 3-byte CJK UTF-8
    let jp = "日本語";
    must(jp.len() == 9, "jp len");
    must(jp[0..3] == "日" and { jp[3..6] == "本" } and { jp[6..=8] == "語" }, "jp slice");

    println("STR_SLICING_OK");
    0
}
EOF
run_all_backends "t2_str_slicing" "$WORK/t2_str_slicing.glorious" "STR_SLICING_OK"

echo "--- [3] Map indexing (HashMap, BTreeMap, String keys, non-Copy values, custom IndexGet) ---"
cat << 'EOF' > "$WORK/t3_map_indexing.glorious"
use std::hash::{HashMap};
use std::collections::{BTreeMap};

fn must(cond: Bool, msg: &str) {
    if(not(cond)) { abort(msg) } else { () }
}

fn lookup_hm<'a>(m: &'a HashMap<i64, i64>, k: &i64) -> &'a i64 { &m[k] }
fn lookup_bm<'a>(m: &'a BTreeMap<i64, i64>, k: &i64) -> &'a i64 { &m[k] }

struct Grid {
    data: Vec<i64>,
    cols: usize
}
impl IndexGet<(usize, usize)> for Grid {
    type Output = i64;
    fn index_get<'a>(g: &'a Grid, rc: (usize, usize)) -> &'a i64 {
        &g.data[rc.0 * g.cols + rc.1]
    }
}
impl IndexGetMut<(usize, usize)> for Grid {
    type Output = i64;
    fn index_get_mut<'a>(g: &'a mut Grid, rc: (usize, usize)) -> &'a mut i64 {
        &mut g.data[rc.0 * g.cols + rc.1]
    }
}

fn main() -> i64 {
    // HashMap<i64, i64>
    let mut hm: HashMap<i64, i64> = HashMap::new();
    HashMap::insert(&mut hm, 1, 100);
    HashMap::insert(&mut hm, 2, 200);
    must(hm[&1] == 100 and { *(&hm[&2]) == 200 }, "hm int read");
    hm[&1] = 150;
    hm[&2] += 50;
    must(hm[&1] == 150 and { hm[&2] == 250 }, "hm int write");
    let rmut = &mut hm[&1];
    *rmut = 175;
    must(*lookup_hm(&hm, &1) == 175, "hm mut ref + helper");

    // HashMap<String, String> (non-Copy key + non-Copy value -> ASan/LSan 0 leaks!)
    let mut hms: HashMap<String, String> = HashMap::new();
    HashMap::insert(&mut hms, String::from("alpha"), String::from("one"));
    HashMap::insert(&mut hms, String::from("beta"), String::from("two"));
    let ka = String::from("alpha");
    must((&hms[&ka]).as_str() == "one", "hm String &key");
    must((&hms[&"beta"]).as_str() == "two", "hm String &&str");
    must(hms["alpha"].len() == 3, "hm String &str direct + method");
    hms["alpha"] = String::from("ONE_NEW");
    hms[&ka] += "!";
    must(hms["alpha"].as_str() == "ONE_NEW!", "hm String replace + add_assign");
    must((&hms[&String::from("beta")]).as_str() == "two", "hm temp String key");

    // BTreeMap<i64, i64>
    let mut bm: BTreeMap<i64, i64> = BTreeMap::new();
    BTreeMap::insert(&mut bm, 10, 1000);
    BTreeMap::insert(&mut bm, 20, 2000);
    must(bm[&10] == 1000 and { *lookup_bm(&bm, &20) == 2000 }, "bm int read");
    bm[&10] = 1111;
    bm[&20] += 222;
    must(bm[&10] == 1111 and { bm[&20] == 2222 }, "bm int write");

    // BTreeMap<String, String>
    let mut bms: BTreeMap<String, String> = BTreeMap::new();
    BTreeMap::insert(&mut bms, String::from("k1"), String::from("v1"));
    BTreeMap::insert(&mut bms, String::from("k2"), String::from("v2"));
    let kb = String::from("k1");
    must(bms[&kb].as_str() == "v1", "bm String &key");
    must(bms[&"k2"].as_str() == "v2", "bm String &&str");
    must(bms["k2"].as_str() == "v2", "bm String &str");
    bms["k1"] = String::from("V1_UPDATED");
    must(bms["k1"].as_str() == "V1_UPDATED", "bm String replace");

    // Nested HashMap<String, Vec<i64>> with element & range slicing!
    let mut nested: HashMap<String, Vec<i64>> = HashMap::new();
    HashMap::insert(&mut nested, String::from("nums"), Vec::from_array([5i64, 10, 15, 20]));
    must(nested["nums"][1] == 10, "nested map vec elem");
    let ns = nested["nums"][1..3];
    must(ns.len() == 2 and { ns[0] == 10 } and { ns[1] == 15 }, "nested map vec slice");
    nested["nums"][0] = 55;
    let nm = &mut nested["nums"][2..4];
    nm[0] = 155;
    must(nested["nums"][0] == 55 and { nested["nums"][2] == 155 }, "nested map vec mut");

    // Custom IndexGet / IndexGetMut struct
    let mut g = Grid { data: Vec::from_array([1i64, 2, 3, 4]), cols: 2 };
    must(g[(0, 0)] == 1 and { g[(1, 1)] == 4 }, "custom IndexGet");
    g[(0, 1)] = 99;
    g[(1, 0)] += 10;
    must(g[(0, 1)] == 99 and { g[(1, 0)] == 13 }, "custom IndexGetMut");

    println("MAP_INDEXING_OK");
    0
}
EOF
run_all_backends "t3_map_indexing" "$WORK/t3_map_indexing.glorious" "MAP_INDEXING_OK"

echo "--- [4] Runtime panic checks (bounds, inverted range, overflow, UTF-8, missing map key) ---"
cat << 'EOF' > "$WORK/p1_vec_oob.glorious"
fn main() -> i64 { let xs = Vec::from_array([1i64, 2, 3]); let s = xs[0..4]; s.len() as i64 }
EOF
run_panic "p1_vec_oob" "$WORK/p1_vec_oob.glorious" "out of bounds"

cat << 'EOF' > "$WORK/p2_vec_inverted.glorious"
fn main() -> i64 { let xs = Vec::from_array([1i64, 2, 3, 4, 5]); let s = xs[4..2]; s.len() as i64 }
EOF
run_panic "p2_vec_inverted" "$WORK/p2_vec_inverted.glorious" "starts after it ends"

cat << 'EOF' > "$WORK/p3_vec_incl_oob.glorious"
fn main() -> i64 { let xs = Vec::from_array([1i64, 2, 3]); let s = xs[0..=3]; s.len() as i64 }
EOF
run_panic "p3_vec_incl_oob" "$WORK/p3_vec_incl_oob.glorious" "out of bounds"

cat << 'EOF' > "$WORK/p4_vec_incl_umax.glorious"
fn main() -> i64 { let xs = Vec::from_array([1i64, 2, 3]); let s = xs[0..=18446744073709551615usize]; s.len() as i64 }
EOF
run_panic "p4_vec_incl_umax" "$WORK/p4_vec_incl_umax.glorious" "out of bounds"

cat << 'EOF' > "$WORK/p5_str_utf8_mid.glorious"
fn main() -> i64 { let s = "héllo"; let sub = s[0..2]; sub.len() as i64 }
EOF
run_panic "p5_str_utf8_mid" "$WORK/p5_str_utf8_mid.glorious" "UTF-8 char boundary"

cat << 'EOF' > "$WORK/p6_str_utf8_incl_mid.glorious"
fn main() -> i64 { let s = String::from("🌍!"); let sub = s[0..=2]; sub.len() as i64 }
EOF
run_panic "p6_str_utf8_incl_mid" "$WORK/p6_str_utf8_incl_mid.glorious" "UTF-8 char boundary"

cat << 'EOF' > "$WORK/p7_str_oob.glorious"
fn main() -> i64 { let s = "abc"; let sub = s[0..10]; sub.len() as i64 }
EOF
run_panic "p7_str_oob" "$WORK/p7_str_oob.glorious" "out of bounds"

cat << 'EOF' > "$WORK/p8_hashmap_missing.glorious"
use std::hash::{HashMap};
fn main() -> i64 { let mut m: HashMap<i64, i64> = HashMap::new(); HashMap::insert(&mut m, 1, 10); m[&999] }
EOF
run_panic "p8_hashmap_missing" "$WORK/p8_hashmap_missing.glorious" "no entry found for key in HashMap"

cat << 'EOF' > "$WORK/p9_btreemap_missing.glorious"
use std::collections::{BTreeMap};
fn main() -> i64 { let mut m: BTreeMap<String, i64> = BTreeMap::new(); BTreeMap::insert(&mut m, String::from("a"), 1); m["missing"] }
EOF
run_panic "p9_btreemap_missing" "$WORK/p9_btreemap_missing.glorious" "no entry found for key in BTreeMap"

echo "--- [5] Compile-fail borrow-checker & type-safety soundness tests ---"
cat << 'EOF' > "$WORK/cf1_mut_while_slice_live.glorious"
fn main() -> i64 {
    let mut xs = Vec::from_array([1i64, 2, 3, 4]);
    let s = xs[1..4];
    xs.push(99);
    s[0]
}
EOF
run_compile_fail "cf1_mut_while_slice_live" "$WORK/cf1_mut_while_slice_live.glorious" "borrowed"

cat << 'EOF' > "$WORK/cf2_return_local_slice.glorious"
fn bad() -> &[i64] {
    let xs = Vec::from_array([1i64, 2, 3]);
    xs[0..2]
}
fn main() -> i64 { bad().len() as i64 }
EOF
run_compile_fail "cf2_return_local_slice" "$WORK/cf2_return_local_slice.glorious" ""

cat << 'EOF' > "$WORK/cf3_return_local_mut_slice.glorious"
fn bad() -> &mut [i64] {
    let mut xs = Vec::from_array([1i64, 2, 3]);
    &mut xs[0..2]
}
fn main() -> i64 { bad().len() as i64 }
EOF
run_compile_fail "cf3_return_local_mut_slice" "$WORK/cf3_return_local_mut_slice.glorious" ""

cat << 'EOF' > "$WORK/cf4_return_local_str_slice.glorious"
fn bad() -> &str {
    let s = String::from("hello");
    s[0..3]
}
fn main() -> i64 { bad().len() as i64 }
EOF
run_compile_fail "cf4_return_local_str_slice" "$WORK/cf4_return_local_str_slice.glorious" ""

cat << 'EOF' > "$WORK/cf5_mut_slice_imm_vec.glorious"
fn main() -> i64 {
    let imm_xs = Vec::from_array([1i64, 2, 3]);
    let sub = &mut imm_xs[0..2];
    sub[0] = 5;
    0
}
EOF
run_compile_fail "cf5_mut_slice_imm_vec" "$WORK/cf5_mut_slice_imm_vec.glorious" "not a mutable"

cat << 'EOF' > "$WORK/cf6_conflict_mut_slice_and_ref.glorious"
fn main() -> i64 {
    let mut xs = Vec::from_array([1i64, 2, 3, 4]);
    let sub = &mut xs[1..4];
    let r = &xs[0];
    sub[0] = 5;
    *r
}
EOF
run_compile_fail "cf6_conflict_mut_slice_and_ref" "$WORK/cf6_conflict_mut_slice_and_ref.glorious" ""

cat << 'EOF' > "$WORK/cf7_conflict_mut_slice_and_shared_slice.glorious"
fn main() -> i64 {
    let mut xs = Vec::from_array([1i64, 2, 3, 4]);
    let sub = &mut xs[1..4];
    let s2 = xs[0..2];
    sub[0] = 5;
    s2[0]
}
EOF
run_compile_fail "cf7_conflict_mut_slice_and_shared_slice" "$WORK/cf7_conflict_mut_slice_and_shared_slice.glorious" ""

cat << 'EOF' > "$WORK/cf8_mut_slice_of_imm_slice.glorious"
fn bad(s: &[i64]) -> i64 {
    let sub = &mut s[0..2];
    sub[0] = 5;
    0
}
fn main() -> i64 { 0 }
EOF
run_compile_fail "cf8_mut_slice_of_imm_slice" "$WORK/cf8_mut_slice_of_imm_slice.glorious" "immutable slice"

cat << 'EOF' > "$WORK/cf9_mut_slice_of_string.glorious"
fn main() -> i64 {
    let mut s = String::from("hello");
    let _sub = &mut s[0..2];
    0
}
EOF
run_compile_fail "cf9_mut_slice_of_string" "$WORK/cf9_mut_slice_of_string.glorious" "mutably slice a string"

cat << 'EOF' > "$WORK/cf10_direct_slice_assign.glorious"
fn main() -> i64 {
    let mut xs = Vec::from_array([1i64, 2, 3]);
    let ys = Vec::from_array([4i64, 5]);
    xs[0..2] = ys[0..2];
    0
}
EOF
run_compile_fail "cf10_direct_slice_assign" "$WORK/cf10_direct_slice_assign.glorious" "cannot assign directly to a slice"

cat << 'EOF' > "$WORK/cf11_mut_str_while_slice_live.glorious"
fn main() -> i64 {
    let mut s = String::from("hello");
    let sub = s[0..3];
    s.push_str(" world");
    sub.len() as i64
}
EOF
run_compile_fail "cf11_mut_str_while_slice_live" "$WORK/cf11_mut_str_while_slice_live.glorious" "borrowed"

cat << 'EOF' > "$WORK/cf12_move_vec_while_slice_live.glorious"
fn main() -> i64 {
    let xs = Vec::from_array([1i64, 2, 3]);
    let s = xs[0..2];
    let ys = xs;
    s[0] + ys[0]
}
EOF
run_compile_fail "cf12_move_vec_while_slice_live" "$WORK/cf12_move_vec_while_slice_live.glorious" ""

cat << 'EOF' > "$WORK/cf13_conflict_subslice_reborrow.glorious"
fn main() -> i64 {
    let mut xs = Vec::from_array([1i64, 2, 3, 4]);
    let sub = &mut xs[0..4];
    let sub2 = &mut sub[0..2];
    sub[3] = 9;
    sub2[0] = 5;
    0
}
EOF
run_compile_fail "cf13_conflict_subslice_reborrow" "$WORK/cf13_conflict_subslice_reborrow.glorious" ""

cat << 'EOF' > "$WORK/cf14_map_mut_while_ref_live.glorious"
use std::hash::{HashMap};
fn main() -> i64 {
    let mut m: HashMap<i64, i64> = HashMap::new();
    HashMap::insert(&mut m, 1, 10);
    let r = &m[&1];
    HashMap::insert(&mut m, 2, 20);
    *r
}
EOF
run_compile_fail "cf14_map_mut_while_ref_live" "$WORK/cf14_map_mut_while_ref_live.glorious" "borrowed"

cat << 'EOF' > "$WORK/cf15_map_return_local_ref.glorious"
use std::hash::{HashMap};
fn bad() -> &i64 {
    let mut m: HashMap<i64, i64> = HashMap::new();
    HashMap::insert(&mut m, 1, 10);
    &m[&1]
}
fn main() -> i64 { *bad() }
EOF
run_compile_fail "cf15_map_return_local_ref" "$WORK/cf15_map_return_local_ref.glorious" ""

cat << 'EOF' > "$WORK/cf16_map_imm_assign.glorious"
use std::hash::{HashMap};
fn main() -> i64 {
    let m: HashMap<i64, i64> = HashMap::new();
    m[&1] = 10;
    0
}
EOF
run_compile_fail "cf16_map_imm_assign" "$WORK/cf16_map_imm_assign.glorious" "not a mutable"

cat << 'EOF' > "$WORK/cf17_string_usize_index.glorious"
fn main() -> i64 {
    let s = String::from("hello");
    let _ = s[0];
    0
}
EOF
run_compile_fail "cf17_string_usize_index" "$WORK/cf17_string_usize_index.glorious" "does not implement"

echo "=== Summary: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
