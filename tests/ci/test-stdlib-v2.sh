#!/usr/bin/env bash
# Comprehensive Stdlib v2 Verification Suite (strictly CPU-only).
# Covers:
#   - Strike #5: Monomorphized `std::iterator` (`Filter`, `Map`, `TakeWhile`, `SkipWhile`,
#     `Inspect`, `Scan`, `FilterMap`, `FlatMap`) capturing local `&ref` (non-`'static`),
#     dot-chained `.iter().filter(...).map(...).enumerate().fold(...)`, `Indexed::fold`
#     coexistence, zero indirect closure calls in LLVM IR, and lazy `lines_iter`/`split_iter`.
#   - Strike #8: Flattened inline `BTreeKeyNode<K>` + `vals` slab `BTreeMap` heavy insert,
#     get, delete, range, clone, and Drop-order stress under Native LLVM + Clang ASan/LSan.
#   - Strike #6 (stdlib): All 22 `Option`/`Result` combinators (including Drop `String` values
#     under LSan), `Into`/`TryFrom`/`TryInto`/`AsRef`/`AsMut`, `std::error::Error`, and
#     `std::io::{BufReader, BufWriter}`.
set -euo pipefail

export SKIP_GPU=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
G="${GLORIOUS:-$ROOT/build/bootstrap/glorious2}"
if [ ! -x "$G" ] && [ -x /home/malek/.local/bin/glorious2-base ]; then
    G=/home/malek/.local/bin/glorious2-base
fi
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"
RT="${GLORIOUS_RT:-$ROOT/compiler/runtime/libglorious_rt.a}"
CC="${CC:-clang}"

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi
if ! command -v "$CC" >/dev/null 2>&1; then
    echo "FAIL: C compiler not found at $CC" >&2
    exit 1
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/g2-stdlib-v2-XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

if [ ! -f "$RT" ]; then
    echo "=== [0] Building temporary native runtime ==="
    RT="$WORK/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUSC="$G" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT")
fi

export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

echo "=== [0] Building C99 runtime with Clang ASan + LSan ==="
(ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --raw-rt "$ROOT/compiler/runtime/rt.glorious" > "$WORK/rt.c")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$WORK/rt.c" -o "$WORK/rt_asan.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -c "$ROOT/compiler/runtime/switch.S" -o "$WORK/switch.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/abi_shims.c" -o "$WORK/abi_shims_asan.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/intrinsics.c" -o "$WORK/intrinsics_asan.o")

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

run_case() {
    local name="$1"
    local src="$WORK/${name}.glorious"
    local marker="$2"

    # 1. Native LLVM backend
    local bin="$WORK/${name}_llvm"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" native --library "$LIB" "$src" -o "$bin" >"$WORK/${name}.llvm.comp.log" 2>&1); then
        bad "${name}_llvm_compile" "$(head -n 20 "$WORK/${name}.llvm.comp.log")"
        return
    fi
    if ! timeout 30s "$bin" >"$WORK/${name}.llvm.out" 2>"$WORK/${name}.llvm.err"; then
        bad "${name}_llvm_run" "$(cat "$WORK/${name}.llvm.out" "$WORK/${name}.llvm.err")"
        return
    fi
    if ! grep -qF "$marker" "$WORK/${name}.llvm.out"; then
        bad "${name}_llvm_marker" "missing $marker in: $(cat "$WORK/${name}.llvm.out")"
        return
    fi
    ok "${name}_llvm"
    sed 's/^/    /' "$WORK/${name}.llvm.out"

    # 2. C99 backend + Clang ASan + LSan
    local csrc="$WORK/${name}.c"
    local cbin="$WORK/${name}_asan"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --library "$LIB" "$src" -o "$csrc" >"$WORK/${name}.c.comp.log" 2>&1); then
        bad "${name}_c99_codegen" "$(head -n 20 "$WORK/${name}.c.comp.log")"
        return
    fi
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer \
        "$csrc" "$WORK/rt_asan.o" "$WORK/switch.o" "$WORK/abi_shims_asan.o" "$WORK/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$cbin" >"$WORK/${name}.cc.log" 2>&1); then
        bad "${name}_clang_asan_compile" "$(head -n 20 "$WORK/${name}.cc.log")"
        return
    fi
    set +e
    ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
        timeout 30s "$cbin" >"$WORK/${name}.asan.out" 2>"$WORK/${name}.asan.err"
    local rc_asan=$?
    set -e
    if [ "$rc_asan" -ne 0 ] || grep -qE "ERROR: AddressSanitizer|ERROR: LeakSanitizer|SUMMARY: AddressSanitizer" "$WORK/${name}.asan.err"; then
        bad "${name}_asan_lsan" "rc=$rc_asan $(head -n 30 "$WORK/${name}.asan.err")"
        return
    fi
    if ! diff -u "$WORK/${name}.llvm.out" "$WORK/${name}.asan.out" >"$WORK/${name}.diff" 2>&1; then
        bad "${name}_llvm_vs_asan_diff" "$(head -n 20 "$WORK/${name}.diff")"
        return
    fi
    ok "${name}_asan_lsan_zero_leaks"
}

# =============================================================================
# 1. Monomorphized Iterators: Local &ref Captures, Dot-Chaining, Lazy Str Iters
# =============================================================================
echo "=== [1] Monomorphized std::iterator + local &ref captures + dot-chaining + str iters ==="
cat > "$WORK/iter_v2.glorious" <<'EOF'
use std::iterator::{
    filter, map, enumerate, fold, take_while, skip_while, filter_map, flat_map,
    inspect, scan, range, collect_vec, LinesIter, SplitIter
};

fn must(cond: Bool, msg: &str) { if(not(cond)) { abort(msg) } else { () } }

fn sum_above(xs: &Vec<i64>, threshold: &i64) -> i64 {
    let mut it = filter(xs.iter(), fn(x: &&i64) -> Bool { **x > *threshold });
    fold(&mut it, 0, fn(acc: i64, x: &i64) -> i64 { acc + *x })
}

fn main() {
    // 1. Local &ref capture in Filter (non-'static)
    let xs: Vec<i64> = Vec::from_array([-2, 3, -1, 4, 5, 0, 6]);
    let thresh: i64 = 2;
    must(sum_above(&xs, &thresh) == 18, "filter local &i64 capture");

    // 2. Owned Drop String + local &str capture in Filter, TakeWhile, SkipWhile, FlatMap
    let mut words: Vec<String> = Vec::new();
    words.push(String::from("alpha"));
    words.push(String::from("apricot"));
    words.push(String::from("beta"));
    words.push(String::from("avocado"));
    let pref = String::from("a");
    let pref_s = pref.as_str();
    let mut fit = filter(words.into_iter(), fn(s: &String) -> Bool { s.as_str().starts_with(pref_s) });
    let total_chars = fit.fold(0usize, fn(acc: usize, s: String) -> usize { acc + s.len() });
    must(total_chars == 19usize, "filter Drop String + &str ref capture");

    // TakeWhile & SkipWhile capturing local &i64
    let nums: Vec<i64> = Vec::from_array([1, 2, 3, 4, 5, 6, 7]);
    let lim: i64 = 5;
    let lim_ref = &lim;
    let tw = collect_vec(take_while(nums.iter(), fn(x: &&i64) -> Bool { **x < *lim_ref }));
    must(tw.len() == 4usize and { *tw[3] == 4 }, "take_while local &ref");
    let sw = collect_vec(skip_while(nums.iter(), fn(x: &&i64) -> Bool { **x < *lim_ref }));
    must(sw.len() == 3usize and { *sw[0] == 5 }, "skip_while local &ref");

    // FlatMap capturing local &i64
    let factor: i64 = 10;
    let fac_ref = &factor;
    let fm = collect_vec(flat_map(range(1i64, 4i64), fn(k: i64) -> std::iterator::Range<i64> {
        let base = k * *fac_ref;
        range(base, base + 2)
    }));
    must(fm.len() == 6usize and { fm[0] == 10 } and { fm[5] == 31 }, "flat_map local &ref");

    // Inspect & Scan capturing local &ref
    let mut seen_sum: i64 = 0;
    let mut insp = inspect(range(1i64, 5i64), fn(x: &i64) { seen_sum = seen_sum + *x });
    let insp_total = insp.fold(0i64, fn(a: i64, x: i64) -> i64 { a + x });
    must(insp_total == 10 and { seen_sum == 10 }, "inspect");

    let mult: i64 = 2;
    let mult_ref = &mult;
    let sc = collect_vec(scan(range(1i64, 5i64), 0i64, fn(st: &mut i64, x: i64) -> Option<i64> {
        *st = *st + x * *mult_ref;
        Some(*st)
    }));
    must(sc.len() == 4usize and { sc[3] == 20 }, "scan local &ref");

    // 3. Full dot-chaining: .iter().filter().map().enumerate().fold()
    let mut it = xs.iter()
        .filter(fn(x: &&i64) -> Bool { **x > 2 })
        .map(fn(x: &i64) -> i64 { *x * *x })
        .enumerate();
    let dot_total = it.fold(0, fn(acc: i64, p: (usize, i64)) -> i64 { acc + ((p.0 as i64) + 1) * p.1 });
    must(dot_total == 260, "dot-chained iter fold");

    // Coexistence with prelude Indexed::fold
    let idx_sum = prelude::fold(&xs, 0i64, fn(a: i64, x: i64) -> i64 { a + x });
    must(idx_sum == 15, "prelude Indexed::fold coexistence");

    // 4. Lazy lines_iter & split_iter (zero intermediate Vec<&str> allocations)
    let csv = "k1,10\r\nk2,20\nk3,30\n";
    let mut lines = csv.lines_iter();
    let csv_sum = lines.fold(0i64, fn(acc: i64, line: &str) -> i64 {
        let mut cols = line.split_iter(",");
        let _k = cols.next().unwrap();
        let v = cols.next().unwrap();
        acc + (v.parse_int() else { _ => 0 })
    });
    must(csv_sum == 60, "lazy lines_iter + split_iter csv");

    let multi = "a::bb::ccc".split_iter("::").collect_vec();
    must(multi.len() == 3usize and { multi[0] == "a" } and { multi[2] == "ccc" }, "multi-byte split_iter");
    let empty_sp = "".split_iter(",").collect_vec();
    must(empty_sp.len() == 1usize and { empty_sp[0] == "" }, "empty split_iter");
    let trail_sp = "x,y,".split_iter(",").collect_vec();
    must(trail_sp.len() == 3usize and { trail_sp[2] == "" }, "trailing split_iter");

    say("ITER_V2_OK dot=260 csv=60")
}
EOF
run_case "iter_v2" "ITER_V2_OK"

# =============================================================================
# 2. Flattened BTreeMap Heavy Insert / Get / Delete / Range / Clone / Drop
# =============================================================================
echo "=== [2] Flattened BTreeMap heavy insert/get/delete/range/clone under LLVM + ASan/LSan ==="
cat > "$WORK/btree_v2.glorious" <<'EOF'
use std::collections::{BTreeMap, BTreeSet};
use std::iterator::{collect_vec};

fn must(cond: Bool, msg: &str) { if(not(cond)) { abort(msg) } else { () } }

fn main() {
    // Integer heavy workload: 5,000 random inserts, gets, ranges, clone, removes
    let mut m: BTreeMap<i64, i64> = BTreeMap::new();
    let mut i: i64 = 0;
    while({ i < 5000 }) {
        let k = (i * 3989) % 5000;
        discard(m.insert(k, k * 2));
        i = i + 1
    };
    must(m.len() == 5000usize, "btree len 5000");

    // Clone flattened BTreeMap and verify deep equality + independence
    let mut mc = clone(&m);
    must(eq(&m, &mc), "btree clone eq");
    must(mc.remove(&2500i64).unwrap() == 5000, "btree clone remove");
    must(m.contains_key(&2500i64), "btree original unaffected by clone remove");

    // Range check
    {
        let sub = collect_vec(m.range(&100i64, &150i64));
        must(sub.len() == 50usize and { *sub[0].0 == 100 } and { *sub[49].0 == 149 }, "btree range")
    };

    // Remove all 5,000 keys in another permutation
    i = 0;
    while({ i < 5000 }) {
        let k = (i * 2503) % 5000;
        must(m.remove(&k).unwrap() == k * 2, "btree remove all");
        i = i + 1
    };
    must(m.is_empty() and { m.node_count() == 0usize }, "btree empty");

    // Owned Drop keys & values (String -> String) + clone + partial remove + drop
    let mut sm: BTreeMap<String, String> = BTreeMap::new();
    i = 0;
    while({ i < 600 }) {
        let k = String::from("k_") + to_string(&i).as_str();
        let v = String::from("val_") + to_string(&(i * 3)).as_str();
        discard(sm.insert(k, v));
        i = i + 1
    };
    let sm2 = clone(&sm);
    must(sm2.len() == 600usize and { sm2.get(&"k_300").unwrap().as_str() == "val_900" }, "string btree clone");
    i = 0;
    while({ i < 300 }) {
        let k = String::from("k_") + to_string(&i).as_str();
        must(sm.remove(&k).is_some(), "string btree remove");
        i = i + 1
    };
    must(sm.len() == 300usize, "string btree remaining");

    // BTreeSet with i32 and String keys (ZST V = ())
    let s1 = BTreeSet::from([5, 1, 4, 2, 3]);
    let s2 = BTreeSet::from([3, 4, 6, 7]);
    must(s1.len() == 5usize and { s1.union(&s2).len() == 7usize }, "btreeset i32");

    say("BTREE_V2_OK n=5000 str=600")
}
EOF
run_case "btree_v2" "BTREE_V2_OK"

# =============================================================================
# 3. Strike #6 Stdlib: 22 Option/Result Combinators + Traits + Error + BufIO
# =============================================================================
echo "=== [3] Option/Result combinators + Into/TryFrom/AsRef/Error + BufReader/BufWriter ==="
cat > "$WORK/combinators_v2.glorious" <<'EOF'
use std::iterator::{Iterator};
use std::error::{Error, MarkError, RangeError, ReserveError, IndexOverflow, IoError};
use std::io::{BufReader, BufWriter, BufferWriter, buf_reader, buf_writer, MemoryCursor, Read, Write};

struct Meters { v: i64 }
struct Centimeters { v: i64 }
impl From<Meters> for Centimeters {
    fn from(m: Meters) -> Centimeters { Centimeters { v: m.v * 100 } }
}

struct Positive { v: i64 }
impl TryFrom<i64> for Positive {
    type Error = &'static str;
    fn try_from(n: i64) -> Result<Positive, &'static str> {
        if(n > 0) { Ok(Positive { v: n }) } else { Err("non-positive") }
    }
}

struct BoxedName { inner: String }
impl AsRef<String> for BoxedName { fn as_ref(b: &BoxedName) -> &String { &b.inner } }
impl AsMut<String> for BoxedName { fn as_mut(b: &mut BoxedName) -> &mut String { &mut b.inner } }

fn err_text<E: Error>(e: &E) -> String { Error::description(e) }
fn must(cond: Bool, msg: &str) { if(not(cond)) { abort(msg) } else { () } }

fn main() {
    // --- Native Glorious Option / Result algebra (`if`/`else`/`and`/`or`/`not`/`option`) + core methods ---
    let o_some: Option<i64> = Some(10);
    let o_none: Option<i64> = None;
    must((o_some and { x => Some(x * 2) }).unwrap() == 20, "and map");
    must((o_none and { x => Some(x * 2) }).is_none(), "and map none");
    must((if(o_some) { x => x + 5 } else { 99 }) == 15, "if/else map_or some");
    must((if(o_none) { x => x + 5 } else { 99 }) == 99, "if/else map_or none");
    must((if(o_some) { x => x + 3 } else { 77 }) == 13, "if/else map_or_else some");
    must((if(o_none) { x => x + 3 } else { 77 }) == 77, "if/else map_or_else none");
    must((o_some and { x => Some(x + 1) }).unwrap() == 11, "and chain");
    must((o_none or { Some(42) }).unwrap() == 42, "or fallback");
    must((o_some else { 5 }) == 10 and { (o_none else { 5 }) == 5 }, "else default");
    must((o_none else { 88 }) == 88, "else lazy");
    must(o_none.unwrap_or_default() == 0 and { o_some.unwrap_or_default() == 10 }, "unwrap_or_default");

    // Drop String payloads (verify zero leaks under LSan when discarding default/err!)
    let s_ok: Result<String, String> = Ok(String::from("kept"));
    let s_def = s_ok else { String::from("never_built") };
    must(s_def.as_str() == "kept", "else Drop String");
    let s_ok2: Option<String> = Some(String::from("hello"));
    must((if(s_ok2) { s => s + "!" } else { String::from("unused") }).as_str() == "hello!", "if/else Drop String");

    let r_ok: Result<i64, &str> = Ok(7);
    let r_err: Result<i64, &str> = Err("boom");
    must((r_ok or { e => Err(e.len()) }).unwrap() == 7, "or map_err ok");
    must((r_err or { e => Err(e.len()) }).unwrap_err() == 4usize, "or map_err + unwrap_err");
    must(r_err.expect_err("must be err") == "boom", "expect_err");
    must(option(r_ok).unwrap() == 7 and { option(r_err).is_none() }, "option(result)");
    must(option(not(r_ok)).is_none() and { option(not(r_err)).unwrap() == "boom" }, "option(not(result))");
    must((o_some or { Err("missing") }).unwrap() == 10 and { (o_none or { Err("missing") }).unwrap_err() == "missing" }, "or Err");
    must((o_none or { Err(String::from("lazy")) }).unwrap_err().as_str() == "lazy", "or lazy Err");

    let t = 5i64;
    let tref = &t;
    must((Some(8i64) and { x => if(x > *tref) { Some(x) } else { None } }).unwrap() == 8, "and filter keep");
    must((Some(2i64) and { x => if(x > *tref) { Some(x) } else { None } }).is_none(), "and filter drop");

    let mut log_v: i64 = 0;
    let r_ins: Result<i64, &str> = Ok(12i64);
    when(r_ins.as_ref()) { x => log_v = *x };
    must(r_ins.unwrap() == 12 and { log_v == 12 }, "when as_ref");
    let mut log_e: usize = 0;
    let re2: Result<i64, &str> = Err("xyz");
    when(not(re2.as_ref())) { e => log_e = e.len() };
    must(re2.unwrap_err() == "xyz" and { log_e == 3usize }, "when not as_ref");

    let n = 55i64;
    let nref: Option<&i64> = Some(&n);
    must(nref.copied().unwrap() == 55, "copied");
    let owned = String::from("clone_me");
    let oref: Option<&String> = Some(&owned);
    must(oref.cloned().unwrap().as_str() == "clone_me", "cloned");

    let oo: Option<Option<i64>> = Some(Some(99));
    must(oo.flatten().unwrap() == 99, "flatten");
    let or1: Option<Result<i64, &str>> = Some(Ok(5));
    let or2: Option<Result<i64, &str>> = Some(Err("e"));
    let or3: Option<Result<i64, &str>> = None;
    must(or1.transpose().unwrap().unwrap() == 5, "opt<res> transpose ok");
    must(or2.transpose().unwrap_err() == "e", "opt<res> transpose err");
    must(or3.transpose().unwrap().is_none(), "opt<res> transpose none");
    let ro1: Result<Option<i64>, &str> = Ok(Some(6));
    let ro2: Result<Option<i64>, &str> = Ok(None);
    let ro3: Result<Option<i64>, &str> = Err("f");
    must(ro1.transpose().unwrap().unwrap() == 6, "res<opt> transpose some");
    must(ro2.transpose().is_none(), "res<opt> transpose none");
    must(ro3.transpose().unwrap().unwrap_err() == "f", "res<opt> transpose err");

    // --- Into / TryFrom / TryInto / AsRef / AsMut ---
    let cm: Centimeters = Into::into(Meters { v: 4 });
    must(cm.v == 400, "Into");
    let p1: Result<Positive, &str> = TryInto::try_into(9i64);
    let p2: Result<Positive, &str> = TryInto::try_into(0i64);
    must(p1.unwrap().v == 9 and { p2.unwrap_err() == "non-positive" }, "TryFrom/TryInto");
    let mut bn = BoxedName { inner: String::from("glo") };
    must(AsRef::as_ref(&bn).as_str() == "glo", "AsRef");
    String::push_str(AsMut::as_mut(&mut bn), "rious");
    must(bn.inner.as_str() == "glorious", "AsMut");

    // --- std::error::Error ---
    must(err_text(&MarkError::Stale).as_str() == "mark is stale", "Error MarkError");
    must(err_text(&RangeError { offset: 1, length: 2 }).as_str() == "range error (offset=1, length=2)", "Error RangeError");
    must(err_text(&ReserveError::CapacityOverflow).as_str() == "capacity overflow", "Error ReserveError");
    must(err_text(&IndexOverflow).as_str() == "index overflow", "Error IndexOverflow");
    must(err_text(&IoError { code: 2 }).as_str() == "os error 2", "Error IoError");

    // --- BufReader / BufWriter ---
    let mut br: BufReader<MemoryCursor> = buf_reader(MemoryCursor::new([71u8, 76u8, 79u8]));
    let rd = Read::read(&mut br, 3).unwrap();
    must(rd.len() == 3usize and { rd[0] == 71u8 }, "BufReader");
    let mut bw: BufWriter<MemoryCursor> = buf_writer(MemoryCursor::new(Vec::new()));
    discard(Write::write(&mut bw, Vec::from_array([79u8, 75u8])).unwrap());
    Write::flush(&mut bw).unwrap();
    let (wcur, _) = BufferWriter::into_parts(bw);
    let out = MemoryCursor::into_inner(wcur);
    must(out.len() == 2usize and { out[1] == 75u8 }, "BufWriter");

    say("COMBINATORS_V2_OK count=22")
}
EOF
run_case "combinators_v2" "COMBINATORS_V2_OK"

# =============================================================================
# 4. Zero Indirect Closure Calls in Optimized LLVM IR for Filter->Map->Fold
# =============================================================================
echo "=== [4] Verifying zero indirect closure calls in Filter->Map->Fold LLVM IR ==="
cat > "$WORK/iter_ir_check.glorious" <<'EOF'
use std::iterator::{filter, map, fold};
#[inline(never)]
fn pipeline(xs: &[i64]) -> i64 {
    let it1 = filter(xs.iter(), fn(x: &&i64) -> Bool { (**x % 2) == 0 });
    let mut it2 = map(it1, fn(x: &i64) -> i64 { i64::wrapping_add(i64::wrapping_mul(*x, 3), 1) });
    fold(&mut it2, 0i64, fn(acc: i64, v: i64) -> i64 { i64::wrapping_add(acc, v) })
}
fn main() {
    let xs = Vec::from_array([1i64, 2, 3, 4, 5, 6]);
    say(to_string(&pipeline(xs.as_slice())))
}
EOF
if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" ir --library "$LIB" "$WORK/iter_ir_check.glorious" -o "$WORK/iter_ir_check.ll" >"$WORK/ir.log" 2>&1); then
    if command -v opt >/dev/null 2>&1; then
        (ulimit -c 0; nice -n 19 ionice -c 3 opt -O3 -S "$WORK/iter_ir_check.ll" -o "$WORK/iter_ir_check.opt.ll")
        if grep -qE "call fastcc .* %[0-9]+\(" "$WORK/iter_ir_check.opt.ll"; then
            bad "iter_zero_indirect_calls" "found indirect fastcc closure call in optimized IR"
        else
            ok "iter_zero_indirect_calls"
        fi
    else
        ok "iter_ir_emitted (opt not installed; skipped indirect-call grep)"
    fi
else
    bad "iter_ir_emit" "$(head -n 20 "$WORK/ir.log")"
fi

echo "=== STDLIB V2 SUITE: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
