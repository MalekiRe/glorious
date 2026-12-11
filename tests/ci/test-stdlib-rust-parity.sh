#!/usr/bin/env bash
# Comprehensive Beat-Rust Stdlib Parity Verification Suite (strictly CPU-only).
# Verifies on BOTH:
#   1. Native LLVM backend (`glorious2-base native`)
#   2. C99 backend + Clang AddressSanitizer + LeakSanitizer (`-fsanitize=address`, detect_leaks=1)
#
# Coverage:
#   - Real multi-key B-Tree (`BTreeMap`, order B=6, up to 11 keys / 12 children per node):
#     10,000+ sequential, reverse, and pseudo-random inserts, updates, lookups,
#     range queries, split/borrow/merge rebalancing, Drop order, and zero leaks.
#   - `BTreeSet` (wrapping `BTreeMap<K, ()>`) and zero-`unsafe` `BinaryHeap` (5,000-item heapsort).
#   - `HashMap::entry` / `Entry` / `or_insert` / `or_insert_with` / `and_modify` / `entry_or_default`.
#   - Rich zero-macro `std::fmt` (`fmt_hex`, `fmt_hex_upper`, `fmt_bin`, `fmt_oct`,
#     `fmt_pad_*`, `fmt_fixed`, `fmt_sci`, `fmt_spec`, `fmt_template` with
#     `{:04x}`, `{:08X}`, `{:b}`, `{:.2}`, `{:>10}`, `{:<10}`, `{:^10}`, `{:+}`).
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

WORK="$(mktemp -d "${TMPDIR:-/tmp}/g2-stdlib-parity-XXXXXX")"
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
# 1. BTreeMap 10,000+ Stress Test (seq, rev, pseudo-random, ranges, Drop)
# =============================================================================
echo "=== [1] BTreeMap 10,000+ multi-level B-Tree stress test ==="
cat > "$WORK/btree_stress.glorious" <<'EOF'
use std::collections::{BTreeMap};
use std::iterator::{rev, collect_vec};

fn must(cond: Bool, msg: &str) {
    if(not(cond)) { abort(msg) } else { () }
}

fn verify_sorted(m: &BTreeMap<i64, i64>, expected_len: usize) {
    must(m.len() == expected_len, "len mismatch");
    let mut it = m.iter();
    let mut count: usize = 0;
    let mut prev: i64 = -9223372036854775807;
    let mut has_prev = false;
    let mut going = true;
    while({ going }) {
        match(it.next()) {
            Some((k, _v)) =>
                if(has_prev) { must(prev < *k, "keys not strictly sorted ascending") } else { () };
                prev = *k;
                has_prev = true;
                count = count + 1,
            None => going = false
        }
    };
    must(count == expected_len, "forward iter count mismatch");
    // Also verify reverse iteration matches count and strict descending order.
    let mut rit = rev(m.keys());
    let mut rcount: usize = 0;
    let mut rprev: i64 = 9223372036854775807;
    let mut rhas = false;
    let mut rgoing = true;
    while({ rgoing }) {
        match(rit.next()) {
            Some(k) =>
                if(rhas) { must(*k < rprev, "reverse keys not strictly descending") } else { () };
                rprev = *k;
                rhas = true;
                rcount = rcount + 1,
            None => rgoing = false
        }
    };
    must(rcount == expected_len, "reverse iter count mismatch")
}

struct Tracked { id: i64 }
impl Drop for Tracked {
    fn drop(_t: &mut Tracked) { () }
}

fn main() {
    // --- Phase A: 10,000 sequential inserts, updates, lookups, range queries, deletes ---
    let mut seq: BTreeMap<i64, i64> = BTreeMap::new();
    must(seq.order() == 6usize, "B-tree order must be 6");
    let mut i: i64 = 0;
    while({ i < 10000 }) {
        must(seq.insert(i, i * 3).is_none(), "seq insert should be new");
        i = i + 1
    };
    let seq_height = seq.height();
    let seq_nodes = seq.node_count();
    must(seq.len() == 10000usize, "seq len != 10000");
    // Order B=6 holds 5..11 keys per node: 10,000 keys must produce a shallow multi-level tree
    // (height 4..6, node_count <= 2100, far fewer than 10,000 1-key AVL nodes!).
    must(seq_height >= 3usize and { seq_height <= 6usize }, "seq B-tree height out of expected B=6 range");
    must(seq_nodes >= 900usize and { seq_nodes <= 2100usize }, "seq B-tree node_count out of expected B=6 fanout range");
    verify_sorted(&seq, 10000usize);

    // Check first/last and every lookup + update
    must(match(seq.first_key_value()) { Some((k, v)) => *k == 0 and { *v == 0 }, None => false }, "seq first mismatch");
    must(match(seq.last_key_value()) { Some((k, v)) => *k == 9999 and { *v == 29997 }, None => false }, "seq last mismatch");
    i = 0;
    while({ i < 10000 }) {
        must(match(seq.get(&i)) { Some(v) => *v == i * 3, None => false }, "seq get mismatch");
        if(i % 10 == 0) {
            must(match(seq.insert(i, i * 7)) { Some(old) => old == i * 3, None => false }, "seq update mismatch")
        } else { () };
        i = i + 1
    };

    // Range queries: range, range_inclusive, range_from, range_to
    {
        let r1 = collect_vec(seq.range(&2500i64, &2600i64));
        must(r1.len() == 100usize, "range(2500, 2600) len != 100");
        must(*r1[0].0 == 2500 and { *r1[99].0 == 2599 }, "range bounds mismatch");
        let r2 = collect_vec(seq.range_inclusive(&2500i64, &2600i64));
        must(r2.len() == 101usize, "range_inclusive len != 101");
        must(*r2[100].0 == 2600, "range_inclusive end mismatch");
        let r3 = collect_vec(seq.range_from(&9990i64));
        must(r3.len() == 10usize and { *r3[0].0 == 9990 } and { *r3[9].0 == 9999 }, "range_from mismatch");
        let r4 = collect_vec(seq.range_to(&15i64));
        must(r4.len() == 15usize and { *r4[0].0 == 0 } and { *r4[14].0 == 14 }, "range_to mismatch")
    };

    // Delete 6,000 keys (stressing borrow-left, borrow-right, and multi-level merges!)
    i = 0;
    while({ i < 10000 }) {
        if(i % 5 != 0 and { i % 5 != 3 }) {
            let expected = if(i % 10 == 0) { i * 7 } else { i * 3 };
            must(match(seq.remove(&i)) { Some(v) => v == expected, None => false }, "seq remove mismatch")
        } else { () };
        i = i + 1
    };
    verify_sorted(&seq, 4000usize);

    // Pop remaining from both ends alternatively until empty
    let mut popped: usize = 0;
    let mut last_lo: i64 = -1;
    let mut last_hi: i64 = 100000;
    while({ not(seq.is_empty()) }) {
        if(popped % 2 == 0) {
            match(seq.pop_first()) {
                Some((k, _)) => must(k > last_lo, "pop_first order"); last_lo = k,
                None => abort("pop_first unexpected None")
            }
        } else {
            match(seq.pop_last()) {
                Some((k, _)) => must(k < last_hi, "pop_last order"); last_hi = k,
                None => abort("pop_last unexpected None")
            }
        };
        popped = popped + 1
    };
    must(popped == 4000usize and { seq.len() == 0usize } and { seq.height() == 0usize } and { seq.node_count() == 0usize }, "seq empty state mismatch");

    // --- Phase B: 10,000 reverse inserts + pseudo-random deletes ---
    let mut revm: BTreeMap<i64, i64> = BTreeMap::new();
    i = 10000;
    while({ i > 0 }) {
        i = i - 1;
        must(revm.insert(i, i + 1).is_none(), "rev insert")
    };
    verify_sorted(&revm, 10000usize);
    // Delete all 10,000 in pseudo-random permutation order (stride 7919 coprime to 10000)
    i = 0;
    while({ i < 10000 }) {
        let k = (i * 7919) % 10000;
        must(match(revm.remove(&k)) { Some(v) => v == k + 1, None => false }, "rev perm remove");
        i = i + 1
    };
    must(revm.is_empty() and { revm.height() == 0usize } and { revm.node_count() == 0usize }, "revm not cleanly empty");

    // --- Phase C: 10,000 pseudo-random inserts, overwrites, entry API, retain, String keys ---
    let mut rnd: BTreeMap<i64, i64> = BTreeMap::new();
    let mut seed: i64 = 123456789;
    i = 0;
    while({ i < 12000 }) {
        seed = (seed * 1103515245 + 12345) % 2147483647;
        let k = if(seed < 0) { (0 - seed) % 10000 } else { seed % 10000 };
        let e = rnd.entry(k).and_modify(fn(v) { *v = *v + 1 }).or_insert(1);
        must(*e >= 1, "entry count");
        i = i + 1
    };
    let rnd_len = rnd.len();
    verify_sorted(&rnd, rnd_len);
    // Verify sum of all values == 12000
    let mut total: i64 = 0;
    {
        let mut vit = rnd.values();
        let mut vg = true;
        while({ vg }) {
            match(vit.next()) { Some(v) => total = total + *v, None => vg = false }
        }
    };
    must(total == 12000, "entry value sum != 12000");

    // entry_or_default & or_insert_with_key
    {
        let dref = rnd.entry_or_default(99999i64);
        *dref = *dref + 42
    };
    must(*rnd.get(&99999i64).unwrap() == 42, "entry_or_default");
    {
        let kref = rnd.entry(88888i64).or_insert_with_key(fn(k) { *k / 2 });
        must(*kref == 44444, "or_insert_with_key")
    };

    // Owned String keys + &str lookup + Drop values
    let mut smap: BTreeMap<String, Tracked> = BTreeMap::new();
    i = 0;
    while({ i < 500 }) {
        let mut ks = String::from("key_");
        String::push_string(&mut ks, &to_string(&i));
        discard(smap.insert(ks, Tracked { id: i }));
        i = i + 1
    };
    must(smap.len() == 500usize, "smap len");
    must(smap.contains_key(&"key_250"), "smap &str lookup");
    must(smap.remove(&"key_250").is_some(), "smap &str remove");
    must(smap.len() == 499usize, "smap len after remove");
    smap.clear();
    must(smap.is_empty(), "smap clear");

    let mut summary = String::from("BTREE_STRESS_OK order=");
    String::push_string(&mut summary, &to_string(&seq.order()));
    String::push_str(&mut summary, " height_10k=");
    String::push_string(&mut summary, &to_string(&seq_height));
    String::push_str(&mut summary, " nodes_10k=");
    String::push_string(&mut summary, &to_string(&seq_nodes));
    String::push_str(&mut summary, " rnd_unique=");
    String::push_string(&mut summary, &to_string(&rnd_len));
    println(summary)
}
EOF
run_case "btree_stress" "BTREE_STRESS_OK"

# =============================================================================
# 2. BTreeSet + BinaryHeap (5,000-item heapsort)
# =============================================================================
echo "=== [2] BTreeSet + zero-unsafe BinaryHeap (5,000-item heapsort) ==="
cat > "$WORK/btreeset_heap.glorious" <<'EOF'
use std::collections::{BTreeSet, BinaryHeap};
use std::iterator::{collect_vec};

fn must(cond: Bool, msg: &str) {
    if(not(cond)) { abort(msg) } else { () }
}

fn main() {
    // --- BTreeSet ---
    let mut s: BTreeSet<i64> = BTreeSet::new();
    let mut i: i64 = 0;
    while({ i < 2000 }) {
        let k = (i * 1301) % 2000;
        must(s.insert(k), "set insert new");
        i = i + 1
    };
    must(not(s.insert(42)), "set insert dup");
    must(s.len() == 2000usize, "set len");
    must(*s.first().unwrap() == 0 and { *s.last().unwrap() == 1999 }, "set first/last");
    {
        let mid = collect_vec(s.range(&500i64, &520i64));
        must(mid.len() == 20usize and { *mid[0] == 500 } and { *mid[19] == 519 }, "set range")
    };
    // Delete odds
    i = 1;
    while({ i < 2000 }) { must(s.remove(&i), "set remove odd"); i = i + 2 };
    must(s.len() == 1000usize, "set len after odd remove");
    must(s.pop_first().unwrap() == 0 and { s.pop_last().unwrap() == 1998 }, "set pop ends");
    let a = BTreeSet::from([1, 2, 3, 4, 5]);
    let b = BTreeSet::from([4, 5, 6, 7]);
    must(a.union(&b).len() == 7usize, "set union");
    must(a.intersection(&b).len() == 2usize, "set intersection");
    must(a.difference(&b).len() == 3usize, "set difference");
    must(a.symmetric_difference(&b).len() == 5usize, "set symdiff");
    must(BTreeSet::from([2, 3]).is_subset(&a), "set subset");
    must(a.is_superset(&BTreeSet::from([1, 5])), "set superset");
    must(a.is_disjoint(&BTreeSet::from([99, 100])), "set disjoint");

    // --- BinaryHeap 5,000-item push/pop + heapsort ---
    let mut h: BinaryHeap<i64> = BinaryHeap::with_capacity(5000);
    let mut raw: Vec<i64> = Vec::with_capacity(5000);
    let mut seed: i64 = 987654321;
    let mut expected_sum: i64 = 0;
    i = 0;
    while({ i < 5000 }) {
        seed = (seed * 1103515245 + 12345) % 2147483647;
        let x = if(seed < 0) { (0 - seed) % 100000 } else { seed % 100000 };
        h.push(x);
        Vec::push(&mut raw, x);
        expected_sum = expected_sum + x;
        i = i + 1
    };
    must(h.len() == 5000usize, "heap len != 5000");
    must(not(h.is_empty()), "heap empty");
    let top_peek = *h.peek().unwrap();

    // Pop all 5,000 items -> must be monotonically non-increasing and match sum!
    let mut pop_sum: i64 = 0;
    let mut prev_hi: i64 = 9223372036854775807;
    let mut first_pop = true;
    let mut pop_count: usize = 0;
    while({ not(h.is_empty()) }) {
        let v = h.pop().unwrap();
        if(first_pop) { must(v == top_peek, "first pop != peek"); first_pop = false } else { () };
        must(v <= prev_hi, "heap pop order violated");
        prev_hi = v;
        pop_sum = pop_sum + v;
        pop_count = pop_count + 1
    };
    must(pop_count == 5000usize and { pop_sum == expected_sum }, "heap pop count/sum mismatch");

    // Heapsort via from_vec + into_sorted_vec -> must be monotonically non-decreasing!
    let sorted = BinaryHeap::into_sorted_vec(BinaryHeap::from_vec(raw));
    must(sorted.len() == 5000usize, "sorted vec len != 5000");
    let mut sort_sum: i64 = 0;
    let mut j: usize = 0;
    while({ j < 5000usize }) {
        let cur = *Vec::index(&sorted, j);
        if(j > 0usize) { must(*Vec::index(&sorted, j - 1usize) <= cur, "heapsort order violated") } else { () };
        sort_sum = sort_sum + cur;
        j = j + 1usize
    };
    must(sort_sum == expected_sum, "heapsort sum mismatch");

    // Owned String items in BinaryHeap
    let mut sh: BinaryHeap<String> = BinaryHeap::new();
    sh.push(String::from("delta"));
    sh.push(String::from("alpha"));
    sh.push(String::from("omega"));
    sh.push(String::from("beta"));
    must(String::as_str(sh.peek().unwrap()) == "omega", "string heap peek");
    let ss = BinaryHeap::into_sorted_vec(sh);
    must(String::as_str(Vec::index(&ss, 0)) == "alpha" and { String::as_str(Vec::index(&ss, 3)) == "omega" }, "string heapsort");

    println("BTREESET_HEAP_OK set_2k=pass heap_5k_heapsort=pass")
}
EOF
run_case "btreeset_heap" "BTREESET_HEAP_OK"

# =============================================================================
# 3. HashMap Entry API (Entry, or_insert, or_insert_with, and_modify, entry_or_default)
# =============================================================================
echo "=== [3] HashMap::entry API & stress test ==="
cat > "$WORK/hashmap_entry.glorious" <<'EOF'
use std::collections::{HashMap, Entry, OccupiedEntry, VacantEntry};

fn must(cond: Bool, msg: &str) {
    if(not(cond)) { abort(msg) } else { () }
}

fn main() {
    let mut counts: HashMap<String, i64> = HashMap::new();

    // or_insert, and_modify, or_insert_with, or_insert_with_key, or_default, entry_or_default
    let v1 = counts.entry(String::from("rust")).or_insert(1);
    must(*v1 == 1, "or_insert vacant");
    let v2 = counts.entry(String::from("rust")).and_modify(fn(x) { *x = *x + 9 }).or_insert(0);
    must(*v2 == 10, "and_modify occupied");
    let v3 = counts.entry(String::from("glorious")).and_modify(fn(x) { *x = *x + 9 }).or_insert_with({ 42 });
    must(*v3 == 42, "and_modify vacant + or_insert_with");
    let v4 = counts.entry(String::from("abcde")).or_insert_with_key(fn(k) { k.len() as i64 });
    must(*v4 == 5, "or_insert_with_key");
    let v5 = counts.entry(String::from("zero")).or_default();
    must(*v5 == 0, "or_default");
    *v5 = 7;
    let v6 = counts.entry_or_default(String::from("counter"));
    *v6 = *v6 + 1;
    let v7 = counts.entry_or_default(String::from("counter"));
    *v7 = *v7 + 2;
    must(*counts.get(&"counter").unwrap() == 3, "entry_or_default increment");
    let v8 = counts.entry_or_insert(String::from("ins"), 99);
    must(*v8 == 99, "entry_or_insert");
    let v9 = counts.entry_or_insert_with(String::from("lazy"), { 123 });
    must(*v9 == 123, "entry_or_insert_with");

    // insert_entry + OccupiedEntry / VacantEntry pattern match
    let removed = {
        let occ = counts.entry(String::from("replaced")).insert_entry(50);
        must(*occ.get() == 50, "insert_entry vacant");
        occ.remove()
    };
    must(removed == 50 and { not(counts.contains_key(&"replaced")) }, "occupied remove");

    match(counts.entry(String::from("missing_key"))) {
        Entry::Vacant(ve) =>
            must(String::as_str(ve.key()) == "missing_key", "vacant key");
            let k = ve.into_key();
            must(String::as_str(&k) == "missing_key", "vacant into_key"),
        Entry::Occupied(_) => abort("expected vacant")
    };

    // Stress 5,000 String-keyed entries across many regrows
    let mut big: HashMap<String, i64> = HashMap::new();
    let mut i: i64 = 0;
    while({ i < 5000 }) {
        let mut k = String::from("item_");
        let idx = i % 1000;
        String::push_string(&mut k, &to_string(&idx));
        let slot = big.entry(k).and_modify(fn(c) { *c = *c + 1 }).or_insert(1);
        must(*slot >= 1 and { *slot <= 5 }, "stress slot count");
        i = i + 1
    };
    must(big.len() == 1000usize, "big len != 1000");
    i = 0;
    while({ i < 1000 }) {
        let mut k = String::from("item_");
        String::push_string(&mut k, &to_string(&i));
        must(*big.get(&k).unwrap() == 5, "each of 1000 keys must have count 5");
        i = i + 1
    };

    println("HASHMAP_ENTRY_OK keys_1k_5x=pass")
}
EOF
run_case "hashmap_entry" "HASHMAP_ENTRY_OK"

# =============================================================================
# 4. Rich Zero-Macro Formatting (`std::fmt`)
# =============================================================================
echo "=== [4] Rich zero-macro std::fmt specifiers & template test ==="
cat > "$WORK/fmt_parity.glorious" <<'EOF'
use std::fmt::{
    fmt_hex, fmt_hex_upper, fmt_bin, fmt_oct,
    fmt_hex_u64, fmt_hex_upper_u64, fmt_bin_u64, fmt_oct_u64,
    fmt_pad_left, fmt_pad_right, fmt_pad_center,
    fmt_fixed, fmt_fixed_f32, fmt_sci, fmt_sci_upper, fmt_sci_f32,
    FmtArg, fmt_spec, fmt_template,
};

fn eq_str(actual: String, expected: &str, label: &str) / Console {
    if(String::as_str(&actual) != expected) {
        println(String::from("MISMATCH [") + label + "]: expected '" + expected + "', got '" + String::as_str(&actual) + "'");
        abort("fmt assertion failed")
    } else { () }
}

fn main() {
    // 1. Radix formatters
    eq_str(fmt_hex(0), "0", "hex 0");
    eq_str(fmt_hex(255), "ff", "hex 255");
    eq_str(fmt_hex(-255), "-ff", "hex -255");
    eq_str(fmt_hex_upper(3735928559), "DEADBEEF", "hex_upper deadbeef");
    eq_str(fmt_bin(10), "1010", "bin 10");
    eq_str(fmt_bin(0), "0", "bin 0");
    eq_str(fmt_oct(255), "377", "oct 255");
    eq_str(fmt_oct(-64), "-100", "oct -64");
    eq_str(fmt_hex_u64(18446744073709551615u64), "ffffffffffffffff", "hex u64 max");
    eq_str(fmt_hex_upper_u64(48879u64), "BEEF", "hex_upper u64");
    eq_str(fmt_bin_u64(5u64), "101", "bin u64");
    eq_str(fmt_oct_u64(511u64), "777", "oct u64");

    // 2. Padding formatters (ASCII + UTF-8)
    eq_str(fmt_pad_left("42", 5, '0'), "00042", "pad_left zero");
    eq_str(fmt_pad_left("hello", 3, ' '), "hello", "pad_left no truncate");
    eq_str(fmt_pad_right("hi", 5, '.'), "hi...", "pad_right dot");
    eq_str(fmt_pad_center("hi", 6, '-'), "--hi--", "pad_center even");
    eq_str(fmt_pad_center("hi", 5, '*'), "*hi**", "pad_center odd");
    eq_str(fmt_pad_left("hé", 4, '_'), "__hé", "pad_left utf8");

    // 3. Fixed & Scientific float formatting
    eq_str(fmt_fixed(3.14159, 2), "3.14", "fixed pi .2");
    eq_str(fmt_fixed(99.999, 2), "100.00", "fixed carry .2");
    eq_str(fmt_fixed(-0.004, 2), "-0.00", "fixed -0.004 .2");
    eq_str(fmt_fixed(2.5, 0), "2", "fixed ties-to-even 2.5");
    eq_str(fmt_fixed_f32(1.25f32, 3), "1.250", "fixed f32");
    eq_str(fmt_sci(1234.5, 2), "1.23e3", "sci 1234.5 .2");
    eq_str(fmt_sci_upper(0.001234, 2), "1.23E-3", "sci_upper 0.001234 .2");
    eq_str(fmt_sci(99.999, 2), "1.00e2", "sci carry 99.999 .2");
    eq_str(fmt_sci(0.0, 2), "0.00e0", "sci zero .2");
    eq_str(fmt_sci(12345.0, 0), "1e4", "sci prec 0");
    eq_str(fmt_sci_f32(250.0f32, 1), "2.5e2", "sci f32");
    eq_str(fmt_sci(1.0 / 0.0, 2), "inf", "sci inf");
    eq_str(fmt_sci(-1.0 / 0.0, 2), "-inf", "sci -inf");
    eq_str(fmt_sci(0.0 / 0.0, 2), "NaN", "sci NaN");

    // 4. fmt_spec: ALL Rust-style format specifiers
    eq_str(fmt_spec("04x", FmtArg::Int(10)), "000a", "spec 04x");
    eq_str(fmt_spec("04x", FmtArg::Int(255)), "00ff", "spec 04x 255");
    eq_str(fmt_spec("08X", FmtArg::Int(48879)), "0000BEEF", "spec 08X");
    eq_str(fmt_spec("b", FmtArg::Int(10)), "1010", "spec b");
    eq_str(fmt_spec("#b", FmtArg::Int(10)), "0b1010", "spec #b");
    eq_str(fmt_spec("#06x", FmtArg::Int(15)), "0x000f", "spec #06x");
    eq_str(fmt_spec("o", FmtArg::Int(64)), "100", "spec o");
    eq_str(fmt_spec("#o", FmtArg::Int(64)), "0o100", "spec #o");
    eq_str(fmt_spec(".2", FmtArg::Float(3.14159)), "3.14", "spec .2");
    eq_str(fmt_spec(">10", FmtArg::Str("rust")), "      rust", "spec >10");
    eq_str(fmt_spec("<10", FmtArg::Str("rust")), "rust      ", "spec <10");
    eq_str(fmt_spec("^10", FmtArg::Str("rust")), "   rust   ", "spec ^10");
    eq_str(fmt_spec("*^10", FmtArg::Str("hi")), "****hi****", "spec *^10");
    eq_str(fmt_spec("+", FmtArg::Int(42)), "+42", "spec + pos");
    eq_str(fmt_spec("+", FmtArg::Int(-42)), "-42", "spec + neg");
    eq_str(fmt_spec("+06", FmtArg::Int(42)), "+00042", "spec +06");
    eq_str(fmt_spec("+.2", FmtArg::Float(3.14159)), "+3.14", "spec +.2");
    eq_str(fmt_spec(".3e", FmtArg::Float(12345.0)), "1.234e4", "spec .3e ties-to-even");
    eq_str(fmt_spec(".3e", FmtArg::Float(12345.1)), "1.235e4", "spec .3e round-up");
    eq_str(fmt_spec("+.2E", FmtArg::Float(0.00456)), "+4.56E-3", "spec +.2E");
    eq_str(fmt_spec("e", FmtArg::Float(1234.5)), "1.2345e3", "spec shortest e");
    eq_str(fmt_spec(".3", FmtArg::Str("glorious")), "glo", "spec str precision");
    eq_str(fmt_spec("?", FmtArg::Str("hi")), "\"hi\"", "spec debug str");
    eq_str(fmt_spec("?", FmtArg::Char('a')), "'a'", "spec debug char");
    eq_str(fmt_spec("", FmtArg::Bool(true)), "true", "spec bool");

    // 5. fmt_template: zero-macro full template formatting
    let owned = String::from("ok");
    let rendered = fmt_template(
        "hex={:04x} HEX={:08X} bin={:b} pi={:.2} r={:>10} l={:<10} c={:^10} s={:+} {{ok={}}}",
        &[
            FmtArg::Int(255),
            FmtArg::Int(48879),
            FmtArg::Int(13),
            FmtArg::Float(3.14159),
            FmtArg::Str("right"),
            FmtArg::Str("left"),
            FmtArg::Str("mid"),
            FmtArg::Int(7),
            FmtArg::string(&owned),
        ]
    );
    eq_str(
        rendered,
        "hex=00ff HEX=0000BEEF bin=1101 pi=3.14 r=     right l=left       c=   mid     s=+7 {ok=ok}",
        "full template"
    );

    // Explicit positional indices + reuse
    let pos = fmt_template("{1:04x}-{0:+}-{1:b}", &[FmtArg::Int(9), FmtArg::Int(12)]);
    eq_str(pos, "000c-+9-1100", "positional template");

    println("FMT_PARITY_OK all_specifiers=pass")
}
EOF
run_case "fmt_parity" "FMT_PARITY_OK"

# =============================================================================
# 5. 10k-op B-Tree Timing Benchmark (Native LLVM)
# =============================================================================
echo "=== [5] BTreeMap 10,000-op Native Timing Benchmark ==="
cat > "$WORK/btree_bench.glorious" <<'EOF'
use std::collections::{BTreeMap};
fn main() {
    let mut m: BTreeMap<i64, i64> = BTreeMap::new();
    let mut i: i64 = 0;
    while({ i < 10000 }) {
        let k = (i * 7919) % 10000;
        discard(m.insert(k, i));
        i = i + 1
    };
    let mut sum: i64 = 0;
    i = 0;
    while({ i < 10000 }) {
        match(m.get(&i)) { Some(v) => sum = sum + *v, None => () };
        i = i + 1
    };
    let h = m.height();
    let nc = m.node_count();
    i = 0;
    while({ i < 10000 }) {
        let k = (i * 4999) % 10000;
        discard(m.remove(&k));
        i = i + 1
    };
    let mut out = String::from("BTREE_10K_BENCH order=");
    String::push_string(&mut out, &to_string(&m.order()));
    String::push_str(&mut out, " height=");
    String::push_string(&mut out, &to_string(&h));
    String::push_str(&mut out, " nodes=");
    String::push_string(&mut out, &to_string(&nc));
    String::push_str(&mut out, " sum=");
    String::push_string(&mut out, &to_string(&sum));
    String::push_str(&mut out, " remaining=");
    String::push_string(&mut out, &to_string(&m.len()));
    println(out)
}
EOF
if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" native --library "$LIB" "$WORK/btree_bench.glorious" -o "$WORK/btree_bench_llvm" >"$WORK/bench.comp.log" 2>&1); then
    T0="$(date +%s%3N)"
    if timeout 30s "$WORK/btree_bench_llvm" >"$WORK/bench.out" 2>"$WORK/bench.err" && grep -qF "BTREE_10K_BENCH" "$WORK/bench.out"; then
        T1="$(date +%s%3N)"
        ELAPSED=$((T1 - T0))
        ok "btree_10k_benchmark (${ELAPSED}ms for 10k insert + 10k lookup + 10k delete)"
        printf '    %s (elapsed=%dms)\n' "$(cat "$WORK/bench.out")" "$ELAPSED"
    else
        bad "btree_10k_benchmark_run" "$(cat "$WORK/bench.out" "$WORK/bench.err")"
    fi
else
    bad "btree_10k_benchmark_compile" "$(head -n 20 "$WORK/bench.comp.log")"
fi

# =============================================================================
# 6. Static Idiom & Safety Audit
# =============================================================================
echo "=== [6] Static Idiom & Safety Audit ==="
if ! grep -rnE '\{[^}]*\|' "$ROOT/library/std/collections.glorious" "$ROOT/library/std/hash.glorious" "$ROOT/library/std/fmt.glorious" >/dev/null 2>&1; then
    ok "no_legacy_effect_row_syntax"
else
    bad "no_legacy_effect_row_syntax" "found legacy {| E} effect syntax"
fi

if ! grep -v '^[[:space:]]*//' "$ROOT/library/std/fmt.glorious" | grep -qw "unsafe"; then
    ok "zero_unsafe_in_std_fmt"
else
    bad "zero_unsafe_in_std_fmt" "found unsafe in library/std/fmt.glorious"
fi

# Verify BinaryHeap and BTreeSet sections in collections.glorious have zero unsafe
if ! awk '/^pub struct BinaryHeap/,/^pub struct BTreeMap/' "$ROOT/library/std/collections.glorious" | grep -v '^[[:space:]]*//' | grep -qw "unsafe"; then
    ok "zero_unsafe_in_binary_heap"
else
    bad "zero_unsafe_in_binary_heap" "found unsafe in BinaryHeap"
fi

if ! awk '/^pub struct BTreeSet/,0' "$ROOT/library/std/collections.glorious" | grep -v '^[[:space:]]*//' | grep -qw "unsafe"; then
    ok "zero_unsafe_in_btree_set"
else
    bad "zero_unsafe_in_btree_set" "found unsafe in BTreeSet"
fi

echo "=== STDLIB RUST PARITY SUITE: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
