#!/bin/sh
# End-to-end test suite for Glorious's Rust-ergonomic postfix `.await`
# and linear `Use<[1, 1]>` `Task<T>` (zero `async fn` coloring!).
#
# Respects GLORIOUS, GLORIOUS_LIBRARY, and GLORIOUS_RT environment variables.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    G=$(command -v glorious2)
else
    G="$root/build/bootstrap/glorious2"
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-await-suite-XXXXXX")
trap 'rm -rf "$work"' EXIT

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

passed=0
failed=0
total=0

run_test() {
    name=$1
    src=$2
    total=$((total + 1))
    bin="$work/$name"
    printf "=== [%d] %s ===\n" "$total" "$name"
    if ! "$G" native "$src" -o "$bin" --library "$lib" >"$work/$name.comp.out" 2>"$work/$name.comp.err"; then
        echo "FAIL [compile]: $name"
        cat "$work/$name.comp.err" >&2
        failed=$((failed + 1))
        return 0
    fi
    if timeout 30s "$bin" >"$work/$name.run.out" 2>"$work/$name.run.err"; then
        cat "$work/$name.run.out"
        echo "PASS: $name"
        passed=$((passed + 1))
    else
        rc=$?
        echo "FAIL [run rc=$rc]: $name"
        cat "$work/$name.run.out" >&2
        cat "$work/$name.run.err" >&2
        failed=$((failed + 1))
    fi
}

run_compile_fail_test() {
    name=$1
    src=$2
    needle=$3
    total=$((total + 1))
    bin="$work/$name"
    printf "=== [%d] %s (expect compile error: %s) ===\n" "$total" "$name" "$needle"
    if "$G" native "$src" -o "$bin" --library "$lib" >"$work/$name.comp.out" 2>"$work/$name.comp.err"; then
        echo "FAIL [expected compile error]: $name unexpectedly succeeded"
        failed=$((failed + 1))
    elif grep -q "$needle" "$work/$name.comp.err"; then
        echo "PASS: $name (rejected as expected)"
        passed=$((passed + 1))
    else
        echo "FAIL [unexpected compile error]: $name"
        cat "$work/$name.comp.err" >&2
        failed=$((failed + 1))
    fi
}

# -----------------------------------------------------------------------------
# Test 1: Basic `spawn_task { ... }.await`, chaining `fetch(x).await + 1`,
#         field access `a.await.x`, `else` fallback, nested `.await`
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t1_basic_and_chaining.glorious"
use std::task::{Task, ready, spawn_task};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, sleep_ms, run_reactor};
use std::time::{Sleep, Clock};
use std::net::{Net};

struct Pair { x: i64, y: i64 }

fn fetch(n: i64) -> Task<i64> / {Reactor} {
    spawn_task { sleep_ms(10u64); n * 10 }
}

fn fetch_pair(a: i64, b: i64) -> Task<Pair> / {Reactor} {
    spawn_task { Pair { x: a, y: b } }
}

fn fetch_maybe(ok: Bool) -> Task<Result<i64, i64>> / {Reactor} {
    spawn_task { if(ok) { Ok(77) } else { Err(-1) } }
}

fn main() -> i64 {
    let ans = run_reactor(fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let a = spawn_task { 6 * 7 }.await;
        let b = fetch(4).await + 1;
        let c = fetch_pair(100, 23).await.x + fetch_pair(100, 23).await.y;
        let d = fetch_maybe(true).await else { 0 };
        let e = fetch_maybe(false).await else { 5 };
        let f = spawn_task { spawn_task { 9 }.await + 1 }.await;
        let g = Task::ready(3).await + ready(4).await;
        a + b + c + d + e + f + g
    });
    // 42 + 41 + 123 + 77 + 5 + 10 + 7 = 305
    println(String::from("t1_basic=") + ans.to_string().as_str());
    if(ans == 305) { 0 } else { 1 }
}
EOF
run_test "t1_basic_and_chaining" "$work/t1_basic_and_chaining.glorious"

# -----------------------------------------------------------------------------
# Test 2: Concurrent `let a = spawn_task { ... }; let b = spawn_task { ... }; (a.await, b.await)`
#         under `run_reactor` and `run_async_tasks`, plus `join2` and `select_first`
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t2_concurrent_tasks.glorious"
use std::task::{Task, spawn_task, join2, select_first};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, sleep_ms, run_reactor, run_async_tasks, monotonic_now_ns};
use std::time::{Sleep, Clock};
use std::net::{Net};
use std::vec::{Vec};

fn main() -> i64 {
    // 1. Two concurrent 80ms tasks under `run_reactor` should finish in ~80ms (< 220ms).
    let t0 = monotonic_now_ns();
    let (va, vb) = run_reactor(fn() -> (i64, i64) / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let a = spawn_task { sleep_ms(80u64); 11 };
        let b = spawn_task { sleep_ms(80u64); 22 };
        (a.await, b.await)
    });
    let ms1 = (monotonic_now_ns() - t0) / 1000000;

    // 2. `join2` and `select_first` (fast 20ms task beats slow 200ms task, cancelling loser).
    let t1 = monotonic_now_ns();
    let (j1, j2, winner) = run_reactor(fn() -> (i64, i64, i64) / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let x = spawn_task { sleep_ms(40u64); 3 };
        let y = spawn_task { sleep_ms(40u64); 4 };
        let (rx, ry) = join2(x, y);
        let fast = spawn_task { sleep_ms(20u64); 99 };
        let slow = spawn_task { sleep_ms(200u64); 1 };
        let w = select_first(fast, slow);
        (rx, ry, w)
    });
    let ms2 = (monotonic_now_ns() - t1) / 1000000;

    // 3. `spawn_task` + `.await` inside `run_async_tasks` batch fibers.
    let mut batch = Vec::new();
    Vec::push(&mut batch, fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let t = spawn_task { sleep_ms(30u64); 100 };
        t.await + 1
    });
    Vec::push(&mut batch, fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let t = spawn_task { sleep_ms(30u64); 200 };
        t.await + 2
    });
    let bres = run_async_tasks(batch);
    let bsum = *Vec::index(&bres, 0usize) + *Vec::index(&bres, 1usize);

    println(String::from("t2_concurrent: pair=(") + va.to_string().as_str() + "," + vb.to_string().as_str()
        + ") ms1=" + ms1.to_string().as_str()
        + " join2=(" + j1.to_string().as_str() + "," + j2.to_string().as_str()
        + ") winner=" + winner.to_string().as_str() + " ms2=" + ms2.to_string().as_str()
        + " batch=" + bsum.to_string().as_str());

    if(va == 11 and { vb == 22 } and { ms1 >= 65 } and { ms1 < 220 }
       and { j1 == 3 } and { j2 == 4 } and { winner == 99 }
       and { bsum == 303 }) { 0 } else { 1 }
}
EOF
run_test "t2_concurrent_tasks" "$work/t2_concurrent_tasks.glorious"

# -----------------------------------------------------------------------------
# Test 3: Zero-Color Composition (`for_n`, `if`/`else`, generic `retry` helper
#         with ZERO `async fn`), PLUS same code on real `run_reactor` & 0ms `run_tasks_inline`!
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t3_zero_color_composition.glorious"
use std::task::{Task, spawn_task, run_tasks_inline};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, sleep_ms, run_reactor, monotonic_now_ns};
use std::time::{Sleep, Clock};
use std::net::{Net};

// Generic higher-order `retry` — ZERO `async fn` coloring! Works with ANY effect row `/ E`.
fn retry<T, F, E: EffectRow>(max_attempts: i64, mut op: F) -> Result<T, i64> / E
where
    F: Fn<(i64,), Output = Result<T, i64>, Effects = E>
{
    let mut attempt = 0;
    let mut out: Result<T, i64> = Err(0);
    let mut done = false;
    while({ not(done) and { attempt < max_attempts } }) {
        match(op(attempt)) {
            Ok(v) => out = Ok(v); done = true,
            Err(e) => out = Err(e); attempt = attempt + 1
        }
    };
    out
}

fn flaky_fetch(attempt: i64) -> Task<Result<i64, i64>> / {Reactor} {
    spawn_task {
        sleep_ms(10u64);
        if(attempt >= 2) { Ok(500 + attempt) } else { Err(attempt) }
    }
}

// Plain function using `.await` inside `for_n`, `if`/`else`, and generic `retry`!
fn workflow() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
    let mut acc = 0;
    // Plain prelude `for_n` calling `.await` directly with zero async adapters!
    for(0..5usize) { i =>
        let k = i as i64;
        let v = if(k % 2 == 0) {
            spawn_task { sleep_ms(5u64); k * 10 }.await
        } else {
            Task::ready(k).await
        };
        acc = acc + v
    };
    // Plain generic `retry` calling `.await` directly!
    let retried = retry(5, fn(a: i64) -> Result<i64, i64> / {Reactor} {
        flaky_fetch(a).await
    }) else { 0 };
    // acc = 0 + 1 + 20 + 3 + 40 = 64; retried = 502; total = 566
    acc + retried
}

fn main() -> i64 {
    let r_real = run_reactor(workflow);
    let t0 = monotonic_now_ns();
    let r_inline = run_tasks_inline(workflow);
    let inline_ms = (monotonic_now_ns() - t0) / 1000000;
    println(String::from("t3_zero_color: real=") + r_real.to_string().as_str()
        + " inline=" + r_inline.to_string().as_str()
        + " inline_ms=" + inline_ms.to_string().as_str());
    if(r_real == 566 and { r_inline == 566 } and { inline_ms < 50 }) { 0 } else { 1 }
}
EOF
run_test "t3_zero_color_composition" "$work/t3_zero_color_composition.glorious"

# -----------------------------------------------------------------------------
# Test 4: Linear `Task<T>` Mutually-Exclusive Branching:
#         `if(cond) { t.await } else { t.cancel(); default }`
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t4_linear_branching.glorious"
use std::task::{Task, spawn_task, run_tasks_inline};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, sleep_ms, run_reactor};
use std::time::{Sleep, Clock};
use std::net::{Net};

fn choose_branch(cond: Bool, default: i64) -> i64 / {Reactor} {
    let t = spawn_task { sleep_ms(15u64); 42 };
    if(cond) { t.await } else { t.cancel(); default }
}

fn main() -> i64 {
    let (a, b) = run_reactor(fn() -> (i64, i64) / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let taken = choose_branch(true, 999);
        let skipped = choose_branch(false, 7);
        (taken, skipped)
    });
    let (c, d) = run_tasks_inline(fn() -> (i64, i64) / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        (choose_branch(true, 0), choose_branch(false, 13))
    });
    println(String::from("t4_branching: real=(") + a.to_string().as_str() + "," + b.to_string().as_str()
        + ") inline=(" + c.to_string().as_str() + "," + d.to_string().as_str() + ")");
    if(a == 42 and { b == 7 } and { c == 42 } and { d == 13 }) { 0 } else { 1 }
}
EOF
run_test "t4_linear_branching" "$work/t4_linear_branching.glorious"

# -----------------------------------------------------------------------------
# Test 5: Custom `impl Await` with custom effect row + Thread `.await` (`OsThread` & `Scope::spawn`)
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t5_custom_and_threads.glorious"
use std::task::{ready};
use std::thread::{spawn_os, spawn_detached, scope};

effect Lookup {
    [1, 1] get_val(key: i64) -> i64
}

struct Query { key: i64 }

impl Await for Query {
    type Output = i64;
    type Effects = {Lookup};
    fn await(q: Query) -> i64 / {Lookup} {
        get_val(q.key)
    }
}

fn query(key: i64) -> Query { Query { key: key } }

fn main() -> i64 {
    // 1. Custom `Await` impl propagating custom effect `{Lookup}` via `.await`!
    let custom = handle {
        let a = query(3).await;
        let b = query(4).await;
        a + b
    }() {
        get_val(k, cont) => cont(k * 10),
        x => x
    };

    // 2. Pure `Ready<T>` `.await` (zero effects!)
    let pure_v = ready(5).await;

    // 3. `OsThread<T>.await` and `Detached<T>.await`
    let os_v = spawn_os(fn() -> i64 / {Console} { 100 }).await;
    let det_v = spawn_detached(fn() -> i64 / {Console} { 200 }).await;

    // 4. Scoped `Handle<'h, T>.await` (propagates `{Threads}` effect!)
    let scoped_v = scope(fn(s) -> i64 / {std::thread::Threads, Console} {
        let h1 = s.spawn(fn() -> i64 / {std::thread::Threads, Console} { 11 });
        let h2 = s.spawn(fn() -> i64 / {std::thread::Threads, Console} { 22 });
        h1.await + h2.await
    });

    // 70 + 5 + 100 + 200 + 33 = 408
    let total = custom + pure_v + os_v + det_v + scoped_v;
    println(String::from("t5_custom_threads=") + total.to_string().as_str());
    if(total == 408) { 0 } else { 1 }
}
EOF
run_test "t5_custom_and_threads" "$work/t5_custom_and_threads.glorious"

# -----------------------------------------------------------------------------
# Test 6 (Compile-Fail #1): Forgetting to `.await` or `.cancel()` a `Task<T>` -> Error[E0302]
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t6_fail_dropped_task.glorious"
use std::task::{spawn_task};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, run_reactor};
use std::time::{Sleep, Clock};
use std::net::{Net};

fn main() -> i64 {
    run_reactor(fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let leaked = spawn_task { 42 };
        // Intentionally dropped without `.await` or `.cancel()`!
        0
    })
}
EOF
run_compile_fail_test "t6_fail_dropped_task" "$work/t6_fail_dropped_task.glorious" "E0302"

# -----------------------------------------------------------------------------
# Test 7 (Compile-Fail #2): Awaiting the same `Task<T>` twice (`t.await; t.await`)
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t7_fail_double_await.glorious"
use std::task::{spawn_task};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, run_reactor};
use std::time::{Sleep, Clock};
use std::net::{Net};

fn main() -> i64 {
    run_reactor(fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let t = spawn_task { 42 };
        let a = t.await;
        let b = t.await;
        a + b
    })
}
EOF
run_compile_fail_test "t7_fail_double_await" "$work/t7_fail_double_await.glorious" "more than once"

# -----------------------------------------------------------------------------
# Test 8 (Compile-Fail #3): Consuming `Task<T>` on only one branch of `if`/`else` -> Error[E0302]
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t8_fail_one_branch.glorious"
use std::task::{spawn_task};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, run_reactor};
use std::time::{Sleep, Clock};
use std::net::{Net};

fn bad_branch(cond: Bool) -> i64 / {Reactor} {
    let t = spawn_task { 42 };
    if(cond) { t.await } else { 0 }
}

fn main() -> i64 {
    run_reactor(fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        bad_branch(false)
    })
}
EOF
run_compile_fail_test "t8_fail_one_branch" "$work/t8_fail_one_branch.glorious" "E0302"

echo ""
echo "AWAIT SUITE: $passed/$total passed ($failed failed)"
[ "$failed" -eq 0 ]
