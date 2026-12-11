#!/usr/bin/env bash
# Comprehensive Daily-Driver Stdlib Verification Suite (strictly CPU-only).
# Verifies on BOTH:
#   1. Native LLVM backend (`glorious2 native`)
#   2. C99 backend + Clang AddressSanitizer + LeakSanitizer (`-fsanitize=address`, detect_leaks=1)
# PLUS compile-fail checks (linear `Child` leak E0302, `!ThreadSafe` channel rejection).
#
# Coverage:
#   1. `std::path`: `PathBuf` + `Path` Unix & Windows (`/` + `\`, `C:\`, UNC), `normalize`,
#      `components`, `parent`, `file_name`, `file_stem`, `extension`, `/` and `+` chaining.
#   2. `std::process`: Fluent `Command` (`.arg`, `.args`, `.env`, `.env_remove`, `.env_clear`,
#      `.current_dir`, `.output` -> `Output`, `.status`), mockable `Process` handler, linear
#      `Child` (`.wait`, `.kill_and_wait`, `.wait_output`, and compile-fail leak E0302).
#   3. `std::time`: `Duration` (`Add`/`Sub`/`Eq`/`Ord`/`Clone`/`Debug`/`from_secs_f64`),
#      `Instant`, `SystemTime::duration_since_epoch`, `sleep_ms`, `with_fake_clock`, and
#      `with_fake_clock_and_sleep`.
#   4. `std::channel` & `std::sync::mpsc`: Unbounded `channel`, bounded `sync_channel`
#      backpressure, rendezvous `sync_channel(0)`, multi-threaded OS producer stress tests,
#      `for(rx)` `Each` + `Iterator`, `recv_timeout`, disconnected `Err(val)` ownership return,
#      zero leaks on drop with unread heap items, and `!ThreadSafe` compile-fail rejection.
#   5. `std::fs`: `create_dir_all`, `write_str`, `append_str`, `read_to_string`, `copy_file`,
#      `exists`/`path_exists`, `is_file`, `is_dir`, structured `read_dir` + `DirEntry`
#      methods, `read_dir_recursive`, and `remove_dir_all`.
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

WORK="$(mktemp -d "${TMPDIR:-/tmp}/g2-std-daily-driver-XXXXXX")"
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

expect_reject() {
    local name="$1"
    local src="$2"
    local pat="$3"
    local out rc
    set +e
    out=$(ulimit -c 0; nice -n 19 ionice -c 3 timeout 20s "$G" check --library "$LIB" "$src" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        bad "$name" "unexpectedly accepted"
        return
    fi
    if [ "$rc" -eq 124 ]; then
        bad "$name" "timed out"
        return
    fi
    if [ -n "$pat" ] && ! printf '%s\n' "$out" | grep -qiE "$pat"; then
        bad "$name" "rejected rc=$rc, missing /$pat/: $(printf '%s' "$out" | head -n 4 | tr '\n' ' ')"
        return
    fi
    ok "$name"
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
# 1. std::path — Unix + Windows PathBuf & Path edge cases
# =============================================================================
echo "=== [1] std::path (Unix + Windows PathBuf, normalize, operators) ==="
cat > "$WORK/path_daily.glorious" <<'EOF'
use std::path::{Path, PathBuf, Component};
use std::iterator::{collect_vec, rev};

fn must(cond: Bool, msg: &str) { if(not(cond)) { abort(msg) }; }

fn main() {
    // Unix basics & ergonomic PathBuf methods
    let p = PathBuf::from("/usr/local/bin/glorious.tar.gz");
    must(p.as_str() == "/usr/local/bin/glorious.tar.gz", "as_str");
    must(p.is_absolute() and { not(p.is_relative()) }, "unix abs");
    must(p.file_name() == Some("glorious.tar.gz"), "file_name");
    must(p.file_stem() == Some("glorious.tar"), "file_stem");
    must(p.extension() == Some("gz"), "extension");
    must(p.parent() == Some(PathBuf::from("/usr/local/bin")), "parent");
    must(p.with_extension("zst").as_str() == "/usr/local/bin/glorious.tar.zst", "with_extension");
    must(p.with_file_name("main.glorious").as_str() == "/usr/local/bin/main.glorious", "with_file_name");
    must(p.starts_with("/usr/local") and { not(p.starts_with("/usr/loc")) }, "starts_with");
    must(p.ends_with("bin/glorious.tar.gz") and { not(p.ends_with("other")) }, "ends_with");

    let comps = p.components();
    must(comps.len() == 5usize, "unix components len");
    must(comps[0] == "/" and { comps[1] == "usr" } and { comps[4] == "glorious.tar.gz" }, "unix components");

    // Push, pop, join, Clone, Eq, Debug
    let mut mutp = PathBuf::from("a/b");
    mutp.push("c.txt");
    must(mutp.as_str() == "a/b/c.txt", "push rel");
    let cloned = clone(&mutp);
    must(eq(&mutp, &cloned), "PathBuf clone + eq");
    must(mutp.pop() and { mutp.as_str() == "a/b" }, "pop 1");
    mutp.push("/etc/hosts");
    must(mutp.as_str() == "/etc/hosts", "push abs replaces");
    must(mutp.pop() and { mutp.as_str() == "/etc" }, "pop 2");
    must(mutp.pop() and { mutp.as_str() == "/" }, "pop 3");
    must(not(mutp.pop()), "pop at root false");
    must(PathBuf::from("/").parent().is_none(), "root parent none");

    // Operator chaining: `/` and `+` and `.join()`
    let chained_div = PathBuf::from("src") / PathBuf::from("std") / PathBuf::from("path.glorious");
    must(chained_div.as_str() == "src/std/path.glorious", "PathBuf / operator");
    let chained_add = PathBuf::from("src") + "std" + "path.glorious";
    must(chained_add.as_str() == "src/std/path.glorious", "PathBuf + &str operator");
    let chained_join = PathBuf::from("src").join("std").join("path.glorious");
    must(eq(&chained_div, &chained_add) and { eq(&chained_div, &chained_join) }, "operator eq join");

    // Lexical normalization (Unix)
    must(PathBuf::from("/a/b/../c/./d//e/").normalize().as_str() == "/a/c/d/e", "norm unix abs");
    must(PathBuf::from("/../../a/b/..").normalize().as_str() == "/a", "norm above root");
    must(PathBuf::from("a/b/../..").normalize().as_str() == ".", "norm collapse to dot");
    must(PathBuf::from("../../a/../b").normalize().as_str() == "../../b", "norm preserve leading ..");
    must(PathBuf::from("/").normalize().as_str() == "/", "norm root");
    must(PathBuf::from("").normalize().as_str() == "", "norm empty");
    must(PathBuf::from(".").normalize().as_str() == ".", "norm dot");

    // Windows drive & backslash edge cases
    let wp = PathBuf::from("C:\\Users\\alice\\docs\\report.pdf");
    must(wp.is_absolute() and { not(wp.is_relative()) }, "win abs");
    must(wp.file_name() == Some("report.pdf"), "win file_name");
    must(wp.file_stem() == Some("report"), "win file_stem");
    must(wp.extension() == Some("pdf"), "win extension");
    must(wp.parent() == Some(PathBuf::from("C:\\Users\\alice\\docs")), "win parent");
    must(wp.starts_with("C:\\Users\\alice"), "win starts_with");
    must(wp.ends_with("docs\\report.pdf") and { wp.ends_with("docs/report.pdf") }, "win ends_with cross-sep");
    must(PathBuf::from("C:\\Users\\alice") == PathBuf::from("C:/Users/alice"), "cross-sep eq");

    let wcomps = wp.components();
    must(wcomps.len() == 6usize, "win components len");
    must(wcomps[0] == "C:" and { wcomps[1] == "\\" } and { wcomps[5] == "report.pdf" }, "win components");

    // Windows push / pop / normalize
    let wjoin = PathBuf::from("C:\\Users").join("alice").join("notes.txt");
    must(wjoin.as_str() == "C:\\Users\\alice\\notes.txt", "win join preserves backslash");
    let mut wpop = PathBuf::from("C:\\Users");
    must(wpop.pop() and { wpop.as_str() == "C:\\" }, "win pop to drive root");
    must(not(wpop.pop()), "win pop at C:\\ false");
    must(PathBuf::from("C:\\").parent().is_none(), "C:\\ parent none");

    // Drive-relative path `C:foo`
    let wrel = PathBuf::from("C:foo\\bar.txt");
    must(wrel.is_relative() and { not(wrel.is_absolute()) }, "C:foo is relative");
    must(wrel.parent() == Some(PathBuf::from("C:foo")), "C:foo\\bar parent");
    must(PathBuf::from("C:foo").parent() == Some(PathBuf::from("C:")), "C:foo parent is C:");
    must(PathBuf::from("C:").parent().is_none(), "C: parent none");

    // Windows normalization
    must(
        PathBuf::from("C:\\Users\\alice\\..\\bob\\.\\docs\\").normalize().as_str()
            == "C:\\Users\\bob\\docs",
        "win normalize"
    );
    must(PathBuf::from("C:\\..\\..\\Windows").normalize().as_str() == "C:\\Windows", "win norm above root");

    // Windows UNC prefix
    let unc = PathBuf::from("\\\\server\\share\\dir\\file.bin");
    must(unc.is_absolute(), "unc abs");
    must(unc.file_name() == Some("file.bin"), "unc file_name");
    must(unc.parent() == Some(PathBuf::from("\\\\server\\share\\dir")), "unc parent");

    // Dotfile edge cases
    must(PathBuf::from("home/.profile").extension().is_none(), "dotfile no ext");
    must(PathBuf::from("home/.profile").file_stem() == Some(".profile"), "dotfile stem");
    must(PathBuf::from("x/..").file_name().is_none(), ".. no file_name");

    // Legacy Path::components forward & reverse
    let rev_parts = collect_vec(rev(Path::new("./a//b/").components()));
    must(rev_parts.len() == 3usize, "Path rev components");

    println("PATH_DAILY_OK")
}
EOF
run_case "path_daily" "PATH_DAILY_OK"

# =============================================================================
# 2. std::process — Fluent Command + env/cwd + Linear Child + Mock Process
# =============================================================================
echo "=== [2] std::process (Command builder, env/cwd, linear Child, mock handler) ==="
cat > "$WORK/process_daily.glorious" <<'EOF'
use std::host::{run_host, Process, Finished};
use std::process::{Command, Output, Stdio, Child};

fn must(cond: Bool, msg: &str) { if(not(cond)) { abort(msg) }; }

fn main() {
    // 1. Pure mocked Process handler (ZERO OS processes spawned!)
    let mocked = handle(Command::new("git").args(&["rev-parse", "--short", "HEAD"]).output()) {
        run_process(prog, argv, _input, k) =>
            must(prog.as_str() == "git", "mock prog");
            must(argv.len() == 3usize and { argv[0].as_str() == "rev-parse" }, "mock argv");
            let out_bytes = String::into_bytes(String::from("abc1234\n"));
            k(Ok(Finished { code: 0i32, stdout: out_bytes, stderr: Vec::new() })),
        exit(_code) => abort("unexpected exit in mock"),
        x => x
    };
    let mout = mocked.unwrap();
    must(mout.success() and { mout.status == 0i32 }, "mock success");
    must(mout.stdout_str().unwrap().as_str() == "abc1234\n", "mock stdout_str");
    must(mout.stderr_str().unwrap().as_str() == "", "mock stderr_str");

    // 2. Real OS execution via run_host
    run_host({
        // Basic args + stdout/stderr + exit status
        let out = Command::new("sh")
            .arg("-c")
            .arg("echo hello_out; echo hello_err >&2; exit 0")
            .output()
            .unwrap();
        must(out.success() and { out.status == 0i32 }, "basic output success");
        must(out.stdout_str().unwrap().as_str() == "hello_out\n", "basic stdout_str");
        must(out.stderr_str().unwrap().as_str() == "hello_err\n", "basic stderr_str");

        let code = Command::new("sh").args(&["-c", "exit 7"]).status().unwrap();
        must(code == 7i32, "status code 7");

        // .env() + override + .env_remove()
        let env_out = Command::new("sh")
            .args(&["-c", "printf '%s:%s' \"$GLO_A\" \"$GLO_B\""])
            .env("GLO_A", "first")
            .env("GLO_A", "second")
            .env("GLO_B", "gone")
            .env_remove("GLO_B")
            .output()
            .unwrap();
        must(env_out.success(), "env cmd success");
        must(env_out.stdout_str().unwrap().as_str() == "second:", "env override + remove");

        // .env_clear() + single explicit variable
        let clean_out = Command::new("/usr/bin/env")
            .env_clear()
            .env("ONLY_VAR", "pure_42")
            .output()
            .unwrap();
        must(clean_out.success(), "env_clear success");
        must(clean_out.stdout_str().unwrap().as_str() == "ONLY_VAR=pure_42\n", "env_clear exact");

        // .current_dir() alone and combined with .env()
        let cwd_out = Command::new("pwd").current_dir("/tmp").output().unwrap();
        must(cwd_out.success(), "cwd success");
        must(cwd_out.stdout_str().unwrap().as_str().trim() == "/tmp", "cwd /tmp");

        let both_out = Command::new("sh")
            .args(&["-c", "printf '%s|%s' \"$(pwd)\" \"$BOTH_K\""])
            .current_dir("/tmp")
            .env("BOTH_K", "yes")
            .output()
            .unwrap();
        must(both_out.success(), "cwd+env success");
        must(both_out.stdout_str().unwrap().as_str() == "/tmp|yes", "cwd+env output");

        // Linear Child: spawn + wait_output
        let c1 = Command::new("sh")
            .args(&["-c", "printf '%s' \"$SPAWN_K\""])
            .env("SPAWN_K", "linear_ok")
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let o1 = c1.wait_output().unwrap();
        must(o1.success() and { o1.stdout_str().unwrap().as_str() == "linear_ok" }, "spawn wait_output");

        // Linear Child: spawn + kill_and_wait (reaps child without zombie!)
        let c2 = Command::new("sleep")
            .arg("30")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let kcode = c2.kill_and_wait().unwrap();
        must(kcode == 137i32, "kill_and_wait SIGKILL exit code 137");

        // Linear Child: spawn + wait
        let c3 = Command::new("sh").args(&["-c", "exit 11"]).spawn().unwrap();
        let wcode = c3.wait().unwrap();
        must(wcode == 11i32, "child wait exit code 11");
    });

    println("PROCESS_DAILY_OK")
}
EOF
run_case "process_daily" "PROCESS_DAILY_OK"

echo "=== [2b] Compile-fail checks: Linear Child leak rejection (E0302) ==="
cat > "$WORK/cf_child_leak.glorious" <<'EOF'
use std::host::{run_host};
use std::process::{Command};
fn main() {
    run_host({
        let _leaked = Command::new("true").spawn().unwrap();
    })
}
EOF
expect_reject "cf_child_leak_e0302" "$WORK/cf_child_leak.glorious" "E0302|has to be used|not used"

cat > "$WORK/cf_child_branch_leak.glorious" <<'EOF'
use std::host::{run_host};
use std::process::{Command};
fn main() {
    run_host({
        let c = Command::new("true").spawn().unwrap();
        if(false) { discard(c.wait()) } else { () }
    })
}
EOF
expect_reject "cf_child_branch_leak_e0302" "$WORK/cf_child_branch_leak.glorious" "E0302|has to be used|not used"

# =============================================================================
# 3. std::time — Duration, Instant, SystemTime, Fake Clock & Sleep Handlers
# =============================================================================
echo "=== [3] std::time (Duration, Instant, SystemTime, with_fake_clock) ==="
cat > "$WORK/time_daily.glorious" <<'EOF'
use std::host::{run_host};
use std::time::{
    Duration, Instant, SystemTime, UNIX_EPOCH, sleep, sleep_ms,
    with_fake_clock, with_fake_clock_and_sleep
};

fn must(cond: Bool, msg: &str) { if(not(cond)) { abort(msg) }; }

fn main() {
    // Duration constructors, conversions, arithmetic, Ord, Clone, Debug
    let d1 = Duration::from_secs(2u64);
    let d2 = Duration::from_millis(500u64);
    let d3 = Duration::from_micros(250000u64);
    let d4 = Duration::from_nanos(750000000).unwrap();
    let d5 = Duration::from_nanos_u64(1500000000u64);
    let df = Duration::from_secs_f64(1.5);

    must(d5 == df, "from_nanos_u64 == from_secs_f64");
    must(d1.as_secs() == 2u64 and { d1.as_millis() == 2000u128 }, "as_secs/as_millis");
    must(d3.as_micros() == 250000u128 and { d4.as_nanos() == 750000000u128 }, "as_micros/as_nanos");
    must(df.as_secs_f64() == 1.5, "as_secs_f64");
    must(Duration::ZERO.is_zero() and { not(d2.is_zero()) }, "is_zero");

    let sum = d1 + d2;
    must(sum == Duration::from_millis(2500u64), "Duration Add");
    let diff = sum - d2;
    must(diff == d1, "Duration Sub");
    must(d2.saturating_sub(d1) == Duration::ZERO, "saturating_sub clamps to ZERO");
    must(d2 < d1 and { d2 <= d1 } and { d1 > d2 } and { d1 >= d1 }, "Duration Ord");
    must(clone(&sum) == sum, "Duration Clone");
    must(format(&d1).as_str() == "2s", "Duration Display");

    // Deterministic fake clock (step = 100ms per query)
    let fake_dt = with_fake_clock(1700000000000000000, 1000000000, 100000000, fn() -> Duration / {std::time::Clock} {
        let t0 = Instant::now();
        let w0 = SystemTime::now();
        must(w0.duration_since_epoch() == Duration::from_secs(1700000000u64), "fake wall epoch");
        let t1 = Instant::now();
        must(t0 < t1, "Instant Ord");
        must(t1.duration_since(t0).unwrap() == Duration::from_millis(100u64), "fake step 100ms");
        must(t0 + Duration::from_millis(100u64) == t1, "Instant + Duration");
        t0.elapsed()
    });
    must(fake_dt == Duration::from_millis(200u64), "fake elapsed 200ms");

    // Deterministic fake clock + sleep (advances 12.5 seconds in 0 real time!)
    let sim_dt = with_fake_clock_and_sleep(1700000000000000000, 5000000000, fn() -> Duration / {std::time::Clock, std::time::Sleep} {
        let start = Instant::now();
        let w_start = SystemTime::now();
        sleep_ms(2500u64);
        sleep(Duration::from_secs(10u64));
        let w_end = SystemTime::now();
        must(
            w_end.duration_since_epoch() - w_start.duration_since_epoch() == Duration::from_millis(12500u64),
            "fake sleep advances wall clock"
        );
        start.elapsed()
    });
    must(sim_dt == Duration::from_millis(12500u64), "fake sleep advances monotonic clock");

    // Real OS Clock + Sleep under run_host
    run_host({
        let s = Instant::now();
        sleep_ms(15u64);
        let el = s.elapsed();
        must(el >= Duration::from_millis(15u64) and { el < Duration::from_secs(10u64) }, "real sleep_ms");
        let epoch_dur = SystemTime::now().duration_since_epoch();
        must(epoch_dur.as_secs() > 1700000000u64, "real SystemTime epoch");
    });

    println("TIME_DAILY_OK")
}
EOF
run_case "time_daily" "TIME_DAILY_OK"

# =============================================================================
# 4. std::channel & std::sync::mpsc — Futex MPSC Channels + MT Stress + for(rx)
# =============================================================================
echo "=== [4] std::channel & std::sync::mpsc (MT stress, backpressure, for(rx), 0 leaks) ==="
cat > "$WORK/channel_daily.glorious" <<'EOF'
use std::sync::mpsc::{
    channel, sync_channel, Sender, Receiver, RecvError, TryRecvError,
    RecvTimeoutError, TrySendError
};
use std::sync::mpsc;
use std::thread::{spawn_os, join_os};
use std::time::{Duration, sleep_ms};
use std::host::{run_host};

fn must(cond: Bool, msg: &str) { if(not(cond)) { abort(msg) }; }

fn main() {
    // 1. Type identity between std::channel, std::sync::mpsc, and std::sync
    {
        let (tx, rx): (mpsc::Sender<String>, std::sync::Receiver<String>) = channel();
        must(rx.try_recv() == Err(TryRecvError::Empty), "empty try_recv");
        must(tx.send(String::from("alpha")).is_ok(), "send alpha");
        must(tx.send(String::from("beta")).is_ok(), "send beta");
        must(rx.len() == 2usize and { not(rx.is_empty()) }, "rx len 2");
        must(rx.try_recv().unwrap().as_str() == "alpha", "try_recv alpha");
        must(rx.recv().unwrap().as_str() == "beta", "recv beta");
        discard(tx);
        must(rx.try_recv() == Err(TryRecvError::Disconnected), "try_recv disconnected");
        must(rx.recv().is_err(), "recv disconnected");
    };

    // 2. Disconnected receiver returns Err(val) without losing owned payload + 0 leaks
    {
        let (tx, rx) = channel<String>();
        must(tx.send(String::from("unread_1")).is_ok(), "send unread_1");
        must(tx.send(String::from("unread_2")).is_ok(), "send unread_2");
        // Drop receiver with 2 unread heap Strings still buffered!
        discard(rx);
        match(tx.send(String::from("returned_payload"))) {
            Ok(_) => abort("expected Err on disconnected send"),
            Err(returned) => must(returned.as_str() == "returned_payload", "Err(val) preserves value")
        }
    };

    // 3. Drop senders first while unread heap Strings remain, then drop receiver -> 0 leaks
    {
        let (tx, rx) = channel<Vec<u8>>();
        for(0..10) { i =>
            let mut v: Vec<u8> = Vec::new();
            Vec::push(&mut v, i as u8);
            Vec::push(&mut v, 99u8);
            must(tx.send(v).is_ok(), "send vec")
        };
        discard(tx);
        discard(rx)
    };

    // 4. Direct `for(rx)` Each iteration + `for(&rx)` + Iterator + early break (with unread items!)
    {
        let (tx, rx) = channel<i64>();
        for(1..11) { i => must(tx.send(i).is_ok(), "send 1..10") };
        discard(tx);
        let mut total = 0i64;
        for(rx) { msg => total = total + msg };
        must(total == 55i64, "for(rx) sum == 55")
    };
    {
        let (tx, rx) = channel<String>();
        for(0..5) { i => must(tx.send(String::from("item_") + i.to_string().as_str()).is_ok(), "send str") };
        discard(tx);
        let mut seen = 0i64;
        for(rx) { s =>
            seen = seen + 1;
            if(s.as_str() == "item_2") { break(()) };
        };
        must(seen == 3i64, "for(rx) early break leaves unread Strings cleanly dropped")
    };
    {
        let (tx, mut rx) = channel<i64>();
        must(tx.send(10).is_ok(), "iter send 10");
        must(tx.send(20).is_ok(), "iter send 20");
        discard(tx);
        must(rx.next() == Some(10), "Iterator::next 10");
        must(rx.next() == Some(20), "Iterator::next 20");
        must(rx.next().is_none(), "Iterator::next None")
    };

    // 5. Multi-threaded MPSC stress test: 4 OS producer threads x 2,000 owned messages = 8,000
    {
        let (tx, rx) = channel<(i64, String)>();
        let mut handles = Vec::new();
        for(0..4) { tid =>
            let my_tx = tx.clone();
            let h = spawn_os(fn() -> i64 / {Console} {
                for(0..2000) { k =>
                    let val = tid * 2000 + k;
                    let label = String::from("p") + tid.to_string().as_str();
                    if(my_tx.send((val, label)).is_err()) { abort("mt send failed") };
                };
                2000
            });
            Vec::push(&mut handles, h)
        };
        // Drop original sender so `for(rx)` terminates once all 4 workers finish!
        discard(tx);

        let mut count = 0i64;
        let mut sum = 0i64;
        for(rx) { pair =>
            let (v, s) = pair;
            if(s.len() < 2usize) { abort("corrupt string payload") };
            sum = sum + v;
            count = count + 1
        };
        for(handles) { h => must(join_os(h) == 2000, "mt worker count") };
        // Sum of 0..7999 = 7999 * 8000 / 2 = 31996000
        must(count == 8000 and { sum == 31996000 }, "mt unbounded 8000 messages sum")
    };

    // 6. Bounded sync_channel(4) backpressure stress test: 4 OS threads x 500 = 2,000 messages
    {
        let (tx, rx) = sync_channel<i64>(4usize);
        // Verify try_send fills capacity 4 then returns Full
        for(0..4) { i => must(tx.try_send(i).is_ok(), "try_send within cap") };
        match(tx.try_send(999)) {
            Err(TrySendError::Full(v)) => must(v == 999, "try_send Full returns value"),
            _ => abort("expected Full")
        };
        for(0..4) { i => must(rx.recv().unwrap() == i, "drain prefill") };

        let mut handles = Vec::new();
        for(0..4) { tid =>
            let my_tx = tx.clone();
            let h = spawn_os(fn() -> i64 / {Console} {
                for(0..500) { k =>
                    let v = tid * 500 + k;
                    if(my_tx.send(v).is_err()) { abort("bounded send failed") };
                };
                500
            });
            Vec::push(&mut handles, h)
        };
        discard(tx);

        let mut count = 0i64;
        let mut sum = 0i64;
        for(rx) { v =>
            sum = sum + v;
            count = count + 1
        };
        for(handles) { h => must(join_os(h) == 500, "bounded worker count") };
        // Sum of 0..1999 = 1999 * 2000 / 2 = 1999000
        must(count == 2000 and { sum == 1999000 }, "mt bounded 2000 messages sum")
    };

    // 7. Rendezvous sync_channel(0) cross-thread handoff
    {
        let (tx, rx) = sync_channel<String>(0usize);
        let h = spawn_os(fn() -> i64 / {Console} {
            if(tx.send(String::from("rendezvous_ok")).is_err()) { abort("rendezvous send") };
            1
        });
        let got = rx.recv().unwrap();
        must(got.as_str() == "rendezvous_ok", "rendezvous payload");
        must(join_os(h) == 1, "rendezvous join")
    };

    // 8. recv_timeout: timeout on idle + prompt wakeup on delayed send
    {
        let (tx, rx) = channel<i64>();
        must(rx.recv_timeout(Duration::from_millis(20u64)) == Err(RecvTimeoutError::Timeout), "recv_timeout expires");

        let tx2 = tx.clone();
        let h = spawn_os(fn() -> i64 / {Console} {
            run_host({ sleep_ms(25u64) });
            if(tx2.send(777).is_err()) { abort("delayed send") };
            1
        });
        must(rx.recv_timeout(Duration::from_millis(1000u64)) == Ok(777), "recv_timeout receives delayed");
        must(join_os(h) == 1, "delayed sender join");
        discard(tx);
        must(rx.recv_timeout(Duration::from_millis(100u64)) == Err(RecvTimeoutError::Disconnected), "recv_timeout disconnected")
    };

    println("CHANNEL_DAILY_OK")
}
EOF
run_case "channel_daily" "CHANNEL_DAILY_OK"

echo "=== [4b] Compile-fail checks: !ThreadSafe channel rejection ==="
cat > "$WORK/cf_channel_sender_not_threadsafe.glorious" <<'EOF'
use std::sync::mpsc::{channel};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let (tx, _rx) = channel<*mut i64>();
    let h = spawn_os(fn() -> i64 / {Console} { let _ = tx; 1 });
    join_os(h)
}
EOF
expect_reject "cf_channel_sender_not_threadsafe" "$WORK/cf_channel_sender_not_threadsafe.glorious" "ThreadSafe"

cat > "$WORK/cf_channel_receiver_not_threadsafe.glorious" <<'EOF'
use std::sync::mpsc::{channel};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let (_tx, rx) = channel<*mut i64>();
    let h = spawn_os(fn() -> i64 / {Console} { let _ = rx; 1 });
    join_os(h)
}
EOF
expect_reject "cf_channel_receiver_not_threadsafe" "$WORK/cf_channel_receiver_not_threadsafe.glorious" "ThreadSafe"

# =============================================================================
# 5. std::fs — Directory traversal & daily-driver helpers
# =============================================================================
echo "=== [5] std::fs (read_dir, DirEntry, create_dir_all, remove_dir_all, helpers) ==="
cat > "$WORK/fs_daily.glorious" <<'EOF'
use std::host::{run_host};
use std::fs::{
    create_dir_all, remove_dir_all, read_dir, read_dir_recursive, DirEntry,
    exists, path_exists, is_file, is_dir, write_str, append_str, read_to_string, copy_file
};
use std::path::{PathBuf};

fn must(cond: Bool, msg: &str) { if(not(cond)) { abort(msg) }; }

fn main() {
    run_host({
        let root = PathBuf::from("/tmp/glorious-daily-driver-fs-test");
        discard(remove_dir_all(root.as_str()));

        let sub = root.join("alpha").join("beta");
        must(create_dir_all(sub.as_str()).is_ok(), "create_dir_all nested");
        must(create_dir_all(sub.as_str()).is_ok(), "create_dir_all idempotent");
        must(exists(sub.as_str()).unwrap() and { path_exists(sub.as_str()) }, "dir exists");
        must(is_dir(sub.as_str()) and { not(is_file(sub.as_str())) }, "is_dir true, is_file false");

        let f1 = root.join("hello.txt");
        must(write_str(f1.as_str(), "Hello").is_ok(), "write_str");
        must(append_str(f1.as_str(), ", Glorious!").is_ok(), "append_str");
        must(read_to_string(f1.as_str()).unwrap().as_str() == "Hello, Glorious!", "read_to_string");
        must(is_file(f1.as_str()) and { not(is_dir(f1.as_str())) }, "is_file true, is_dir false");

        let f2 = sub.join("copied.txt");
        let nbytes = copy_file(f1.as_str(), f2.as_str()).unwrap();
        must(nbytes == 16u64, "copy_file len 16");
        must(read_to_string(f2.as_str()).unwrap().as_str() == "Hello, Glorious!", "copied content");

        // Structured read_dir + DirEntry methods
        let entries = read_dir(root.as_str()).unwrap();
        must(entries.len() == 2usize, "read_dir 2 top entries");
        // Sorted by bytes: "alpha" (dir), "hello.txt" (file)
        must(entries[0].name() == "alpha" and { entries[0].is_dir() } and { not(entries[0].is_file()) }, "entry 0 alpha dir");
        must(entries[1].name() == "hello.txt" and { entries[1].is_file() } and { not(entries[1].is_dir()) }, "entry 1 hello.txt file");
        must(entries[1].path_str() == f1.as_str(), "entry 1 path_str");
        must(eq(&entries[0], &clone(&entries[0])), "DirEntry Eq + Clone");

        // Recursive traversal
        let all = read_dir_recursive(root.as_str()).unwrap();
        must(all.len() == 4usize, "read_dir_recursive 4 entries");
        must(all[0].name() == "alpha" and { all[0].is_dir() }, "rec 0 alpha");
        must(all[1].name() == "beta" and { all[1].is_dir() }, "rec 1 beta");
        must(all[2].name() == "copied.txt" and { all[2].is_file() }, "rec 2 copied.txt");
        must(all[3].name() == "hello.txt" and { all[3].is_file() }, "rec 3 hello.txt");

        // Cleanup with remove_dir_all
        must(remove_dir_all(root.as_str()).is_ok(), "remove_dir_all");
        must(not(path_exists(root.as_str())) and { not(is_dir(root.as_str())) } and { not(is_file(f1.as_str())) }, "cleaned up");
    });

    println("FS_DAILY_OK")
}
EOF
run_case "fs_daily" "FS_DAILY_OK"

echo ""
echo "=== Daily-Driver Stdlib Summary: PASS=$PASS FAIL=$FAIL ==="
if [ "$FAIL" -ne 0 ]; then
    exit 1
fi
