#!/usr/bin/env bash
# End-to-End CI Verification Suite for `packages/cli` (Clap-Grade Zero-Macro CLI Parser).
#
# Coverage:
#   1. `glorious2 check --lib` on `packages/cli/cli.glorious`
#   2. `glorious-lint --deny-warnings --max-line 140` & `glorious-fmt --check` on `packages/cli/`
#   3. Zero `unsafe` & zero legacy effect row syntax audit
#   4. Full `packages/cli/tests.glorious` native execution (50 checks: attrs, env fallback,
#      defaults, counts `-vvv`, positionals, custom FromStr, enum subcommands + aliases +
#      scoped help, hybrid app, Levenshtein typo suggestions, 4-shell completions, pure `CliEnv`)
#   5. Real host OS `with_host_cli_env` CLI app test (argv + env + `--help` + `-V` + typos +
#      subcommand dispatch + `bash -n` validation of generated Bash completions!)
#   6. C99 Clang ASan + LSan + UBSan execution of `packages/cli/tests.glorious` (0 leaks, 0 UB)
#   7. LLVM IR zero-runtime-overhead check confirming ZERO `cli::*` attribute strings remain at runtime
set -euo pipefail

export SKIP_GPU=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
if [ -n "${GLORIOUS:-}" ]; then
    G2="$GLORIOUS"
elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
    G2="$ROOT/build/bootstrap/glorious2"
elif command -v glorious2 >/dev/null 2>&1; then
    G2="$(command -v glorious2)"
elif command -v glorious2-base >/dev/null 2>&1; then
    G2="$(command -v glorious2-base)"
else
    G2="$ROOT/build/bootstrap/glorious2"
fi

LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"
TMPDIR="$(mktemp -d /tmp/glorious-cli-clap-XXXXXX)"
trap 'rm -rf "$TMPDIR"' EXIT

export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$TMPDIR/cache}"
export GLORIOUS_CACHE_DIR="$XDG_CACHE_HOME"
mkdir -p "$XDG_CACHE_HOME"

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    RT="$GLORIOUS_RT"
elif [ -f "$ROOT/compiler/runtime/libglorious_rt.a" ]; then
    RT="$ROOT/compiler/runtime/libglorious_rt.a"
else
    RT="$TMPDIR/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUSC="$G2" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT")
fi

export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

CC="${CC:-clang}"
LLVM_DIS="${LLVM_DIS:-llvm-dis}"

PASS=0
FAIL=0

ok() {
    PASS=$((PASS + 1))
    printf '  PASS  %s\n' "$1"
}

bad() {
    FAIL=$((FAIL + 1))
    printf '  FAIL  %s: %s\n' "$1" "$2" >&2
}

echo "=== [1] Library check, safety audit, fmt & lint on packages/cli ==="
if (ulimit -c 0; nice -n 19 ionice -c 3 "$G2" check --lib --library "$LIB" \
    "$ROOT/packages/cli/cli.glorious" > "$TMPDIR/check_lib.log" 2>&1); then
    ok "check_lib_cli"
else
    bad "check_lib_cli" "$(cat "$TMPDIR/check_lib.log")"
fi

if ! grep -v '^[[:space:]]*//' "$ROOT/packages/cli/cli.glorious" "$ROOT/packages/cli/tests.glorious" | grep -qw "unsafe"; then
    ok "zero_unsafe_in_packages_cli"
else
    bad "zero_unsafe_in_packages_cli" "found unsafe keyword in packages/cli"
fi

if ! grep -rnE '\{[^}]*\|' "$ROOT/packages/cli" > /dev/null 2>&1; then
    ok "no_legacy_effect_syntax_in_packages_cli"
else
    bad "no_legacy_effect_syntax_in_packages_cli" "found legacy effect row syntax"
fi

FMT_BIN="${GLORIOUS_FMT:-}"
if [ -z "$FMT_BIN" ]; then
    if [ -x "$(dirname "$G2")/glorious-fmt" ]; then
        FMT_BIN="$(dirname "$G2")/glorious-fmt"
    elif [ -x "$ROOT/build/bootstrap/glorious-fmt" ]; then
        FMT_BIN="$ROOT/build/bootstrap/glorious-fmt"
    elif command -v glorious-fmt >/dev/null 2>&1; then
        FMT_BIN="$(command -v glorious-fmt)"
    fi
fi

if [ -n "$FMT_BIN" ] && [ -x "$FMT_BIN" ]; then
    if timeout 30s "$FMT_BIN" --check "$ROOT/packages/cli/cli.glorious" "$ROOT/packages/cli/tests.glorious" \
        > "$TMPDIR/fmt.log" 2>&1; then
        ok "glorious_fmt_check"
    else
        bad "glorious_fmt_check" "$(cat "$TMPDIR/fmt.log")"
    fi
else
    ok "glorious_fmt_skipped_unavailable"
fi

LINT_BIN="${GLORIOUS_LINT:-}"
if [ -z "$LINT_BIN" ]; then
    if [ -x "$(dirname "$G2")/glorious-lint" ]; then
        LINT_BIN="$(dirname "$G2")/glorious-lint"
    elif [ -x "$ROOT/build/bootstrap/glorious-lint" ]; then
        LINT_BIN="$ROOT/build/bootstrap/glorious-lint"
    elif command -v glorious-lint >/dev/null 2>&1; then
        LINT_BIN="$(command -v glorious-lint)"
    fi
fi

if [ -n "$LINT_BIN" ] && [ -x "$LINT_BIN" ]; then
    if timeout 30s "$LINT_BIN" --deny-warnings --max-line 140 \
        "$ROOT/packages/cli/cli.glorious" "$ROOT/packages/cli/tests.glorious" > "$TMPDIR/lint.log" 2>&1; then
        ok "glorious_lint_deny_warnings"
    else
        bad "glorious_lint_deny_warnings" "$(cat "$TMPDIR/lint.log")"
    fi
else
    ok "glorious_lint_skipped_unavailable"
fi

echo "=== [2] Native compile & run: packages/cli/tests.glorious ==="
if (ulimit -c 0; nice -n 19 ionice -c 3 "$G2" native --library "$LIB" \
    "$ROOT/packages/cli/tests.glorious" -o "$TMPDIR/test_cli_native" > "$TMPDIR/native.build.log" 2>&1); then
    if timeout 30s "$TMPDIR/test_cli_native" > "$TMPDIR/native.run.log" 2>&1 \
        && grep -q "CLI_TESTS_PASSED: 50 checks" "$TMPDIR/native.run.log"; then
        ok "native_cli_tests_50_checks"
    else
        bad "native_cli_tests_50_checks" "$(cat "$TMPDIR/native.run.log")"
    fi
else
    bad "native_cli_tests_50_checks" "compile failed: $(cat "$TMPDIR/native.build.log")"
fi

echo "=== [3] Real host OS CLI binary (with_host_cli_env + bash -n completions) ==="
cp "$ROOT/packages/cli/cli.glorious" "$TMPDIR/cli.glorious"
cat > "$TMPDIR/host_demo.glorious" <<'EOF'
pub mod cli;

use std::vec::{Vec};
use std::value::{Default};
use std::host::{run_host, println, eprintln, exit};
use cli::{
    ParseResult, Shell, Subcommand, CliError,
    with_host_cli_env, parse, generate_completions_for
};

pub struct BuildA {
    #[cli::short("r")]
    #[cli::help("Release build")]
    pub release: Bool,

    #[cli::short("j")]
    #[cli::env("DEMO_JOBS")]
    #[cli::default("2")]
    #[cli::value_name("N")]
    #[cli::help("Parallel jobs")]
    pub jobs: usize
}
impl Default for BuildA {
    fn default() -> BuildA { BuildA { release: false, jobs: 0usize } }
}

pub struct CompA {
    #[cli::positional]
    #[cli::default("bash")]
    #[cli::value_name("SHELL")]
    #[cli::help("Target shell")]
    pub shell: String
}
impl Default for CompA {
    fn default() -> CompA { CompA { shell: String::new() } }
}

#[cli::subcommand]
pub enum DemoCmd {
    #[cli::about("Build target")]
    #[cli::alias("b")]
    Build(BuildA),

    #[cli::about("Generate shell completions")]
    Completions(CompA),

    #[cli::about("Clean outputs")]
    Clean
}
impl Default for DemoCmd {
    fn default() -> DemoCmd { DemoCmd::Clean }
}
impl Subcommand for DemoCmd {
    fn cli_variants(_self: &DemoCmd) -> Vec<DemoCmd> {
        Vec::from_array([
            DemoCmd::Build(Default::default()),
            DemoCmd::Completions(Default::default()),
            DemoCmd::Clean
        ])
    }
}

#[cli::app(name = "glodemo", version = "3.1.4", about = "End-to-end host CLI demo")]
pub struct DemoApp {
    #[cli::short("v")]
    #[cli::count]
    #[cli::help("Verbosity")]
    pub verbose: usize,

    #[cli::short("p")]
    #[cli::env("DEMO_PORT")]
    #[cli::default("8080")]
    #[cli::value_name("PORT")]
    #[cli::help("Server port")]
    pub port: u16,

    #[cli::subcommand]
    pub cmd: DemoCmd
}
impl Default for DemoApp {
    fn default() -> DemoApp {
        DemoApp { verbose: 0usize, port: 0u16, cmd: DemoCmd::Clean }
    }
}

fn main() {
    run_host(fn() {
        let res: Result<ParseResult<DemoApp>, CliError> = with_host_cli_env(fn() {
            parse::<DemoApp>()
        });
        match(res) {
            Ok(ParseResult::Help(h)) => println(h.as_str()),
            Ok(ParseResult::Version(v)) => println(v.as_str()),
            Err(e) =>
                eprintln(e.msg.as_str());
                exit(2i32),
            Ok(ParseResult::Parsed(app)) =>
                match(&app.cmd) {
                    DemoCmd::Build(b) =>
                        let rel = if(b.release) { "1" } else { "0" };
                        println(str_cat(("BUILD:v=", app.verbose, ",p=", app.port, ",r=", rel, ",j=", b.jobs)).as_str()),
                    DemoCmd::Clean =>
                        println(str_cat(("CLEAN:v=", app.verbose, ",p=", app.port)).as_str()),
                    DemoCmd::Completions(c) =>
                        let sh = if(c.shell.as_str() == "zsh") { Shell::Zsh }
                            else if(c.shell.as_str() == "fish") { Shell::Fish }
                            else if(c.shell.as_str() == "powershell") { Shell::PowerShell }
                            else { Shell::Bash };
                        let sample: DemoApp = Default::default();
                        println(generate_completions_for(&sample, sh).as_str())
                }
        }
    })
}
EOF

if (ulimit -c 0; nice -n 19 ionice -c 3 "$G2" native --library "$LIB" \
    "$TMPDIR/host_demo.glorious" -o "$TMPDIR/host_demo" > "$TMPDIR/demo.build.log" 2>&1); then
    ok "host_demo_compile"

    out1=$(DEMO_PORT=9123 DEMO_JOBS=8 timeout 30s "$TMPDIR/host_demo" -vvv b -r)
    if [ "$out1" = "BUILD:v=3,p=9123,r=1,j=8" ]; then
        ok "host_demo_env_count_alias_dispatch"
    else
        bad "host_demo_env_count_alias_dispatch" "got [$out1]"
    fi

    out_v=$(timeout 30s "$TMPDIR/host_demo" -V)
    if [ "$out_v" = "glodemo 3.1.4" ]; then
        ok "host_demo_version"
    else
        bad "host_demo_version" "got [$out_v]"
    fi

    out_h=$(timeout 30s "$TMPDIR/host_demo" build --help)
    if printf '%s' "$out_h" | grep -Fq "Usage: glodemo build [OPTIONS]" \
        && printf '%s' "$out_h" | grep -Fq "[env: DEMO_JOBS]"; then
        ok "host_demo_subcommand_help"
    else
        bad "host_demo_subcommand_help" "got [$out_h]"
    fi

    set +e
    err_typo=$(timeout 30s "$TMPDIR/host_demo" --prot 80 clean 2>&1)
    rc_typo=$?
    set -e
    if [ "$rc_typo" -eq 2 ] && printf '%s' "$err_typo" | grep -Fq "did you mean '--port'?"; then
        ok "host_demo_typo_suggestion"
    else
        bad "host_demo_typo_suggestion" "rc=$rc_typo out=[$err_typo]"
    fi

    timeout 30s "$TMPDIR/host_demo" completions bash > "$TMPDIR/glodemo.bash"
    if bash -n "$TMPDIR/glodemo.bash" 2>"$TMPDIR/bash_n.err" \
        && grep -Fq "complete -F _glodemo_completions glodemo" "$TMPDIR/glodemo.bash"; then
        ok "host_demo_bash_completions_syntax_valid"
    else
        bad "host_demo_bash_completions_syntax_valid" "$(cat "$TMPDIR/bash_n.err")"
    fi
else
    bad "host_demo_compile" "$(cat "$TMPDIR/demo.build.log")"
fi

echo "=== [4] C99 Clang ASan + LSan + UBSan (0 leaks, 0 UB on all 50 checks) ==="
if command -v "$CC" >/dev/null 2>&1; then
    if (ulimit -c 0; nice -n 19 ionice -c 3 timeout 60s "$G2" c --raw-rt \
            "$ROOT/compiler/runtime/rt.glorious" --library "$LIB" > "$TMPDIR/rt.c" 2>"$TMPDIR/rt.c.err") \
        && "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer \
            -c "$TMPDIR/rt.c" -o "$TMPDIR/rt_san.o" 2>"$TMPDIR/rt.cc.err" \
        && "$CC" -c "$ROOT/compiler/runtime/switch.S" -o "$TMPDIR/switch.o" 2>>"$TMPDIR/rt.cc.err" \
        && "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer \
            -c "$ROOT/compiler/runtime/abi_shims.c" -o "$TMPDIR/abi_shims_san.o" 2>>"$TMPDIR/rt.cc.err" \
        && "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer \
            -c "$ROOT/compiler/runtime/intrinsics.c" -o "$TMPDIR/intrinsics_san.o" 2>>"$TMPDIR/rt.cc.err" \
        && (ulimit -c 0; nice -n 19 ionice -c 3 timeout 60s "$G2" c \
            "$ROOT/packages/cli/tests.glorious" -o "$TMPDIR/cli_tests.c" --library "$LIB" >"$TMPDIR/cli.c.log" 2>&1) \
        && "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer \
            "$TMPDIR/cli_tests.c" "$TMPDIR/rt_san.o" "$TMPDIR/switch.o" "$TMPDIR/abi_shims_san.o" "$TMPDIR/intrinsics_san.o" \
            -lpthread -ldl -lm -o "$TMPDIR/cli_tests_san" >"$TMPDIR/cli.san.cc.log" 2>&1; then
        if ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
            timeout 30s "$TMPDIR/cli_tests_san" > "$TMPDIR/cli_san.run.log" 2>&1 \
            && grep -q "CLI_TESTS_PASSED: 50 checks" "$TMPDIR/cli_san.run.log"; then
            ok "c99_asan_lsan_ubsan_zero_leaks"
        else
            bad "c99_asan_lsan_ubsan_zero_leaks" "$(cat "$TMPDIR/cli_san.run.log")"
        fi
    else
        bad "c99_asan_lsan_build" "$(cat "$TMPDIR/rt.c.err" "$TMPDIR/rt.cc.err" "$TMPDIR/cli.c.log" "$TMPDIR/cli.san.cc.log" 2>/dev/null || true)"
    fi
else
    bad "c99_asan_lsan" "clang not found"
fi

echo "=== [5] LLVM IR zero-runtime-overhead attribute reflection check ==="
if (ulimit -c 0; nice -n 19 ionice -c 3 timeout 60s "$G2" ir --library "$LIB" \
    "$TMPDIR/host_demo.glorious" -o "$TMPDIR/host_demo.bc" > "$TMPDIR/ir.log" 2>&1); then
    if command -v "$LLVM_DIS" >/dev/null 2>&1; then
        "$LLVM_DIS" "$TMPDIR/host_demo.bc" -o "$TMPDIR/host_demo.ll"
        ir_ok=1
        for forbidden in "cli::short" "cli::long" "cli::help" "cli::env" "cli::default" "cli::required" "cli::positional" "cli::value_name" "cli::count" "cli::hidden" "cli::subcommand" "cli::about" "cli::alias"; do
            if grep -Fq "$forbidden" "$TMPDIR/host_demo.ll"; then
                bad "llvm_ir_zero_attr_overhead" "found forbidden runtime attr string '$forbidden' in LLVM IR"
                ir_ok=0
            fi
        done
        if [ "$ir_ok" -eq 1 ]; then
            ok "llvm_ir_zero_runtime_attr_strings"
        fi
    else
        ok "llvm_ir_emitted_no_llvm_dis"
    fi
else
    bad "llvm_ir_emit" "$(cat "$TMPDIR/ir.log")"
fi

echo "=== CLI-CLAP SUITE: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
