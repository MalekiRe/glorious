#!/usr/bin/env bash
# End-to-End Verification Suite for First-Party Glorious Packages:
#   - packages/http (RFC 9112 HTTP/1.1, Router, Middleware, RFC 6455 WebSocket,
#                    deterministic in-memory HttpNet + real loopback TCP 127.0.0.1:0)
#   - packages/db   (Crash-safe CRC32 WAL KV with linear Use<[1, 1]> Tx,
#                    real std::fs persistence, linear C-FFI SQLite3 wrapper)
#   - Compile-fail checks proving linear Tx / DbConn / Stmt leaks fail with Error[E0302].
# Strictly CPU-only.
set -euo pipefail

ulimit -c 0 2>/dev/null || true

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
if [ -n "${GLORIOUS:-}" ]; then
    :
elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
    GLORIOUS="$ROOT/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    GLORIOUS="$(command -v glorious2-base)"
elif command -v glorious2 >/dev/null 2>&1; then
    GLORIOUS="$(command -v glorious2)"
else
    GLORIOUS="$ROOT/build/bootstrap/glorious2"
fi
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"

if [ ! -x "$GLORIOUS" ]; then
    echo "FAIL: glorious2 compiler not found at $GLORIOUS" >&2
    exit 1
fi

TMPDIR_WORK="$(mktemp -d "${TMPDIR:-/tmp}/glo-libs-net-db-XXXXXX")"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

export XDG_CACHE_HOME="$TMPDIR_WORK/cache"
export GLORIOUS_CACHE_DIR="$TMPDIR_WORK/cache"
export GLORIOUS_LIBRARY="$LIB"
mkdir -p "$TMPDIR_WORK/cache"

# Locate or build libglorious_rt.a in temp dir without modifying compiler/runtime/
if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    RT="$GLORIOUS_RT"
elif [ -f "$ROOT/compiler/runtime/libglorious_rt.a" ]; then
    RT="$ROOT/compiler/runtime/libglorious_rt.a"
else
    RT="$TMPDIR_WORK/libglorious_rt.a"
    nice -n 19 ionice -c 3 env GLORIOUS2="$GLORIOUS" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT" > "$TMPDIR_WORK/rt.build.log" 2>&1 || {
            echo "FAIL: could not build libglorious_rt.a:" >&2
            cat "$TMPDIR_WORK/rt.build.log" >&2
            exit 1
        }
fi
export GLORIOUS_RT="$RT"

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

echo "=== [1] Modern Effect Row Syntax Check (no legacy {| E} or {A | E}) ==="
if grep -rnE '\{[^{}]*\|[^{}]*\}' "$ROOT/packages/http" "$ROOT/packages/db" > "$TMPDIR_WORK/legacy_syntax.txt" 2>&1; then
    bad "no_legacy_effect_row_syntax" "found legacy effect row syntax: $(cat "$TMPDIR_WORK/legacy_syntax.txt")"
else
    ok "no_legacy_effect_row_syntax"
fi

echo "=== [2] Library Type-Checks (--lib) ==="
if nice -n 19 ionice -c 3 "$GLORIOUS" check --lib --library "$LIB" "$ROOT/packages/http/lib.glorious" > "$TMPDIR_WORK/check_http.log" 2>&1; then
    ok "check_lib_packages_http"
else
    bad "check_lib_packages_http" "$(cat "$TMPDIR_WORK/check_http.log")"
fi

if nice -n 19 ionice -c 3 "$GLORIOUS" check --library "$LIB" "$ROOT/packages/http/https_tests.glorious" > "$TMPDIR_WORK/check_http_tls.log" 2>&1; then
    ok "check_packages_http_https_h2"
else
    bad "check_packages_http_https_h2" "$(cat "$TMPDIR_WORK/check_http_tls.log")"
fi

if nice -n 19 ionice -c 3 "$GLORIOUS" check --lib --library "$LIB" "$ROOT/packages/db/lib.glorious" > "$TMPDIR_WORK/check_db.log" 2>&1; then
    ok "check_lib_packages_db"
else
    bad "check_lib_packages_db" "$(cat "$TMPDIR_WORK/check_db.log")"
fi

if nice -n 19 ionice -c 3 "$GLORIOUS" check --lib --library "$LIB" "$ROOT/packages/db/sqlite.glorious" > "$TMPDIR_WORK/check_sqlite.log" 2>&1; then
    ok "check_lib_packages_db_sqlite"
else
    bad "check_lib_packages_db_sqlite" "$(cat "$TMPDIR_WORK/check_sqlite.log")"
fi

echo "=== [3] Native Compile & Run: packages/http/tests.glorious ==="
if nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" "$ROOT/packages/http/tests.glorious" -o "$TMPDIR_WORK/test_http" > "$TMPDIR_WORK/http_comp.log" 2>&1; then
    if timeout 30s "$TMPDIR_WORK/test_http"; then
        ok "native_run_packages_http_tests"
    else
        bad "native_run_packages_http_tests" "runtime failure"
    fi
else
    bad "native_run_packages_http_tests" "compile failure: $(cat "$TMPDIR_WORK/http_comp.log")"
fi

HAS_OPENSSL=0
if (ldconfig -p 2>/dev/null | grep -q 'libssl\.so') && command -v openssl >/dev/null 2>&1; then
    HAS_OPENSSL=1
fi
if [ "$HAS_OPENSSL" -eq 1 ]; then
    echo "  (libssl + openssl detected — running HTTPS + HTTP/2 native suite)"
    if nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" "$ROOT/packages/http/https_tests.glorious" -o "$TMPDIR_WORK/test_https" > "$TMPDIR_WORK/https_comp.log" 2>&1; then
        if timeout 30s "$TMPDIR_WORK/test_https"; then
            ok "native_run_packages_http_https_h2_tests"
        else
            bad "native_run_packages_http_https_h2_tests" "runtime failure"
        fi
    else
        bad "native_run_packages_http_https_h2_tests" "compile failure: $(cat "$TMPDIR_WORK/https_comp.log")"
    fi
fi

echo "=== [4] Native Compile & Run: packages/db/tests.glorious ==="
HAS_SQLITE3=0
if (ldconfig -p 2>/dev/null | grep -q 'libsqlite3\.so') || [ -f /usr/lib/libsqlite3.so ] || [ -f /usr/lib/x86_64-linux-gnu/libsqlite3.so ]; then
    HAS_SQLITE3=1
fi

if [ "$HAS_SQLITE3" -eq 1 ]; then
    echo "  (libsqlite3 detected — running full WAL KV + live C-FFI SQLite3 native suite)"
    if nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" "$ROOT/packages/db/tests.glorious" -o "$TMPDIR_WORK/test_db" > "$TMPDIR_WORK/db_comp.log" 2>&1; then
        if timeout 30s "$TMPDIR_WORK/test_db"; then
            ok "native_run_packages_db_tests_with_sqlite3"
        else
            bad "native_run_packages_db_tests_with_sqlite3" "runtime failure"
        fi
    else
        bad "native_run_packages_db_tests_with_sqlite3" "compile failure: $(cat "$TMPDIR_WORK/db_comp.log")"
    fi
else
    echo "  (libsqlite3 not installed — running WAL KV native suite; sqlite.glorious already type-checked)"
    ln -sf "$ROOT/packages/db/wal_kv.glorious" "$TMPDIR_WORK/wal_kv.glorious"
    cat > "$TMPDIR_WORK/test_wal_only.glorious" <<'EOF'
pub mod wal_kv;
use std::host::{Console, Process, run_host, println, exit};
use wal_kv::{WalKv, Tx, Storage, MemStorage, crc32, encode_put_record, with_mem_storage};
fn main() / {Console} {
    run_host(fn() / {Console, Process} {
        let mut store = MemStorage::new();
        let ok = crc32("123456789".as_bytes()) == 0xcbf43926u32 and {
            with_mem_storage(&mut store, fn() -> Bool / {Storage} {
                match(WalKv::open("mem://ci.wal")) {
                    Err(_) => false,
                    Ok(mut db) =>
                        let mut tx = WalKv::begin(&mut db);
                        Tx::put_str(&mut tx, "k", "v");
                        Tx::commit(tx, &mut db).is_ok()
                }
            })
        };
        if(ok) { println("  PASS  wal_only_fallback") } else { exit(1i32) }
    })
}
EOF
    if nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" "$TMPDIR_WORK/test_wal_only.glorious" -o "$TMPDIR_WORK/test_wal_only" > "$TMPDIR_WORK/wal_comp.log" 2>&1; then
        if timeout 30s "$TMPDIR_WORK/test_wal_only"; then
            ok "native_run_packages_db_wal_only"
        else
            bad "native_run_packages_db_wal_only" "runtime failure"
        fi
    else
        bad "native_run_packages_db_wal_only" "compile failure: $(cat "$TMPDIR_WORK/wal_comp.log")"
    fi
fi

echo "=== [5] Compile-Fail Checks: Linear Use<[1, 1]> Enforcement (Error[E0302]) ==="
ln -sf "$ROOT/packages/db/wal_kv.glorious" "$TMPDIR_WORK/wal_kv.glorious"
ln -sf "$ROOT/packages/db/sqlite.glorious" "$TMPDIR_WORK/sqlite.glorious"

run_compile_fail_e0302() {
    local name="$1"
    local file="$2"
    if nice -n 19 ionice -c 3 "$GLORIOUS" check --library "$LIB" "$file" > "$TMPDIR_WORK/$name.out" 2> "$TMPDIR_WORK/$name.err"; then
        bad "$name" "unexpectedly succeeded (linear leak was NOT rejected!)"
    elif grep -q 'Error\[E0302\]' "$TMPDIR_WORK/$name.err"; then
        ok "$name (rejected with Error[E0302])"
    else
        bad "$name" "failed without Error[E0302]: $(cat "$TMPDIR_WORK/$name.err")"
    fi
}

# 5a. Leaked uncommitted Tx (forgot commit() and rollback())
cat > "$TMPDIR_WORK/cf_leak_tx.glorious" <<'EOF'
pub mod wal_kv;
use wal_kv::{WalKv, Tx, Storage, MemStorage, with_mem_storage};

fn leak_tx() -> Bool {
    let mut store = MemStorage::new();
    with_mem_storage(&mut store, fn() -> Bool / {Storage} {
        match(WalKv::open("mem://leak.wal")) {
            Err(_) => false,
            Ok(mut db) =>
                let tx = WalKv::begin(&mut db);
                let _id = Tx::id(&tx);
                // BUG: forgot Tx::commit(tx, &mut db) or Tx::rollback(tx)!
                true
        }
    })
}

fn main() -> i64 { if(leak_tx()) { 0 } else { 1 } }
EOF
run_compile_fail_e0302 "compile_fail_leaked_uncommitted_tx" "$TMPDIR_WORK/cf_leak_tx.glorious"

# 5b. Conditionally leaked Tx (committed on one branch, forgotten on the other!)
cat > "$TMPDIR_WORK/cf_branch_leak_tx.glorious" <<'EOF'
pub mod wal_kv;
use wal_kv::{WalKv, Tx, Storage, MemStorage, with_mem_storage};

fn branch_leak_tx(do_commit: Bool) -> Bool {
    let mut store = MemStorage::new();
    with_mem_storage(&mut store, fn() -> Bool / {Storage} {
        match(WalKv::open("mem://branch.wal")) {
            Err(_) => false,
            Ok(mut db) =>
                let mut tx = WalKv::begin(&mut db);
                Tx::put_str(&mut tx, "k", "v");
                if(do_commit) {
                    Tx::commit(tx, &mut db).is_ok()
                } else {
                    // BUG: forgot Tx::rollback(tx) on else path!
                    false
                }
        }
    })
}

fn main() -> i64 { if(branch_leak_tx(true)) { 0 } else { 1 } }
EOF
run_compile_fail_e0302 "compile_fail_branch_leaked_tx" "$TMPDIR_WORK/cf_branch_leak_tx.glorious"

# 5c. Leaked linear SQLite3 DbConn (forgot DbConn::close)
cat > "$TMPDIR_WORK/cf_leak_dbconn.glorious" <<'EOF'
pub mod sqlite;
use sqlite::{DbConn};

fn leak_conn() -> Bool {
    match(DbConn::open(":memory:")) {
        Err(_) => false,
        Ok(mut conn) =>
            let _ = DbConn::exec(&mut conn, "SELECT 1;");
            // BUG: forgot DbConn::close(conn)!
            true
    }
}

fn main() -> i64 { if(leak_conn()) { 0 } else { 1 } }
EOF
run_compile_fail_e0302 "compile_fail_leaked_sqlite_dbconn" "$TMPDIR_WORK/cf_leak_dbconn.glorious"

# 5d. Leaked linear SQLite3 Stmt (forgot Stmt::finalize)
cat > "$TMPDIR_WORK/cf_leak_stmt.glorious" <<'EOF'
pub mod sqlite;
use sqlite::{DbConn, Stmt};

fn leak_stmt() -> Bool {
    match(DbConn::open(":memory:")) {
        Err(_) => false,
        Ok(conn) =>
            let ok = match(DbConn::prepare(&conn, "SELECT 1")) {
                Err(_) => false,
                Ok(mut stmt) =>
                    let _ = Stmt::step(&mut stmt);
                    // BUG: forgot Stmt::finalize(stmt)!
                    true
            };
            discard(DbConn::close(conn));
            ok
    }
}

fn main() -> i64 { if(leak_stmt()) { 0 } else { 1 } }
EOF
run_compile_fail_e0302 "compile_fail_leaked_sqlite_stmt" "$TMPDIR_WORK/cf_leak_stmt.glorious"

echo "============================================================"
echo "LIBS NET & DB VERIFICATION: $PASS passed, $FAIL failed"
echo "============================================================"
[ "$FAIL" -eq 0 ]
