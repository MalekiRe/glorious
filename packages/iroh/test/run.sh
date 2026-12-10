#!/usr/bin/env sh
# Glorious Iroh & QUIC v1 Verification Suite (strictly CPU-only).
set -eu

ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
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
TMPDIR="$(mktemp -d /tmp/iroh-test-XXXXXX)"
trap 'rm -rf "$TMPDIR"' EXIT

PASS=0
FAIL=0

echo "=== [1] Compile & run full RFC/QUIC/TLS1.3/UDP/Loss/Relay/STUN/DISCO suite ==="
ulimit -c 0
if nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" "$ROOT/packages/iroh/test_all.glorious" -o "$TMPDIR/test_iroh_all"; then
    if timeout 30s "$TMPDIR/test_iroh_all"; then
        PASS=$((PASS + 1))
    else
        echo "FAIL: test_iroh_all runtime failure"
        FAIL=$((FAIL + 1))
    fi
else
    echo "FAIL: test_iroh_all compile failure"
    FAIL=$((FAIL + 1))
fi

echo "=== [2] Compile-fail: leaked linear ConnectionHandle (Use<[1, 1]>) ==="
cat > "$TMPDIR/leak_conn.glorious" << 'EOF'
pub mod crypto;
pub mod wire;
pub mod tls;
pub mod quic;
pub mod relay;
pub mod endpoint;
use crypto::{from_hex};
use quic::{new_quic_client};
use endpoint::{LinearConn, derive_seed};
fn main() -> i64 {
    let _c = LinearConn { inner: new_quic_client(
        &derive_seed("a"), &derive_seed("b"), &derive_seed("c"),
        &from_hex("1111111111111111"), &from_hex("2222222222222222"), "iroh/test/0"
    ) };
    0
}
EOF
for d in crypto wire tls quic relay endpoint; do
    ln -sf "$ROOT/packages/iroh/$d" "$TMPDIR/$d"
done
if "$GLORIOUS" check --library "$LIB" "$TMPDIR/leak_conn.glorious" > "$TMPDIR/leak_conn.out" 2>&1; then
    echo "FAIL: leaked LinearConn should have been rejected by compiler!"
    FAIL=$((FAIL + 1))
else
    echo "PASS compile_fail_leaked_linear_conn"
    PASS=$((PASS + 1))
fi

echo "=== [3] Compile-fail: leaked linear SendStream (Use<[1, 1]>) ==="
cat > "$TMPDIR/leak_stream.glorious" << 'EOF'
pub mod crypto;
pub mod wire;
pub mod tls;
pub mod quic;
pub mod relay;
pub mod endpoint;
use crypto::{from_hex};
use quic::{new_quic_client};
use endpoint::{LinearConn, linear_open_bidi, linear_conn_close, derive_seed};
fn main() -> i64 {
    let mut c = LinearConn { inner: new_quic_client(
        &derive_seed("a"), &derive_seed("b"), &derive_seed("c"),
        &from_hex("1111111111111111"), &from_hex("2222222222222222"), "iroh/test/0"
    ) };
    let _s = linear_open_bidi(&mut c);
    discard(linear_conn_close(c, 0u64, "bye"));
    0
}
EOF
if "$GLORIOUS" check --library "$LIB" "$TMPDIR/leak_stream.glorious" > "$TMPDIR/leak_stream.out" 2>&1; then
    echo "FAIL: leaked LinearSendStream should have been rejected by compiler!"
    FAIL=$((FAIL + 1))
else
    echo "PASS compile_fail_leaked_linear_send_stream"
    PASS=$((PASS + 1))
fi

echo "=== [4] Library check (packages/iroh/iroh.glorious --lib) ==="
if nice -n 19 ionice -c 3 "$GLORIOUS" check --lib --library "$LIB" "$ROOT/packages/packages/iroh/iroh.glorious"; then
    echo "PASS check_iroh_lib"
    PASS=$((PASS + 1))
else
    echo "FAIL: packages/iroh/iroh.glorious --lib check failed"
    FAIL=$((FAIL + 1))
fi

echo "IROH/QUIC SUITE: $PASS passed, $FAIL failed"
[ "$FAIL" -eq 0 ]
