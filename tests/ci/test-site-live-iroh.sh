#!/usr/bin/env sh
# End-to-end verification for Live Iroh P2P Node (`docs/site/examples/net/iroh_quic/`).
# Strictly CPU-only (`ulimit -c 0`, `nice -n 19 ionice -c 3`, `timeout 30s`).
set -eu

DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/../.." && pwd)"
IROH_DIR="$ROOT/docs/site/examples/net/iroh_quic"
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

echo "=== [1/4] Checking JS syntax, host contract & modern effect syntax ==="
node --check "$IROH_DIR/view.js"
if grep -q '{|' "$IROH_DIR/main.glorious"; then
    echo "FAIL: legacy {| E} effect row syntax found in main.glorious" >&2
    exit 1
fi
grep -q 'export async function mount(' "$IROH_DIR/view.js"
grep -q 'WebTransport' "$IROH_DIR/view.js"
grep -q 'BroadcastChannel' "$IROH_DIR/view.js"
grep -q 'onRecompile' "$IROH_DIR/view.js"
grep -q 'unmount' "$IROH_DIR/view.js"
grep -q 'destroy' "$IROH_DIR/view.js"
echo "PASS syntax_and_host_contract"

echo "=== [2/4] Rebuilding docs/site/examples/net/iroh_quic/app.wasm ==="
ulimit -c 0
nice -n 19 ionice -c 3 timeout 30s "$GLORIOUS" wasm --lib --library "$LIB" \
    "$IROH_DIR/main.glorious" -o "$IROH_DIR/app.wasm"
ls -lh "$IROH_DIR/app.wasm"
echo "PASS wasm_build"

echo "=== [3/4] Offline pure-Glorious WASM wire-frame + QUIC v1 + TLS 1.3 + AEAD suite ==="
timeout 30s node --input-type=module - "$IROH_DIR/app.wasm" <<'EOF'
import assert from 'node:assert/strict';
import fs from 'node:fs';
import crypto from 'node:crypto';

const wasmPath = process.argv[2];
const wasmBytes = fs.readFileSync(wasmPath);
let mem = null;
const wasi = {
  fd_write(_fd, iovs, len, nw) {
    const dv = new DataView(mem.buffer);
    let t = 0;
    for (let i = 0; i < len; i++) t += dv.getUint32(iovs + i * 8 + 4, true);
    dv.setUint32(nw, t, true);
    return 0;
  },
  fd_read() { return 0; },
  proc_exit(c) { throw new Error('WASI exit ' + c); },
  clock_time_get(_a, _b, o) { new DataView(mem.buffer).setBigUint64(o, BigInt(Date.now()) * 1000000n, true); return 0; },
  random_get(p, l) { crypto.randomFillSync(new Uint8Array(mem.buffer, p, l)); return 0; },
  args_sizes_get(c, s) { const dv = new DataView(mem.buffer); dv.setUint32(c, 0, true); dv.setUint32(s, 0, true); return 0; },
  args_get() { return 0; },
};
const inst = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), { wasi_snapshot_preview1: wasi });
mem = inst.exports.memory;
const ex = inst.exports;
const enc = new TextEncoder(), dec = new TextDecoder();
const outBuf = ex.alloc(65536);

function withIn(u8, fn) {
  const p = ex.alloc(Math.max(1, u8.length));
  new Uint8Array(mem.buffer, p, u8.length).set(u8);
  try { return fn(p, u8.length); } finally { ex.dealloc(p); }
}
function popTx(h) {
  const arr = [];
  for (;;) {
    const n = ex.iroh_pop_tx_frame(h, outBuf, 65536);
    if (n <= 0) break;
    arr.push(new Uint8Array(mem.buffer, outBuf, n).slice());
  }
  return arr;
}
function popEvents(h) {
  const arr = [];
  for (;;) {
    const n = ex.iroh_pop_event(h, outBuf, 65536);
    if (n <= 0) break;
    arr.push(JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n))));
  }
  return arr;
}
function getNodeId(h) {
  const n = ex.iroh_get_node_id(h, outBuf, 256);
  return dec.decode(new Uint8Array(mem.buffer, outBuf, n));
}
function getSnap(h) {
  const n = ex.iroh_get_snapshot(h, outBuf, 65536);
  return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
}

const seedA = crypto.randomBytes(32);
const seedB = crypto.randomBytes(32);
const hA = withIn(seedA, (p, l) => ex.iroh_node_create(p, l, 0));
const hB = withIn(seedB, (p, l) => ex.iroh_node_create(p, l, 1));
const idA = getNodeId(hA);
const idB = getNodeId(hB);
assert.equal(idA.length, 64);
assert.equal(idB.length, 64);
assert.notEqual(idA, idB);

// Self-check DERP RelayFrame + DISCO ChaCha20-Poly1305 + BLAKE3
const scLen = ex.iroh_protocol_self_check(hA, outBuf, 4096);
const sc = JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, scLen)));
assert.equal(sc.derp_codec, true);
assert.equal(sc.disco_aead, true);
assert.equal(sc.blake3_hex.length, 64);
console.log('PASS wasm_derp_disco_blake3_self_check');

// Wire-level loopback relay switch speaking exact `iroh-relay-v2` frames
const nodes = new Map([[idA, hA], [idB, hB]]);
const idBytes = new Map([[idA, Buffer.from(idA, 'hex')], [idB, Buffer.from(idB, 'hex')]]);
let now = 1000n;
const allEvents = [];

function pump() {
  let moved = true;
  let guard = 0;
  while (moved && guard < 200) {
    moved = false;
    guard++;
    for (const [srcHex, h] of nodes.entries()) {
      for (const ev of popEvents(h)) allEvents.push({ node: srcHex === idA ? 'A' : 'B', ...ev });
      for (const f of popTx(h)) {
        moved = true;
        now += 7n;
        const tag = f[0];
        if (tag === 0x01) {
          assert.equal(f.length, 98, 'ClientAuth must be 98B (0x01 + 32B pk + 0x40 + 64B sig)');
          withIn(new Uint8Array([0x02]), (p, l) => ex.iroh_on_relay_frame(h, p, l, now));
        } else if (tag === 0x09) {
          const pong = new Uint8Array(9);
          pong[0] = 0x0a;
          pong.set(f.subarray(1, 9), 1);
          withIn(pong, (p, l) => ex.iroh_on_relay_frame(h, p, l, now));
        } else if (tag === 0x04) {
          const dstHex = Buffer.from(f.subarray(1, 33)).toString('hex');
          const dstH = nodes.get(dstHex);
          assert.ok(dstH, 'unknown dst peer');
          const recv = new Uint8Array(f.length);
          recv[0] = 0x06;
          recv.set(idBytes.get(srcHex), 1);
          recv[33] = f[33];
          recv.set(f.subarray(34), 34);
          withIn(recv, (p, l) => ex.iroh_on_relay_frame(dstH, p, l, now));
        }
      }
      for (const ev of popEvents(h)) allEvents.push({ node: srcHex === idA ? 'A' : 'B', ...ev });
    }
  }
}

// Issue ServerChallenge (0x00 + 16B) to both nodes
for (const h of [hA, hB]) {
  const ch = new Uint8Array(17);
  ch[0] = 0x00;
  ch.set(crypto.randomBytes(16), 1);
  withIn(ch, (p, l) => ex.iroh_on_relay_frame(h, p, l, now));
}
pump();
assert.ok(getSnap(hA).relay_authed);
assert.ok(getSnap(hB).relay_authed);
console.log('PASS wasm_wire_challenge_client_auth_roundtrip');

// Ping/Pong
ex.iroh_send_ping(hA, now);
pump();
assert.ok(getSnap(hA).relay_rtt_ms >= 0);

// QUIC v1 + TLS 1.3 handshake + encrypted echo + 4KB SHA-256 burst + AEAD tamper reject
withIn(enc.encode(idB), (p, l) => ex.iroh_connect_peer(hA, p, l, now));
pump();
const sA1 = getSnap(hA);
const sB1 = getSnap(hB);
assert.equal(sA1.quic_established, true);
assert.equal(sB1.quic_established, true);
assert.equal(sA1.ed25519_verified, true);
assert.equal(sB1.ed25519_verified, true);
assert.equal(sA1.alpn, 'iroh/glorious-echo/1');
console.log('PASS wasm_quic_v1_tls13_ed25519_mutual_auth');

withIn(enc.encode('Glorious live wire check'), (p, l) => ex.iroh_send_message(hA, p, l, now));
pump();
assert.ok(allEvents.some((e) => e.node === 'A' && e.type === 'message' && e.is_echo && e.text.includes('Glorious live wire check')));

ex.iroh_send_4kb_burst(hA, now);
pump();
assert.ok(allEvents.some((e) => e.node === 'B' && e.type === 'burst_verified' && e.bytes === 4096 && e.verified === true));

ex.iroh_send_tampered_probe(hA, now);
pump();
assert.ok(getSnap(hB).aead_rejected >= 1);

const cap0 = getSnap(hA).captures[0];
const inspLen = ex.iroh_inspect_capture(hA, cap0.id, outBuf, 65536);
const insp = JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, inspLen)));
assert.equal(insp.id, cap0.id);
assert.ok(insp.wire_hex.length >= 2);
console.log('PASS wasm_encrypted_echo_4kb_sha256_aead_reject_and_inspector');

ex.iroh_node_destroy(hA);
ex.iroh_node_destroy(hB);
ex.dealloc(outBuf);
EOF

echo "=== [4/4] Live Public Iroh Relay End-to-End Test (wss://use1-1.relay.n0.iroh.link/relay) ==="
if [ "${SKIP_LIVE_NET:-0}" = "1" ]; then
    echo "SKIP live relay test (SKIP_LIVE_NET=1)"
    exit 0
fi

timeout 30s node --input-type=module - "$IROH_DIR/app.wasm" <<'EOF'
import assert from 'node:assert/strict';
import fs from 'node:fs';
import crypto from 'node:crypto';

const wasmBytes = fs.readFileSync(process.argv[2]);
let mem = null;
const wasi = {
  fd_write(_fd, iovs, len, nw) {
    const dv = new DataView(mem.buffer);
    let t = 0;
    for (let i = 0; i < len; i++) t += dv.getUint32(iovs + i * 8 + 4, true);
    dv.setUint32(nw, t, true);
    return 0;
  },
  fd_read() { return 0; },
  proc_exit(c) { throw new Error('WASI exit ' + c); },
  clock_time_get(_a, _b, o) { new DataView(mem.buffer).setBigUint64(o, BigInt(Date.now()) * 1000000n, true); return 0; },
  random_get(p, l) { crypto.randomFillSync(new Uint8Array(mem.buffer, p, l)); return 0; },
  args_sizes_get(c, s) { const dv = new DataView(mem.buffer); dv.setUint32(c, 0, true); dv.setUint32(s, 0, true); return 0; },
  args_get() { return 0; },
};
const inst = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), { wasi_snapshot_preview1: wasi });
mem = inst.exports.memory;
const ex = inst.exports;
const enc = new TextEncoder(), dec = new TextDecoder();
const outBuf = ex.alloc(65536);

function withIn(u8, fn) {
  const p = ex.alloc(Math.max(1, u8.length));
  new Uint8Array(mem.buffer, p, u8.length).set(u8);
  try { return fn(p, u8.length); } finally { ex.dealloc(p); }
}
function popTx(h) {
  const arr = [];
  for (;;) {
    const n = ex.iroh_pop_tx_frame(h, outBuf, 65536);
    if (n <= 0) break;
    arr.push(new Uint8Array(mem.buffer, outBuf, n).slice());
  }
  return arr;
}
function popEvents(h) {
  const arr = [];
  for (;;) {
    const n = ex.iroh_pop_event(h, outBuf, 65536);
    if (n <= 0) break;
    arr.push(JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n))));
  }
  return arr;
}
function getNodeId(h) {
  const n = ex.iroh_get_node_id(h, outBuf, 256);
  return dec.decode(new Uint8Array(mem.buffer, outBuf, n));
}
function getSnap(h) {
  const n = ex.iroh_get_snapshot(h, outBuf, 65536);
  return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
}

const RELAY_URL = 'wss://use1-1.relay.n0.iroh.link/relay';
const hA = withIn(crypto.randomBytes(32), (p, l) => ex.iroh_node_create(p, l, 0));
const hB = withIn(crypto.randomBytes(32), (p, l) => ex.iroh_node_create(p, l, 1));
const idB = getNodeId(hB);
const events = [];

function connectLive(name, h) {
  return new Promise((resolve, reject) => {
    const ws = new WebSocket(RELAY_URL, ['iroh-relay-v2', 'iroh-relay-v1']);
    ws.binaryType = 'arraybuffer';
    let authed = false;
    const timer = setTimeout(() => { try { ws.close(); } catch {} reject(new Error(`${name} auth timeout`)); }, 10000);
    function flush() {
      for (const f of popTx(h)) ws.send(f);
      for (const e of popEvents(h)) {
        events.push({ name, ...e });
        if (e.type === 'relay_authed' && !authed) {
          authed = true;
          clearTimeout(timer);
          resolve({ ws, flush, protocol: ws.protocol });
        }
      }
    }
    ws.onmessage = (ev) => {
      withIn(new Uint8Array(ev.data), (p, l) => ex.iroh_on_relay_frame(h, p, l, BigInt(Date.now())));
      flush();
    };
    ws.onerror = () => { clearTimeout(timer); reject(new Error(`${name} ws error`)); };
    ws.onclose = (ev) => { if (!authed) { clearTimeout(timer); reject(new Error(`${name} closed ${ev.code}`)); } };
  });
}

const [connA, connB] = await Promise.all([connectLive('A', hA), connectLive('B', hB)]);
assert.equal(connA.protocol, 'iroh-relay-v2');
console.log(`PASS live_relay_auth (${RELAY_URL}, proto=${connA.protocol})`);

const waitFor = (pred, label, ms = 10000) => new Promise((res, rej) => {
  const t0 = Date.now();
  const iv = setInterval(() => {
    if (pred()) { clearInterval(iv); res(); }
    else if (Date.now() - t0 > ms) { clearInterval(iv); rej(new Error(`timeout waiting for ${label}`)); }
  }, 20);
});

ex.iroh_send_ping(hA, BigInt(Date.now()));
connA.flush();
await waitFor(() => events.some((e) => e.name === 'A' && e.type === 'pong'), 'live pong');
const pongEv = events.find((e) => e.name === 'A' && e.type === 'pong');
console.log(`PASS live_relay_ping_pong (rtt=${pongEv.rtt_ms}ms)`);

withIn(enc.encode(idB), (p, l) => ex.iroh_connect_peer(hA, p, l, BigInt(Date.now())));
connA.flush();
await waitFor(
  () => events.some((e) => e.name === 'A' && e.type === 'quic_established')
     && events.some((e) => e.name === 'B' && e.type === 'quic_established'),
  'live QUIC established'
);
console.log('PASS live_quic_v1_tls13_mutual_ed25519_over_iroh_relay');

withIn(enc.encode('Live Iroh CI ping!'), (p, l) => ex.iroh_send_message(hA, p, l, BigInt(Date.now())));
connA.flush();
await waitFor(() => events.some((e) => e.name === 'A' && e.type === 'message' && e.is_echo && e.text.includes('Live Iroh CI ping!')), 'live echo reply');

ex.iroh_send_4kb_burst(hA, BigInt(Date.now()));
connA.flush();
await waitFor(() => events.some((e) => e.name === 'B' && e.type === 'burst_verified' && e.verified === true && e.bytes === 4096), 'live 4KB SHA-256 verified');

ex.iroh_send_tampered_probe(hA, BigInt(Date.now()));
connA.flush();
await waitFor(() => events.some((e) => e.name === 'B' && e.type === 'aead_rejected'), 'live AEAD tamper rejection');

const sA = getSnap(hA);
const sB = getSnap(hB);
assert.equal(sA.ed25519_verified, true);
assert.equal(sB.ed25519_verified, true);
assert.ok(sA.tx_bytes > 5000 && sA.rx_bytes > 500);
assert.ok(sB.aead_rejected >= 1);
console.log(`PASS live_e2e_encrypted_echo_4kb_sha256_and_aead_reject (tx=${sA.tx_bytes}B rx=${sA.rx_bytes}B srtt=${sA.srtt_ms}ms)`);

connA.ws.close();
connB.ws.close();
ex.iroh_node_destroy(hA);
ex.iroh_node_destroy(hB);
ex.dealloc(outBuf);
EOF

echo "=== ALL LIVE IROH VERIFICATION CHECKS PASSED ==="
