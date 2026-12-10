#!/usr/bin/env node
// Comprehensive Node.js verification suite for Track S8 Flagships:
//   1. manifest.json contract & `node --check` on all view.js modules + no legacy `{| E}` rows
//   2. crypto_workbench/app.wasm — official NIST & RFC vectors (SHA-256/512, HKDF, AES-GCM, ChaCha20, X25519, Ed25519)
//   3. iroh_quic/app.wasm — real QUIC v1 + TLS 1.3 handshake, 4KB stream, NAT Relay, 20% loss, AEAD tamper reject & frame inspection
//   4. effects_matrix/app.wasm — 4-way algebraic effect handler matrix (Host/Replay/Chaos/Trace) + N-Queens (N=4..9) + Maze Search

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const EXAMPLES_ROOT = path.resolve(__dirname, '..');
const enc = new TextEncoder();
const dec = new TextDecoder();

let passed = 0;
function check(name, fn) {
  fn();
  passed += 1;
  console.log(`PASS ${name}`);
}

function loadWasm(relPath) {
  const bytes = fs.readFileSync(path.join(__dirname, relPath));
  let mem = null;
  const wasi = {
    fd_write(_fd, iovs, iovsLen, nwritten) {
      const dv = new DataView(mem.buffer);
      let total = 0;
      for (let i = 0; i < iovsLen; i++) total += dv.getUint32(iovs + i * 8 + 4, true);
      dv.setUint32(nwritten, total, true);
      return 0;
    },
    fd_read() { return 0; },
    proc_exit(code) { throw new Error(`WASI proc_exit(${code})`); },
    clock_time_get(_id, _prec, out) {
      new DataView(mem.buffer).setBigUint64(out, BigInt(Date.now()) * 1000000n, true);
      return 0;
    },
    random_get(buf, len) { new Uint8Array(mem.buffer, buf, len).fill(0x42); return 0; },
    args_sizes_get(c, s) {
      const dv = new DataView(mem.buffer);
      dv.setUint32(c, 0, true);
      dv.setUint32(s, 0, true);
      return 0;
    },
    args_get() { return 0; }
  };
  const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), { wasi_snapshot_preview1: wasi });
  mem = inst.exports.memory;
  return { ex: inst.exports, mem };
}

function withBuf(ex, mem, strOrBytes, fn) {
  const u8 = typeof strOrBytes === 'string' ? enc.encode(strOrBytes) : strOrBytes;
  const p = ex.alloc(Math.max(1, u8.length));
  if (u8.length > 0) new Uint8Array(mem.buffer, p, u8.length).set(u8);
  try { return fn(p, u8.length); }
  finally { ex.dealloc(p); }
}

function withOut(ex, mem, cap, fn) {
  const p = ex.alloc(cap);
  try {
    const n = fn(p);
    if (n < 0) return null;
    return dec.decode(new Uint8Array(mem.buffer, p, n));
  } finally {
    ex.dealloc(p);
  }
}

console.log('=== [1] Manifest, JS Syntax (`node --check`) & Modern Effect Row Audit ===');

check('manifest_contract_and_files', () => {
  const manifest = JSON.parse(fs.readFileSync(path.join(__dirname, 'manifest.json'), 'utf8'));
  assert.equal(Array.isArray(manifest), true);
  assert.equal(manifest.length, 3);
  const byId = Object.fromEntries(manifest.map((e) => [e.id, e]));
  assert.equal(byId.iroh_quic.category, 'Networking & Systems');
  assert.equal(byId.crypto_workbench.category, 'Networking & Systems');
  assert.equal(byId.effects_matrix.category, 'Language & Effects');
  for (const item of manifest) {
    for (const key of ['source', 'wasm', 'entryJs']) {
      assert.ok(item[key].startsWith('net/'), `${item.id}.${key} must be relative to docs/site/examples/`);
      const full = path.join(EXAMPLES_ROOT, item[key]);
      assert.ok(fs.existsSync(full), `missing file: ${full}`);
    }
    const srcText = fs.readFileSync(path.join(EXAMPLES_ROOT, item.source), 'utf8');
    assert.ok(!srcText.includes('{|'), `legacy {| E} syntax found in ${item.source}`);
    const jsPath = path.join(EXAMPLES_ROOT, item.entryJs);
    execFileSync(process.execPath, ['--check', jsPath], { stdio: 'inherit' });
    const jsText = fs.readFileSync(jsPath, 'utf8');
    assert.ok(jsText.includes('export async function mount('), `${item.entryJs} must export async function mount`);
    assert.ok(jsText.includes('onRecompile'), `${item.entryJs} must return onRecompile`);
    assert.ok(jsText.includes('destroy'), `${item.entryJs} must return destroy`);
  }
});

console.log('\n=== [2] crypto_workbench/app.wasm (Official NIST & RFC Vectors) ===');

{
  const { ex, mem } = loadWasm('crypto_workbench/app.wasm');

  check('crypto_rfc_self_test_suite_8_of_8', () => {
    const res = JSON.parse(withOut(ex, mem, 2048, (o) => ex.wb_run_rfc_suite(o)));
    assert.equal(res.passed, 8);
    assert.equal(res.total, 8);
    assert.equal(res.sha256, true);
    assert.equal(res.sha512, true);
    assert.equal(res.hkdf, true);
    assert.equal(res.aes128_gcm, true);
    assert.equal(res.chacha20_poly1305, true);
    assert.equal(res.x25519, true);
    assert.equal(res.ed25519_sign, true);
    assert.equal(res.ed25519_verify, true);
  });

  check('crypto_sha256_sha512_individual_exports', () => {
    const s256 = withBuf(ex, mem, 'abc', (p, l) => withOut(ex, mem, 128, (o) => ex.wb_sha256(p, l, 0, o)));
    assert.equal(s256, 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
    const s512 = withBuf(ex, mem, 'abc', (p, l) => withOut(ex, mem, 256, (o) => ex.wb_sha512(p, l, 0, o)));
    assert.equal(s512, 'ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f');
  });

  check('crypto_aes128_gcm_seal_open_and_tamper_reject', () => {
    const k = 'feffe9928665731c6d6a8f9467308308';
    const iv = 'cafebabefacedbaddecaf888';
    const aad = 'feedfacedeadbeeffeedfacedeadbeefabaddad2';
    const pt = 'd9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39';
    const ct = withBuf(ex, mem, k, (kp, kl) =>
      withBuf(ex, mem, iv, (vp, vl) =>
        withBuf(ex, mem, aad, (ap, al) =>
          withBuf(ex, mem, pt, (pp, pl) =>
            withOut(ex, mem, 512, (o) => ex.wb_aes128_gcm_seal(kp, kl, vp, vl, ap, al, pp, pl, 1, o))
          )
        )
      )
    );
    assert.equal(ct, '42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47');
    const decPt = withBuf(ex, mem, k, (kp, kl) =>
      withBuf(ex, mem, iv, (vp, vl) =>
        withBuf(ex, mem, aad, (ap, al) =>
          withBuf(ex, mem, ct, (cp, cl) =>
            withOut(ex, mem, 512, (o) => ex.wb_aes128_gcm_open(kp, kl, vp, vl, ap, al, cp, cl, o))
          )
        )
      )
    );
    assert.equal(decPt, pt);
    const badCt = '43' + ct.slice(2);
    const rej = withBuf(ex, mem, k, (kp, kl) =>
      withBuf(ex, mem, iv, (vp, vl) =>
        withBuf(ex, mem, aad, (ap, al) =>
          withBuf(ex, mem, badCt, (cp, cl) =>
            withOut(ex, mem, 512, (o) => ex.wb_aes128_gcm_open(kp, kl, vp, vl, ap, al, cp, cl, o))
          )
        )
      )
    );
    assert.equal(rej, null);
  });

  check('crypto_ed25519_sign_verify_and_reject', () => {
    const sk = '4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb';
    const [pk, sig, ok] = withBuf(ex, mem, sk, (sp, sl) =>
      withBuf(ex, mem, '72', (mp, ml) =>
        withOut(ex, mem, 512, (o) => ex.wb_ed25519_sign(sp, sl, mp, ml, 1, o))
      )
    ).split('|');
    assert.equal(ok, '1');
    assert.equal(sig, '92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00');
    const badVer = withBuf(ex, mem, pk, (pp, pl) =>
      withBuf(ex, mem, '73', (mp, ml) =>
        withBuf(ex, mem, sig, (gp, gl) => ex.wb_ed25519_verify(pp, pl, mp, ml, 1, gp, gl))
      )
    );
    assert.equal(badVer, 0);
  });
}

console.log('\n=== [3] iroh_quic/app.wasm (QUIC v1 + TLS 1.3 + Relay + Tamper + Loss) ===');

{
  const { ex, mem } = loadWasm('iroh_quic/app.wasm');
  const out = ex.alloc(65536);
  const snap = (h) => JSON.parse(dec.decode(new Uint8Array(mem.buffer, out, ex.sim_get_snapshot(h, out, 65536))));

  const h = ex.sim_create(42n);
  for (let i = 0; i < 40; i++) ex.sim_step(h, 20);
  const s1 = snap(h);

  check('quic_v1_tls13_mutual_ed25519_handshake', () => {
    assert.equal(s1.established, true);
    assert.equal(s1.alpn, 'iroh/demo/1');
    assert.notEqual(s1.cli_nid, s1.srv_nid);
    assert.ok(s1.tx_pkts >= 6 && s1.rx_pkts >= 6);
    assert.ok(s1.cwnd >= 14720);
  });

  // Enable NAT Relay + 20% packet loss + send 4KB stream + tamper an in-flight packet!
  ex.sim_set_config(h, 20, 40, 1);
  const sid = ex.sim_send_4kb(h);
  const tamperedId = ex.sim_tamper_inflight(h);
  for (let i = 0; i < 200; i++) ex.sim_step(h, 25);
  const s2 = snap(h);

  check('quic_nat_relay_20pct_loss_tamper_reject_and_4kb_sha256', () => {
    assert.equal(sid, 0);
    assert.ok(tamperedId > 0);
    assert.equal(s2.streams_done, 1);
    assert.equal(s2.stream_sent, 4096);
    assert.equal(s2.stream_recv, 4096);
    assert.equal(s2.stream_verified, true);
    assert.equal(s2.stream_sha256.length, 64);
    assert.ok(s2.tamper_rejected >= 1, 'tampered packet must be rejected by AEAD');
    assert.ok(s2.relayed >= 4, 'NAT blocked mode must route via Iroh RelayServer');
    assert.ok(s2.retransmits >= 1, 'RFC 9002 must retransmit lost/tampered frames');
    assert.ok(s2.history.length >= 10, 'cwnd/RTT history must be recorded');
  });

  check('quic_packet_frame_inspector', () => {
    const info = JSON.parse(dec.decode(new Uint8Array(mem.buffer, out, ex.sim_inspect_packet(h, tamperedId, out, 65536))));
    assert.equal(info.id, tamperedId);
    assert.equal(info.tampered, true);
    assert.equal(info.status, 3);
    assert.ok(Array.isArray(info.frames) && info.frames.length >= 1);
    assert.ok(info.wire_hex.length >= 32);
  });

  ex.sim_destroy(h);
  ex.dealloc(out);
}

console.log('\n=== [4] effects_matrix/app.wasm (4-Way Handler Matrix + N-Queens + Maze) ===');

{
  const { ex, mem } = loadWasm('effects_matrix/app.wasm');
  const out = ex.alloc(262144);
  const runMatrix = (seed, chaosPct) => {
    const n = ex.run_handler_matrix(1700000000555n, 999n, BigInt(seed), chaosPct, 4500n, out, 262144);
    return JSON.parse(dec.decode(new Uint8Array(mem.buffer, out, n)));
  };

  check('effects_4way_handler_matrix_determinism_and_chaos_unwind', () => {
    const a = runMatrix(1337, 90);
    const b = runMatrix(1337, 90);
    assert.equal(a.host.ok, true);
    assert.equal(a.host.final_bal, 20500);
    assert.equal(a.replay.ok, true);
    assert.equal(a.replay.receipt, b.replay.receipt, 'Deterministic replay must match across runs');
    assert.deepEqual(a.replay.events, b.replay.events, 'Deterministic replay trace must be identical');
    assert.equal(a.chaos.ok, false, '90% chaos fault injection must trigger Fail::abort_tx');
    assert.equal(a.chaos.final_bal, 25000, 'Aborted transaction must preserve initial balance');
    assert.ok(a.trace.events.length >= 8, 'Structured trace tree must record all effect ops');
    const zeroChaos = runMatrix(1337, 0);
    assert.equal(zeroChaos.chaos_sweep_ok, 10);
  });

  check('effects_choose_nqueens_exact_counts_N4_to_N9', () => {
    const expected = { 4: 2, 5: 10, 6: 4, 7: 40, 8: 92, 9: 352 };
    for (const [nStr, expCount] of Object.entries(expected)) {
      const n = Number(nStr);
      const len = ex.solve_nqueens(n, 200, out, 262144);
      const q = JSON.parse(dec.decode(new Uint8Array(mem.buffer, out, len)));
      assert.equal(q.n, n);
      assert.equal(q.solutions, expCount, `N-Queens N=${n} expected ${expCount}, got ${q.solutions}`);
      assert.equal(q.first_sol.length, n);
      assert.ok(q.events.length > 0);
    }
  });

  check('effects_choose_maze_search_all_3_maps', () => {
    for (const id of [0, 1, 2]) {
      const len = ex.solve_maze(id, out, 262144);
      const mz = JSON.parse(dec.decode(new Uint8Array(mem.buffer, out, len)));
      assert.equal(mz.size, 11);
      assert.equal(mz.found, true, `Maze #${id} must reach exit`);
      assert.equal(mz.grid.length, 121);
      assert.ok(mz.events.some((e) => e[0] === 'S'));
    }
  });

  ex.dealloc(out);
}

console.log(`\nALL ${passed} TRACK S8 VERIFICATION CHECKS PASSED!`);
