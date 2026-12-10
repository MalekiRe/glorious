// Pure-Glorious Cryptography Workbench — Interactive Browser View
// Zero JS/WebCrypto cryptography: every hash, AEAD seal/open, X25519 scalar mult,
// and Ed25519 sign/verify executes inside compiled Glorious WebAssembly (`app.wasm`).

const enc = new TextEncoder();
const dec = new TextDecoder();

function createWasiShim(getMem) {
  return {
    wasi_snapshot_preview1: {
      fd_write(fd, iovs, iovsLen, nwritten) {
        const mem = getMem();
        const dv = new DataView(mem.buffer);
        let total = 0;
        for (let i = 0; i < iovsLen; i++) total += dv.getUint32(iovs + i * 8 + 4, true);
        dv.setUint32(nwritten, total, true);
        return 0;
      },
      fd_read() { return 0; },
      proc_exit(code) { throw new Error(`WASI proc_exit(${code})`); },
      clock_time_get(_id, _prec, out) {
        new DataView(getMem().buffer).setBigUint64(out, BigInt(Date.now()) * 1000000n, true);
        return 0;
      },
      random_get(buf, len) {
        const arr = new Uint8Array(getMem().buffer, buf, len);
        if (typeof crypto !== 'undefined' && crypto.getRandomValues) crypto.getRandomValues(arr);
        else arr.fill(0x5a);
        return 0;
      },
      args_sizes_get(c, s) {
        const dv = new DataView(getMem().buffer);
        dv.setUint32(c, 0, true);
        dv.setUint32(s, 0, true);
        return 0;
      },
      args_get() { return 0; }
    }
  };
}

async function instantiateWasm(wasmBytesOrUrl) {
  let bytes;
  if (wasmBytesOrUrl instanceof Uint8Array) bytes = wasmBytesOrUrl;
  else if (wasmBytesOrUrl instanceof ArrayBuffer) bytes = new Uint8Array(wasmBytesOrUrl);
  else {
    const resp = await fetch(wasmBytesOrUrl);
    if (!resp.ok) throw new Error(`Failed to fetch WASM (${resp.status})`);
    bytes = new Uint8Array(await resp.arrayBuffer());
  }
  let mem = null;
  const { instance } = await WebAssembly.instantiate(bytes, createWasiShim(() => mem));
  mem = instance.exports.memory;
  const ex = instance.exports;

  function withBuf(data, fn) {
    const u8 = typeof data === 'string' ? enc.encode(data) : data;
    const ptr = ex.alloc(Math.max(1, u8.length));
    if (u8.length > 0) new Uint8Array(mem.buffer, ptr, u8.length).set(u8);
    try { return fn(ptr, u8.length); }
    finally { ex.dealloc(ptr); }
  }

  function withOut(cap, fn) {
    const ptr = ex.alloc(cap);
    try {
      const n = fn(ptr);
      if (n < 0) return null;
      return dec.decode(new Uint8Array(mem.buffer, ptr, n));
    } finally {
      ex.dealloc(ptr);
    }
  }

  return {
    raw: ex,
    sha256(msg, isHex = false) {
      return withBuf(msg, (p, l) => withOut(128, (o) => ex.wb_sha256(p, l, isHex ? 1 : 0, o)));
    },
    sha512(msg, isHex = false) {
      return withBuf(msg, (p, l) => withOut(256, (o) => ex.wb_sha512(p, l, isHex ? 1 : 0, o)));
    },
    hkdf(saltHex, ikmHex, infoHex, outLen) {
      return withBuf(saltHex, (sp, sl) =>
        withBuf(ikmHex, (ip, il) =>
          withBuf(infoHex, (np, nl) =>
            withOut(1024, (o) => ex.wb_hkdf(sp, sl, ip, il, np, nl, outLen, o))
          )
        )
      );
    },
    aesGcmSeal(keyHex, ivHex, aadHex, pt, ptIsHex) {
      return withBuf(keyHex, (kp, kl) =>
        withBuf(ivHex, (vp, vl) =>
          withBuf(aadHex, (ap, al) =>
            withBuf(pt, (pp, pl) =>
              withOut(Math.max(512, pl * 4 + 128), (o) =>
                ex.wb_aes128_gcm_seal(kp, kl, vp, vl, ap, al, pp, pl, ptIsHex ? 1 : 0, o)
              )
            )
          )
        )
      );
    },
    aesGcmOpen(keyHex, ivHex, aadHex, ctHex) {
      return withBuf(keyHex, (kp, kl) =>
        withBuf(ivHex, (vp, vl) =>
          withBuf(aadHex, (ap, al) =>
            withBuf(ctHex, (cp, cl) =>
              withOut(Math.max(512, cl + 128), (o) =>
                ex.wb_aes128_gcm_open(kp, kl, vp, vl, ap, al, cp, cl, o)
              )
            )
          )
        )
      );
    },
    chachaSeal(keyHex, ivHex, aadHex, pt, ptIsHex) {
      return withBuf(keyHex, (kp, kl) =>
        withBuf(ivHex, (vp, vl) =>
          withBuf(aadHex, (ap, al) =>
            withBuf(pt, (pp, pl) =>
              withOut(Math.max(512, pl * 4 + 128), (o) =>
                ex.wb_chacha20_poly1305_seal(kp, kl, vp, vl, ap, al, pp, pl, ptIsHex ? 1 : 0, o)
              )
            )
          )
        )
      );
    },
    chachaOpen(keyHex, ivHex, aadHex, ctHex) {
      return withBuf(keyHex, (kp, kl) =>
        withBuf(ivHex, (vp, vl) =>
          withBuf(aadHex, (ap, al) =>
            withBuf(ctHex, (cp, cl) =>
              withOut(Math.max(512, cl + 128), (o) =>
                ex.wb_chacha20_poly1305_open(kp, kl, vp, vl, ap, al, cp, cl, o)
              )
            )
          )
        )
      );
    },
    x25519(aliceSkHex, bobSkHex) {
      return withBuf(aliceSkHex, (ap, al) =>
        withBuf(bobSkHex, (bp, bl) =>
          withOut(512, (o) => ex.wb_x25519(ap, al, bp, bl, o))
        )
      );
    },
    ed25519Sign(skHex, msg, isHex) {
      return withBuf(skHex, (sp, sl) =>
        withBuf(msg, (mp, ml) =>
          withOut(512, (o) => ex.wb_ed25519_sign(sp, sl, mp, ml, isHex ? 1 : 0, o))
        )
      );
    },
    ed25519Verify(pkHex, msg, isHex, sigHex) {
      return withBuf(pkHex, (pp, pl) =>
        withBuf(msg, (mp, ml) =>
          withBuf(sigHex, (gp, gl) => ex.wb_ed25519_verify(pp, pl, mp, ml, isHex ? 1 : 0, gp, gl) === 1)
        )
      );
    },
    runRfcSuite() {
      return JSON.parse(withOut(2048, (o) => ex.wb_run_rfc_suite(o)));
    }
  };
}

const VECTORS = {
  sha256: {
    label: 'FIPS 180-4 "abc"',
    msg: 'abc',
    isHex: false,
    expected: 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'
  },
  sha512: {
    label: 'FIPS 180-4 "abc"',
    msg: 'abc',
    isHex: false,
    expected: 'ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f'
  },
  hkdf: {
    label: 'RFC 5869 Test Case 1',
    salt: '000102030405060708090a0b0c',
    ikm: '0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b',
    info: 'f0f1f2f3f4f5f6f7f8f9',
    len: 42,
    expected: '3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865'
  },
  aes: {
    label: 'NIST SP 800-38D Case 4',
    key: 'feffe9928665731c6d6a8f9467308308',
    iv: 'cafebabefacedbaddecaf888',
    aad: 'feedfacedeadbeeffeedfacedeadbeefabaddad2',
    pt: 'd9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39',
    ptIsHex: true,
    expected: '42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47'
  },
  chacha: {
    label: 'RFC 8439 §2.8.2 Sunscreen',
    key: '808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f',
    iv: '070000004041424344454647',
    aad: '50515253c0c1c2c3c4c5c6c7',
    pt: "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.",
    ptIsHex: false,
    expected: 'd31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b61161ae10b594f09e26a7e902ecbd0600691'
  },
  x25519: {
    label: 'RFC 7748 §6.1 ECDH',
    aliceSk: '77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a',
    bobSk: '5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb',
    expected: '4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742'
  },
  ed25519: {
    label: 'RFC 8032 §7.1 Test 2',
    sk: '4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb',
    msg: '72',
    isHex: true,
    expected: '92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00'
  }
};

function flipFirstHexByte(hex) {
  if (!hex || hex.length < 2) return '01';
  const b = parseInt(hex.slice(0, 2), 16) ^ 0x01;
  return b.toString(16).padStart(2, '0') + hex.slice(2);
}

function hexToUtf8Preview(hex) {
  if (!hex) return '';
  const bytes = new Uint8Array(Math.floor(hex.length / 2));
  for (let i = 0; i < bytes.length; i++) bytes[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return dec.decode(bytes);
}

const STYLE = `
.cw-root{font-family:Inter,ui-sans-serif,system-ui,-apple-system,sans-serif;background:#0b1020;color:#e6edf7;border:1px solid #1f2b48;border-radius:14px;overflow:hidden;box-shadow:0 16px 40px rgba(0,0,0,.4)}
.cw-hdr{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:12px;padding:14px 18px;background:linear-gradient(135deg,#111a33,#0d1428);border-bottom:1px solid #1f2b48}
.cw-title{font-size:15px;font-weight:700;letter-spacing:.2px;display:flex;align-items:center;gap:8px}
.cw-pill{font-size:11px;font-weight:600;padding:3px 9px;border-radius:999px;background:#162544;color:#7dd3fc;border:1px solid #264373}
.cw-pill.ok{background:#0f2e22;color:#34d399;border-color:#1c5e42}
.cw-pill.bad{background:#3a141c;color:#fb7185;border-color:#7f1d1d}
.cw-btn{background:#2563eb;color:#fff;border:none;border-radius:8px;padding:7px 12px;font-size:12px;font-weight:600;cursor:pointer;transition:.15s}
.cw-btn:hover{background:#3b82f6}
.cw-btn.sec{background:#182442;color:#cbd5e1;border:1px solid #2a3c66}
.cw-btn.sec:hover{background:#22335c;color:#fff}
.cw-btn.danger{background:#9f1239;color:#ffe4e6}
.cw-btn.danger:hover{background:#be123c}
.cw-tabs{display:flex;flex-wrap:wrap;gap:6px;padding:10px 18px;background:#0e1529;border-bottom:1px solid #1f2b48}
.cw-tab{background:#141e38;color:#94a3b8;border:1px solid #223156;border-radius:8px;padding:6px 11px;font-size:12px;font-weight:600;cursor:pointer}
.cw-tab.active{background:#1e3a8a;color:#eff6ff;border-color:#60a5fa}
.cw-body{padding:16px 18px;display:flex;flex-direction:column;gap:14px}
.cw-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(240px,1fr));gap:12px}
.cw-field{display:flex;flex-direction:column;gap:5px}
.cw-label{font-size:11px;font-weight:700;text-transform:uppercase;letter-spacing:.6px;color:#94a3b8;display:flex;justify-content:space-between;align-items:center}
.cw-input,.cw-area{width:100%;box-sizing:border-box;background:#070c18;color:#e2e8f0;border:1px solid #233254;border-radius:8px;padding:8px 10px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12px;line-height:1.45}
.cw-area{min-height:62px;resize:vertical}
.cw-out{background:#060a14;border:1px solid #1e2d4f;border-radius:10px;padding:12px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12px;word-break:break-all;line-height:1.5;color:#a5f3fc}
.cw-row{display:flex;flex-wrap:wrap;gap:8px;align-items:center}
.cw-suite{display:grid;grid-template-columns:repeat(auto-fit,minmax(145px,1fr));gap:8px;padding:10px 18px;background:#090e1d;border-bottom:1px solid #1a2540}
.cw-vcard{background:#0f172d;border:1px solid #1e2d4d;border-radius:8px;padding:7px 10px;font-size:11px;display:flex;justify-content:space-between;align-items:center}
.cw-meta{font-size:11px;color:#94a3b8}
`;

export async function mount(container, ctx = {}) {
  let destroyed = false;
  const wasmSrc = ctx.wasmBytes || ctx.wasmUrl || new URL('./app.wasm', import.meta.url).href;
  let api = await instantiateWasm(wasmSrc);

  container.innerHTML = '';
  const styleEl = document.createElement('style');
  styleEl.textContent = STYLE;
  container.appendChild(styleEl);

  const root = document.createElement('div');
  root.className = 'cw-root';
  container.appendChild(root);

  let activeTab = 'sha256';
  let suiteResult = null;
  let suiteMs = 0;

  const TABS = [
    { id: 'sha256', name: 'SHA-256' },
    { id: 'sha512', name: 'SHA-512' },
    { id: 'hkdf', name: 'HKDF (RFC 5869)' },
    { id: 'aes', name: 'AES-128-GCM' },
    { id: 'chacha', name: 'ChaCha20-Poly1305' },
    { id: 'x25519', name: 'X25519 ECDH' },
    { id: 'ed25519', name: 'Ed25519 Sign/Verify' }
  ];

  // State per tab initialized to official NIST/RFC vectors
  const state = {
    sha256: { msg: VECTORS.sha256.msg, isHex: false },
    sha512: { msg: VECTORS.sha512.msg, isHex: false },
    hkdf: { salt: VECTORS.hkdf.salt, ikm: VECTORS.hkdf.ikm, info: VECTORS.hkdf.info, len: VECTORS.hkdf.len },
    aes: { key: VECTORS.aes.key, iv: VECTORS.aes.iv, aad: VECTORS.aes.aad, pt: VECTORS.aes.pt, ptIsHex: true, ctOverride: null },
    chacha: { key: VECTORS.chacha.key, iv: VECTORS.chacha.iv, aad: VECTORS.chacha.aad, pt: VECTORS.chacha.pt, ptIsHex: false, ctOverride: null },
    x25519: { aliceSk: VECTORS.x25519.aliceSk, bobSk: VECTORS.x25519.bobSk },
    ed25519: { sk: VECTORS.ed25519.sk, msg: VECTORS.ed25519.msg, isHex: true, verifyMsgOverride: null }
  };

  function runSuite() {
    const t0 = performance.now();
    suiteResult = api.runRfcSuite();
    suiteMs = performance.now() - t0;
  }
  runSuite();

  function render() {
    if (destroyed) return;
    root.innerHTML = '';

    // Header
    const hdr = document.createElement('div');
    hdr.className = 'cw-hdr';
    const badgeClass = suiteResult && suiteResult.passed === suiteResult.total ? 'cw-pill ok' : 'cw-pill bad';
    hdr.innerHTML = `
      <div class="cw-title">
        <span>Pure-Glorious Cryptography Workbench</span>
        <span class="cw-pill">Zero JS/C Crypto · 100% Glorious WASM</span>
      </div>
      <div class="cw-row">
        <span class="${badgeClass}">${suiteResult ? `${suiteResult.passed}/${suiteResult.total} RFC & NIST Verified (${suiteMs.toFixed(1)} ms)` : '...'}</span>
        <button class="cw-btn" data-act="run-suite">Re-Verify All 8 RFC Vectors</button>
      </div>
    `;
    hdr.querySelector('[data-act="run-suite"]').onclick = () => { runSuite(); render(); };
    root.appendChild(hdr);

    // Suite strip
    if (suiteResult) {
      const strip = document.createElement('div');
      strip.className = 'cw-suite';
      const items = [
        ['SHA-256 (FIPS 180-4)', suiteResult.sha256],
        ['SHA-512 (FIPS 180-4)', suiteResult.sha512],
        ['HKDF (RFC 5869)', suiteResult.hkdf],
        ['AES-128-GCM (NIST)', suiteResult.aes128_gcm],
        ['ChaCha20 (RFC 8439)', suiteResult.chacha20_poly1305],
        ['X25519 (RFC 7748)', suiteResult.x25519],
        ['Ed25519 Sign (8032)', suiteResult.ed25519_sign],
        ['Ed25519 Verify', suiteResult.ed25519_verify]
      ];
      for (const [label, ok] of items) {
        const card = document.createElement('div');
        card.className = 'cw-vcard';
        card.innerHTML = `<span>${label}</span><span class="cw-pill ${ok ? 'ok' : 'bad'}">${ok ? 'PASS' : 'FAIL'}</span>`;
        strip.appendChild(card);
      }
      root.appendChild(strip);
    }

    // Tabs
    const tabs = document.createElement('div');
    tabs.className = 'cw-tabs';
    for (const t of TABS) {
      const btn = document.createElement('button');
      btn.className = `cw-tab${activeTab === t.id ? ' active' : ''}`;
      btn.textContent = t.name;
      btn.onclick = () => { activeTab = t.id; render(); };
      tabs.appendChild(btn);
    }
    root.appendChild(tabs);

    const body = document.createElement('div');
    body.className = 'cw-body';
    root.appendChild(body);

    if (activeTab === 'sha256' || activeTab === 'sha512') {
      const is512 = activeTab === 'sha512';
      const st = state[activeTab];
      const vec = VECTORS[activeTab];
      const t0 = performance.now();
      const digest = is512 ? api.sha512(st.msg, st.isHex) : api.sha256(st.msg, st.isHex);
      const dt = performance.now() - t0;
      const matchesVec = digest === vec.expected;

      body.innerHTML = `
        <div class="cw-row">
          <button class="cw-btn sec" data-preset="vec">Preset: ${vec.label}</button>
          <button class="cw-btn sec" data-preset="empty">Preset: Empty ""</button>
          <button class="cw-btn sec" data-preset="hello">Preset: "Hello Glorious WASM!"</button>
          <label class="cw-meta"><input type="checkbox" data-hex ${st.isHex ? 'checked' : ''}> Hex Input</label>
        </div>
        <div class="cw-field">
          <div class="cw-label"><span>Message Input</span><span>${st.msg.length} chars</span></div>
          <textarea class="cw-area" data-msg></textarea>
        </div>
        <div class="cw-field">
          <div class="cw-label">
            <span>${is512 ? 'SHA-512' : 'SHA-256'} Digest (${digest.length * 4} bits) · ${dt.toFixed(2)} ms in Glorious WASM</span>
            ${matchesVec ? '<span class="cw-pill ok">MATCHES FIPS 180-4 VECTOR</span>' : '<span class="cw-pill">Live Digest</span>'}
          </div>
          <div class="cw-out">${digest}</div>
        </div>
      `;
      const ta = body.querySelector('[data-msg]');
      ta.value = st.msg;
      ta.oninput = () => { st.msg = ta.value; render(); };
      body.querySelector('[data-hex]').onchange = (e) => { st.isHex = e.target.checked; render(); };
      body.querySelector('[data-preset="vec"]').onclick = () => { st.msg = vec.msg; st.isHex = vec.isHex; render(); };
      body.querySelector('[data-preset="empty"]').onclick = () => { st.msg = ''; st.isHex = false; render(); };
      body.querySelector('[data-preset="hello"]').onclick = () => { st.msg = 'Hello Glorious WASM!'; st.isHex = false; render(); };
    } else if (activeTab === 'hkdf') {
      const st = state.hkdf;
      const t0 = performance.now();
      const raw = api.hkdf(st.salt, st.ikm, st.info, st.len);
      const dt = performance.now() - t0;
      const [prk, okm] = raw.split('|');
      const ok = okm === VECTORS.hkdf.expected;

      body.innerHTML = `
        <div class="cw-row">
          <button class="cw-btn sec" data-preset="vec">Preset: ${VECTORS.hkdf.label}</button>
          <span class="cw-meta">Computed in ${dt.toFixed(2)} ms</span>
          ${ok ? '<span class="cw-pill ok">MATCHES RFC 5869 TC1</span>' : ''}
        </div>
        <div class="cw-grid">
          <div class="cw-field"><div class="cw-label">Salt (hex)</div><input class="cw-input" data-k="salt"></div>
          <div class="cw-field"><div class="cw-label">IKM (hex)</div><input class="cw-input" data-k="ikm"></div>
          <div class="cw-field"><div class="cw-label">Info (hex)</div><input class="cw-input" data-k="info"></div>
          <div class="cw-field"><div class="cw-label">Output Bytes (1..255)</div><input class="cw-input" type="number" min="1" max="255" data-k="len"></div>
        </div>
        <div class="cw-field"><div class="cw-label">HKDF-Extract PRK (32 bytes)</div><div class="cw-out">${prk}</div></div>
        <div class="cw-field"><div class="cw-label">HKDF-Expand OKM (${st.len} bytes)</div><div class="cw-out">${okm}</div></div>
      `;
      for (const k of ['salt', 'ikm', 'info', 'len']) {
        const inp = body.querySelector(`[data-k="${k}"]`);
        inp.value = st[k];
        inp.oninput = () => { st[k] = k === 'len' ? Math.max(1, Math.min(255, parseInt(inp.value, 10) || 32)) : inp.value; render(); };
      }
      body.querySelector('[data-preset="vec"]').onclick = () => {
        Object.assign(st, { salt: VECTORS.hkdf.salt, ikm: VECTORS.hkdf.ikm, info: VECTORS.hkdf.info, len: VECTORS.hkdf.len });
        render();
      };
    } else if (activeTab === 'aes' || activeTab === 'chacha') {
      const isAes = activeTab === 'aes';
      const st = state[activeTab];
      const vec = VECTORS[activeTab];
      const t0 = performance.now();
      const sealed = isAes
        ? api.aesGcmSeal(st.key, st.iv, st.aad, st.pt, st.ptIsHex)
        : api.chachaSeal(st.key, st.iv, st.aad, st.pt, st.ptIsHex);
      const activeCt = st.ctOverride !== null ? st.ctOverride : sealed;
      const opened = isAes
        ? api.aesGcmOpen(st.key, st.iv, st.aad, activeCt)
        : api.chachaOpen(st.key, st.iv, st.aad, activeCt);
      const dt = performance.now() - t0;
      const ctBody = activeCt.slice(0, Math.max(0, activeCt.length - 32));
      const tagHex = activeCt.slice(Math.max(0, activeCt.length - 32));
      const matchesVec = sealed === vec.expected;

      body.innerHTML = `
        <div class="cw-row">
          <button class="cw-btn sec" data-act="preset">Preset: ${vec.label}</button>
          <button class="cw-btn danger" data-act="tamper">Tamper Ciphertext Byte (Flip Bit 0)</button>
          ${st.ctOverride !== null ? '<button class="cw-btn sec" data-act="untamper">Restore Authentic Ciphertext</button>' : ''}
          <label class="cw-meta"><input type="checkbox" data-hex ${st.ptIsHex ? 'checked' : ''}> Plaintext is Hex</label>
          <span class="cw-meta">${dt.toFixed(2)} ms</span>
          ${matchesVec ? `<span class="cw-pill ok">MATCHES ${isAes ? 'NIST SP 800-38D' : 'RFC 8439'}</span>` : ''}
        </div>
        <div class="cw-grid">
          <div class="cw-field"><div class="cw-label">Key (${isAes ? '16B' : '32B'} hex)</div><input class="cw-input" data-k="key"></div>
          <div class="cw-field"><div class="cw-label">Nonce / IV (12B hex)</div><input class="cw-input" data-k="iv"></div>
          <div class="cw-field"><div class="cw-label">AAD (hex)</div><input class="cw-input" data-k="aad"></div>
        </div>
        <div class="cw-field"><div class="cw-label">Plaintext</div><textarea class="cw-area" data-k="pt"></textarea></div>
        <div class="cw-field">
          <div class="cw-label"><span>Ciphertext + 16-Byte AEAD Tag ${st.ctOverride !== null ? '(TAMPERED!)' : ''}</span></div>
          <div class="cw-out"><span style="color:#a5f3fc">${ctBody}</span><span style="color:#fbbf24" title="128-bit Authentication Tag">${tagHex}</span></div>
        </div>
        <div class="cw-field">
          <div class="cw-label">
            <span>Authenticated Decryption Result</span>
            <span class="cw-pill ${opened !== null ? 'ok' : 'bad'}">${opened !== null ? 'AEAD TAG VALID ✓' : 'TAG REJECTED — TAMPERING DETECTED ✗'}</span>
          </div>
          <div class="cw-out" style="color:${opened !== null ? '#6ee7b7' : '#fda4af'}">${opened !== null ? (st.ptIsHex ? opened : hexToUtf8Preview(opened)) : 'None — constant-time GHASH/Poly1305 authentication tag verification failed!'}</div>
        </div>
      `;
      for (const k of ['key', 'iv', 'aad', 'pt']) {
        const el = body.querySelector(`[data-k="${k}"]`);
        el.value = st[k];
        el.oninput = () => { st[k] = el.value; st.ctOverride = null; render(); };
      }
      body.querySelector('[data-hex]').onchange = (e) => { st.ptIsHex = e.target.checked; st.ctOverride = null; render(); };
      body.querySelector('[data-act="preset"]').onclick = () => {
        Object.assign(st, { key: vec.key, iv: vec.iv, aad: vec.aad, pt: vec.pt, ptIsHex: vec.ptIsHex, ctOverride: null });
        render();
      };
      body.querySelector('[data-act="tamper"]').onclick = () => { st.ctOverride = flipFirstHexByte(activeCt); render(); };
      const unt = body.querySelector('[data-act="untamper"]');
      if (unt) unt.onclick = () => { st.ctOverride = null; render(); };
    } else if (activeTab === 'x25519') {
      const st = state.x25519;
      const t0 = performance.now();
      const [apk, bpk, shAb, shBa, eq] = api.x25519(st.aliceSk, st.bobSk).split('|');
      const dt = performance.now() - t0;
      const okVec = shAb === VECTORS.x25519.expected;

      body.innerHTML = `
        <div class="cw-row">
          <button class="cw-btn sec" data-act="preset">Preset: ${VECTORS.x25519.label}</button>
          <span class="cw-meta">Montgomery Ladder x4 in ${dt.toFixed(2)} ms</span>
          <span class="cw-pill ${eq === '1' ? 'ok' : 'bad'}">${eq === '1' ? 'Alice·Bob == Bob·Alice ✓' : 'MISMATCH'}</span>
          ${okVec ? '<span class="cw-pill ok">MATCHES RFC 7748</span>' : ''}
        </div>
        <div class="cw-grid">
          <div class="cw-field"><div class="cw-label">Alice Secret Scalar (32B hex)</div><input class="cw-input" data-k="aliceSk"></div>
          <div class="cw-field"><div class="cw-label">Bob Secret Scalar (32B hex)</div><input class="cw-input" data-k="bobSk"></div>
        </div>
        <div class="cw-grid">
          <div class="cw-field"><div class="cw-label">Alice Public Key</div><div class="cw-out">${apk}</div></div>
          <div class="cw-field"><div class="cw-label">Bob Public Key</div><div class="cw-out">${bpk}</div></div>
        </div>
        <div class="cw-field"><div class="cw-label">Derived ECDH Shared Secret (32 bytes)</div><div class="cw-out" style="color:#6ee7b7">${shAb}</div></div>
      `;
      for (const k of ['aliceSk', 'bobSk']) {
        const inp = body.querySelector(`[data-k="${k}"]`);
        inp.value = st[k];
        inp.oninput = () => { st[k] = inp.value; render(); };
      }
      body.querySelector('[data-act="preset"]').onclick = () => {
        st.aliceSk = VECTORS.x25519.aliceSk; st.bobSk = VECTORS.x25519.bobSk; render();
      };
    } else if (activeTab === 'ed25519') {
      const st = state.ed25519;
      const t0 = performance.now();
      const [pk, sig] = api.ed25519Sign(st.sk, st.msg, st.isHex).split('|');
      const verifyMsg = st.verifyMsgOverride !== null ? st.verifyMsgOverride : st.msg;
      const verified = api.ed25519Verify(pk, verifyMsg, st.isHex, sig);
      const dt = performance.now() - t0;
      const okVec = sig === VECTORS.ed25519.expected;

      body.innerHTML = `
        <div class="cw-row">
          <button class="cw-btn sec" data-act="preset">Preset: ${VECTORS.ed25519.label}</button>
          <button class="cw-btn danger" data-act="tamper">Tamper Verified Message</button>
          ${st.verifyMsgOverride !== null ? '<button class="cw-btn sec" data-act="untamper">Restore Original Message</button>' : ''}
          <label class="cw-meta"><input type="checkbox" data-hex ${st.isHex ? 'checked' : ''}> Hex Message</label>
          <span class="cw-meta">Sign + Verify in ${dt.toFixed(2)} ms</span>
          ${okVec ? '<span class="cw-pill ok">MATCHES RFC 8032</span>' : ''}
        </div>
        <div class="cw-grid">
          <div class="cw-field"><div class="cw-label">Ed25519 Secret Seed (32B hex)</div><input class="cw-input" data-k="sk"></div>
          <div class="cw-field"><div class="cw-label">Message</div><input class="cw-input" data-k="msg"></div>
        </div>
        <div class="cw-field"><div class="cw-label">Derived Ed25519 Public Key (Iroh NodeId)</div><div class="cw-out">${pk}</div></div>
        <div class="cw-field"><div class="cw-label">Ed25519 Signature (64 bytes)</div><div class="cw-out">${sig}</div></div>
        <div class="cw-field">
          <div class="cw-label">
            <span>Signature Verification on "${verifyMsg}"</span>
            <span class="cw-pill ${verified ? 'ok' : 'bad'}">${verified ? 'SIGNATURE VALID ✓' : 'SIGNATURE REJECTED ✗'}</span>
          </div>
        </div>
      `;
      for (const k of ['sk', 'msg']) {
        const inp = body.querySelector(`[data-k="${k}"]`);
        inp.value = st[k];
        inp.oninput = () => { st[k] = inp.value; st.verifyMsgOverride = null; render(); };
      }
      body.querySelector('[data-hex]').onchange = (e) => { st.isHex = e.target.checked; st.verifyMsgOverride = null; render(); };
      body.querySelector('[data-act="preset"]').onclick = () => {
        st.sk = VECTORS.ed25519.sk; st.msg = VECTORS.ed25519.msg; st.isHex = true; st.verifyMsgOverride = null; render();
      };
      body.querySelector('[data-act="tamper"]').onclick = () => {
        st.verifyMsgOverride = st.isHex ? flipFirstHexByte(verifyMsg || '72') : `${verifyMsg}!`;
        render();
      };
      const unt = body.querySelector('[data-act="untamper"]');
      if (unt) unt.onclick = () => { st.verifyMsgOverride = null; render(); };
    }
  }

  render();

  return {
    destroy() {
      destroyed = true;
      container.innerHTML = '';
    },
    async onRecompile(wasmBytes) {
      if (!wasmBytes) return;
      api = await instantiateWasm(wasmBytes);
      runSuite();
      render();
    }
  };
}
