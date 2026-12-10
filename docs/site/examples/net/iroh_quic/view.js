// Live Iroh P2P Node — Interactive Browser View
// Real `iroh-relay-v2` / `v1` WebSocket + W3C WebTransport (HTTP/3 QUIC) + Cross-Tab BroadcastChannel + Local Loopback.
// 100% of BLAKE3, Ed25519, X25519, TLS 1.3, QUIC v1, AES-128-GCM / ChaCha20-Poly1305 AEAD, and wire framing runs in `app.wasm` (pure Glorious).

const enc = new TextEncoder();
const dec = new TextDecoder();

const RELAY_PRESETS = [
  { id: 'use1', label: 'NA East (use1-1.relay.n0.iroh.link)', url: 'https://use1-1.relay.n0.iroh.link/relay' },
  { id: 'usw1', label: 'NA West (usw1-1.relay.n0.iroh.link)', url: 'https://usw1-1.relay.n0.iroh.link/relay' },
  { id: 'euc1', label: 'EU Central (euc1-1.relay.n0.iroh.link)', url: 'https://euc1-1.relay.n0.iroh.link/relay' },
  { id: 'aps1', label: 'Asia Pacific (aps1-1.relay.n0.iroh.link)', url: 'https://aps1-1.relay.n0.iroh.link/relay' },
  { id: 'canary', label: 'Canary NA East (use1-1.relay.n0.iroh-canary.iroh.link)', url: 'https://use1-1.relay.n0.iroh-canary.iroh.link/relay' },
  { id: 'custom', label: 'Custom WebTransport / Iroh Relay URL…', url: '' },
];

function randomBytes(n) {
  const arr = new Uint8Array(n);
  if (typeof crypto !== 'undefined' && crypto.getRandomValues) crypto.getRandomValues(arr);
  else for (let i = 0; i < n; i++) arr[i] = (Math.random() * 256) | 0;
  return arr;
}

function toHex(u8) {
  let s = '';
  for (let i = 0; i < u8.length; i++) s += u8[i].toString(16).padStart(2, '0');
  return s;
}

function escapeHtml(s) {
  return String(s ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function toWsUrl(rawUrl) {
  const u = String(rawUrl || '').trim();
  if (!u) return 'wss://use1-1.relay.n0.iroh.link/relay';
  if (u.startsWith('wss://') || u.startsWith('ws://')) return u;
  if (u.startsWith('https://')) return 'wss://' + u.slice('https://'.length);
  if (u.startsWith('http://')) return 'ws://' + u.slice('http://'.length);
  return 'wss://' + u + (u.includes('/') ? '' : '/relay');
}

function toHttpsUrl(rawUrl) {
  const u = String(rawUrl || '').trim();
  if (!u) return 'https://use1-1.relay.n0.iroh.link/relay';
  if (u.startsWith('https://') || u.startsWith('http://')) return u;
  if (u.startsWith('wss://')) return 'https://' + u.slice('wss://'.length);
  if (u.startsWith('ws://')) return 'http://' + u.slice('ws://'.length);
  return 'https://' + u + (u.includes('/') ? '' : '/relay');
}

function parsePeerInput(raw) {
  const text = String(raw || '').trim();
  if (!text) return { peerId: '', relayUrl: '' };
  // Supports raw 64-hex NodeID OR `iroh://<64hex>@<relayUrl>` ticket
  const ticketMatch = text.match(/^iroh:\/\/([0-9a-fA-F]{64})(?:@(.+))?$/);
  if (ticketMatch) {
    return {
      peerId: ticketMatch[1].toLowerCase(),
      relayUrl: ticketMatch[2] ? decodeURIComponent(ticketMatch[2]) : '',
    };
  }
  const hexOnly = text.replace(/[^0-9a-fA-F]/g, '').toLowerCase();
  if (hexOnly.length === 64) return { peerId: hexOnly, relayUrl: '' };
  return { peerId: '', relayUrl: '' };
}

function createWasiShim(getMem) {
  return {
    wasi_snapshot_preview1: {
      fd_write(_fd, iovs, iovsLen, nwritten) {
        const dv = new DataView(getMem().buffer);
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
        else arr.fill(0x42);
        return 0;
      },
      args_sizes_get(c, s) {
        const dv = new DataView(getMem().buffer);
        dv.setUint32(c, 0, true);
        dv.setUint32(s, 0, true);
        return 0;
      },
      args_get() { return 0; },
    },
  };
}

async function loadIrohWasm(wasmBytesOrUrl) {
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
  const BUF_CAP = 65536;
  const outBuf = ex.alloc(BUF_CAP);

  function withIn(u8, fn) {
    const p = ex.alloc(Math.max(1, u8.length));
    if (u8.length > 0) new Uint8Array(mem.buffer, p, u8.length).set(u8);
    try { return fn(p, u8.length); }
    finally { ex.dealloc(p); }
  }

  return {
    raw: ex,
    createNode(seed32, echoMode = false) {
      return withIn(seed32, (p, l) => ex.iroh_node_create(p, l, echoMode ? 1 : 0));
    },
    destroyNode(h) { if (h) ex.iroh_node_destroy(h); },
    setEchoMode(h, enabled) { if (h) ex.iroh_set_echo_mode(h, enabled ? 1 : 0); },
    getNodeId(h) {
      const n = ex.iroh_get_node_id(h, outBuf, 256);
      return n > 0 ? dec.decode(new Uint8Array(mem.buffer, outBuf, n)) : '';
    },
    onRelayFrame(h, frameU8, nowMs = Date.now()) {
      return withIn(frameU8, (p, l) => ex.iroh_on_relay_frame(h, p, l, BigInt(Math.floor(nowMs))));
    },
    sendPing(h, nowMs = Date.now()) {
      return ex.iroh_send_ping(h, BigInt(Math.floor(nowMs)));
    },
    connectPeer(h, peerHex, nowMs = Date.now()) {
      return withIn(enc.encode(peerHex), (p, l) => ex.iroh_connect_peer(h, p, l, BigInt(Math.floor(nowMs))));
    },
    sendMessage(h, text, nowMs = Date.now()) {
      return withIn(enc.encode(text), (p, l) => ex.iroh_send_message(h, p, l, BigInt(Math.floor(nowMs))));
    },
    send4kbBurst(h, nowMs = Date.now()) {
      return ex.iroh_send_4kb_burst(h, BigInt(Math.floor(nowMs)));
    },
    sendTamperedProbe(h, nowMs = Date.now()) {
      return ex.iroh_send_tampered_probe(h, BigInt(Math.floor(nowMs)));
    },
    tick(h, nowMs = Date.now()) {
      return ex.iroh_tick(h, BigInt(Math.floor(nowMs)));
    },
    popTxFrames(h) {
      const out = [];
      for (;;) {
        const n = ex.iroh_pop_tx_frame(h, outBuf, BUF_CAP);
        if (n <= 0) break;
        out.push(new Uint8Array(mem.buffer, outBuf, n).slice());
      }
      return out;
    },
    popEvents(h) {
      const out = [];
      for (;;) {
        const n = ex.iroh_pop_event(h, outBuf, BUF_CAP);
        if (n <= 0) break;
        try { out.push(JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)))); }
        catch (_) {}
      }
      return out;
    },
    snapshot(h) {
      const n = ex.iroh_get_snapshot(h, outBuf, BUF_CAP);
      if (n <= 0) return null;
      return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
    },
    inspectCapture(h, capId) {
      const n = ex.iroh_inspect_capture(h, capId | 0, outBuf, BUF_CAP);
      if (n <= 0) return null;
      return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
    },
    selfCheck(h) {
      const n = ex.iroh_protocol_self_check(h, outBuf, 4096);
      if (n <= 0) return null;
      return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
    },
    dispose() { ex.dealloc(outBuf); },
  };
}

// ---------------------------------------------------------------- Live Transport Backends
// Every backend implements { send(Uint8Array), close(), kind, label } and delivers raw binary `iroh-relay-v2` frames.

function createLocalWireSwitch() {
  // Pure wire-level relay switch for offline Loopback & BroadcastChannel modes (speaks exact `iroh-relay-v2` framing!)
  const clients = new Map(); // hexNodeId -> deliverFn(Uint8Array)
  return {
    attach(deliverFn) {
      let registeredId = null;
      let closed = false;
      const challenge = new Uint8Array(17);
      challenge[0] = 0x00;
      challenge.set(randomBytes(16), 1);
      setTimeout(() => { if (!closed) deliverFn(challenge); }, 6);
      return {
        kind: 'loopback',
        label: 'Local Wire Loopback',
        send(frame) {
          if (closed || !frame || frame.length === 0) return;
          const tag = frame[0];
          if (tag === 0x01 && frame.length >= 98) {
            registeredId = toHex(frame.subarray(1, 33));
            clients.set(registeredId, deliverFn);
            setTimeout(() => { if (!closed) deliverFn(new Uint8Array([0x02])); }, 4);
          } else if (tag === 0x09 && frame.length >= 9) {
            const pong = new Uint8Array(9);
            pong[0] = 0x0a;
            pong.set(frame.subarray(1, 9), 1);
            setTimeout(() => { if (!closed) deliverFn(pong); }, 4);
          } else if (tag === 0x04 && frame.length > 34 && registeredId) {
            const dstHex = toHex(frame.subarray(1, 33));
            const target = clients.get(dstHex);
            if (target) {
              const recv = new Uint8Array(frame.length);
              recv[0] = 0x06;
              // src_endpoint_id = registeredId bytes
              for (let i = 0; i < 32; i++) recv[1 + i] = parseInt(registeredId.slice(i * 2, i * 2 + 2), 16);
              recv[33] = frame[33];
              recv.set(frame.subarray(34), 34);
              setTimeout(() => target(recv), 5);
            }
          }
        },
        close() {
          closed = true;
          if (registeredId) clients.delete(registeredId);
        },
      };
    },
  };
}

function createBroadcastTransport(channelName, { onFrame, onStatus, onLog }) {
  if (typeof BroadcastChannel === 'undefined') {
    throw new Error('BroadcastChannel API is not available in this browser');
  }
  const bc = new BroadcastChannel(channelName);
  let myIdHex = '';
  let myIdBytes = null;
  let closed = false;

  bc.onmessage = (ev) => {
    if (closed || !ev.data) return;
    const msg = ev.data;
    if (msg.type === 'dgram' && myIdHex && msg.dst === myIdHex && msg.payload) {
      const payload = new Uint8Array(msg.payload);
      const srcBytes = new Uint8Array(msg.srcBytes);
      const frame = new Uint8Array(34 + payload.length);
      frame[0] = 0x06; // RelayToClientDatagram
      frame.set(srcBytes, 1);
      frame[33] = 0x00;
      frame.set(payload, 34);
      onFrame(frame);
    }
  };

  // Issue real 17B ServerChallenge so `app.wasm` performs its full BLAKE3 + Ed25519 ClientAuth!
  const challenge = new Uint8Array(17);
  challenge[0] = 0x00;
  challenge.set(randomBytes(16), 1);
  onStatus('BroadcastChannel P2P', 'ok');
  onLog('Opened BroadcastChannel wire bus — issuing ServerChallenge to WASM node.');
  setTimeout(() => { if (!closed) onFrame(challenge); }, 8);

  return {
    kind: 'broadcast',
    label: 'Two-Tab P2P (BroadcastChannel)',
    send(frame) {
      if (closed || !frame || frame.length === 0) return;
      const tag = frame[0];
      if (tag === 0x01 && frame.length >= 98) {
        myIdBytes = frame.subarray(1, 33).slice();
        myIdHex = toHex(myIdBytes);
        setTimeout(() => { if (!closed) onFrame(new Uint8Array([0x02])); }, 5);
      } else if (tag === 0x09 && frame.length >= 9) {
        const pong = new Uint8Array(9);
        pong[0] = 0x0a;
        pong.set(frame.subarray(1, 9), 1);
        setTimeout(() => { if (!closed) onFrame(pong); }, 3);
      } else if (tag === 0x04 && frame.length > 34 && myIdBytes) {
        const dstHex = toHex(frame.subarray(1, 33));
        const payload = frame.subarray(34).slice();
        bc.postMessage({ type: 'dgram', dst: dstHex, srcBytes: myIdBytes, payload });
      }
    },
    close() {
      closed = true;
      try { bc.close(); } catch (_) {}
    },
  };
}

async function openWebTransportSession(httpsUrl, { onFrame, onClose, onLog }) {
  if (typeof WebTransport === 'undefined') {
    throw new Error('WebTransport API not available in this browser');
  }
  onLog(`Probing W3C WebTransport (HTTP/3 QUIC) at ${httpsUrl}…`);
  const wt = new WebTransport(httpsUrl);
  const timeoutPromise = new Promise((_, rej) => setTimeout(() => rej(new Error('WebTransport handshake timed out (3s)')), 3000));
  await Promise.race([wt.ready, timeoutPromise]);

  let closed = false;
  let writer = null;
  let useDatagrams = false;

  // Prefer HTTP/3 WebTransport datagrams; fall back to a bidirectional stream with 4B length prefix.
  if (wt.datagrams && wt.datagrams.writable && wt.datagrams.readable) {
    useDatagrams = true;
    writer = wt.datagrams.writable.getWriter();
    const reader = wt.datagrams.readable.getReader();
    (async () => {
      try {
        while (!closed) {
          const { value, done } = await reader.read();
          if (done) break;
          if (value && value.byteLength > 0) onFrame(new Uint8Array(value));
        }
      } catch (_) {}
    })();
  } else {
    const bidi = await wt.createBidirectionalStream();
    writer = bidi.writable.getWriter();
    const reader = bidi.readable.getReader();
    (async () => {
      try {
        while (!closed) {
          const { value, done } = await reader.read();
          if (done) break;
          if (value && value.byteLength > 0) onFrame(new Uint8Array(value));
        }
      } catch (_) {}
    })();
  }

  wt.closed.then(() => { if (!closed) { closed = true; onClose?.('WebTransport closed'); } }).catch(() => {
    if (!closed) { closed = true; onClose?.('WebTransport closed'); }
  });

  return {
    kind: 'webtransport',
    label: `WebTransport HTTP/3 (${useDatagrams ? 'Datagrams' : 'Stream'})`,
    send(frame) {
      if (closed || !writer) return;
      writer.write(frame).catch(() => {});
    },
    close() {
      closed = true;
      try { writer?.releaseLock(); } catch (_) {}
      try { wt.close(); } catch (_) {}
    },
  };
}

function openRelayWebSocket(wsUrl, { onOpen, onFrame, onClose, onError, onLog }) {
  onLog(`Dialing Live Iroh Relay WebSocket ${wsUrl} (subprotocols: iroh-relay-v2, iroh-relay-v1)…`);
  const ws = new WebSocket(wsUrl, ['iroh-relay-v2', 'iroh-relay-v1']);
  ws.binaryType = 'arraybuffer';
  let closed = false;
  const pending = [];

  ws.onopen = () => {
    if (closed) return;
    onOpen?.(ws.protocol || 'iroh-relay-v2');
    while (pending.length > 0) ws.send(pending.shift());
  };
  ws.onmessage = (ev) => {
    if (closed) return;
    if (ev.data instanceof ArrayBuffer) {
      onFrame(new Uint8Array(ev.data));
    } else if (ev.data instanceof Blob) {
      ev.data.arrayBuffer().then((ab) => { if (!closed) onFrame(new Uint8Array(ab)); });
    }
  };
  ws.onerror = () => {
    if (!closed) onError?.(`WebSocket error connecting to ${wsUrl}`);
  };
  ws.onclose = (ev) => {
    if (!closed) {
      closed = true;
      onClose?.(`WebSocket closed (code ${ev.code}${ev.reason ? ': ' + ev.reason : ''})`);
    }
  };

  return {
    kind: 'websocket',
    label: `Live Iroh Relay (WSS · iroh-relay-v2)`,
    send(frame) {
      if (closed) return;
      if (ws.readyState === WebSocket.OPEN) ws.send(frame);
      else if (ws.readyState === WebSocket.CONNECTING) pending.push(frame);
    },
    close() {
      closed = true;
      try { ws.close(); } catch (_) {}
    },
  };
}

// ---------------------------------------------------------------- Styles

const STYLE = `
.ir-root{font-family:Inter,ui-sans-serif,system-ui,-apple-system,sans-serif;background:#0a0f1e;color:#e6edf7;border:1px solid #1e2a45;border-radius:14px;overflow:hidden;box-shadow:0 16px 40px rgba(0,0,0,.45)}
.ir-hdr{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:10px;padding:12px 16px;background:linear-gradient(135deg,#101a34,#0c1326);border-bottom:1px solid #1e2a45}
.ir-title{font-size:15px;font-weight:700;display:flex;flex-wrap:wrap;align-items:center;gap:8px}
.ir-badge{font-size:11px;font-weight:600;padding:3px 9px;border-radius:999px;background:#162544;color:#7dd3fc;border:1px solid #264373;display:inline-flex;align-items:center;gap:5px}
.ir-badge.ok{background:#0f2e22;color:#34d399;border-color:#1c5e42}
.ir-badge.wt{background:#1b1a42;color:#c4b5fd;border-color:#5b21b6}
.ir-badge.warn{background:#3b260b;color:#fbbf24;border-color:#78440c}
.ir-badge.bad{background:#3a141c;color:#fb7185;border-color:#7f1d1d}
.ir-dot{width:7px;height:7px;border-radius:50%;background:currentColor;display:inline-block}
.ir-bar{display:flex;flex-wrap:wrap;gap:8px;align-items:center;padding:10px 16px;background:#0d1428;border-bottom:1px solid #1e2a45}
.ir-bar-lbl{font-size:11px;font-weight:700;text-transform:uppercase;letter-spacing:.5px;color:#94a3b8}
.ir-sel,.ir-in{background:#070c18;color:#e2e8f0;border:1px solid #25365a;border-radius:8px;padding:6px 10px;font-size:12px;font-family:inherit;outline:none}
.ir-sel:focus,.ir-in:focus{border-color:#38bdf8}
.ir-in.mono{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11.5px}
.ir-in.grow{flex:1 1 220px;min-width:170px}
.ir-btn{background:#2563eb;color:#fff;border:none;border-radius:8px;padding:7px 11px;font-size:12px;font-weight:600;cursor:pointer;transition:.15s;white-space:nowrap}
.ir-btn:hover{background:#3b82f6}
.ir-btn:disabled{opacity:.45;cursor:not-allowed}
.ir-btn.ok{background:#059669}
.ir-btn.ok:hover{background:#10b981}
.ir-btn.danger{background:#be123c}
.ir-btn.danger:hover{background:#e11d48}
.ir-btn.sec{background:#182442;color:#cbd5e1;border:1px solid #2b3d68}
.ir-btn.sec:hover{background:#22335c;color:#fff}
.ir-stage{padding:12px 16px;display:flex;flex-direction:column;gap:12px}
.ir-idcard{display:grid;grid-template-columns:1fr 1fr;gap:10px}
@media(max-width:860px){.ir-idcard{grid-template-columns:1fr}}
.ir-card{background:#0d152b;border:1px solid #1d2b4a;border-radius:10px;padding:10px 12px;display:flex;flex-direction:column;gap:7px}
.ir-card-h{font-size:11px;font-weight:700;text-transform:uppercase;letter-spacing:.5px;color:#94a3b8;display:flex;justify-content:space-between;align-items:center;gap:8px}
.ir-idval{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11.5px;color:#7dd3fc;background:#060a14;border:1px solid #18233d;border-radius:7px;padding:7px 9px;word-break:break-all;user-select:all}
.ir-row{display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.ir-stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(122px,1fr));gap:8px}
.ir-stat{background:#0f172d;border:1px solid #1d2b4a;border-radius:9px;padding:8px 10px}
.ir-stat-k{font-size:10px;text-transform:uppercase;letter-spacing:.6px;color:#94a3b8}
.ir-stat-v{font-size:13.5px;font-weight:700;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;margin-top:2px;color:#f1f5f9}
.ir-lower{display:grid;grid-template-columns:1.1fr 1fr;gap:12px}
@media(max-width:860px){.ir-lower{grid-template-columns:1fr}}
.ir-panel{background:#0d1428;border:1px solid #1d2b4a;border-radius:10px;padding:10px 12px;display:flex;flex-direction:column;gap:8px}
.ir-panel-h{font-size:11px;font-weight:700;text-transform:uppercase;letter-spacing:.6px;color:#94a3b8;display:flex;justify-content:space-between;align-items:center;gap:8px}
.ir-feed{height:230px;overflow-y:auto;background:#060a14;border:1px solid #18233d;border-radius:8px;padding:8px;display:flex;flex-direction:column;gap:5px;font-size:12px}
.ir-msg{padding:6px 9px;border-radius:7px;background:#0c162d;border:1px solid #1a2949;line-height:1.4;word-break:break-word}
.ir-msg.tx{background:#122546;border-color:#2563eb;align-self:flex-end;max-width:92%}
.ir-msg.rx{background:#0d2922;border-color:#059669;align-self:flex-start;max-width:92%}
.ir-msg.sys{background:#0a1020;border-color:#1e293b;color:#94a3b8;font-size:11px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}
.ir-msg.err{background:#2d0d16;border-color:#f43f5e;color:#fda4af;font-size:11px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}
.ir-meta{font-size:10px;color:#94a3b8;margin-bottom:2px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}
.ir-caplist{height:150px;overflow-y:auto;display:flex;flex-direction:column;gap:4px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px}
.ir-caprow{display:flex;justify-content:space-between;gap:8px;padding:5px 8px;border-radius:6px;background:#0a1122;border:1px solid #17233f;cursor:pointer}
.ir-caprow:hover{border-color:#38bdf8}
.ir-caprow.sel{background:#172554;border-color:#60a5fa}
.ir-caprow.rej{background:#2d0d16;border-color:#f43f5e;color:#fda4af}
.ir-insp{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px;line-height:1.45;color:#cbd5e1;background:#060a14;border:1px solid #18233d;border-radius:8px;padding:8px 9px;word-break:break-all;min-height:84px}
`;

export async function mount(container, ctx = {}) {
  let destroyed = false;
  const wasmSrc = ctx.wasmBytes || ctx.wasmUrl || new URL('./app.wasm', import.meta.url).href;
  let api = await loadIrohWasm(wasmSrc);

  // Real cryptographic entropy from browser Web Crypto for our Ed25519 NodeID!
  let localSeed = randomBytes(32);
  let localHandle = api.createNode(localSeed, false);
  let localNodeId = api.getNodeId(localHandle);

  // Optional built-in live Echo Peer node (its own Ed25519 keypair + its own live relay socket!)
  let echoHandle = 0;
  let echoNodeId = '';
  let echoTransport = null;
  let localTransport = null;
  let localSwitch = null;

  const hasWebTransport = typeof WebTransport !== 'undefined';
  const queryParams = typeof window !== 'undefined' ? new URLSearchParams(window.location.search) : new URLSearchParams();
  const initialPeerParam = queryParams.get('iroh_peer') || '';
  const initialRelayParam = queryParams.get('iroh_relay') || '';

  let transportMode = 'live_auto'; // live_auto | live_wt | broadcast | loopback
  let relayUrl = initialRelayParam || RELAY_PRESETS[0].url;
  let activeTransportLabel = 'Connecting…';
  let activeTransportClass = 'warn';
  let selectedCapId = null;
  let lastSnap = api.snapshot(localHandle);
  let tickTimer = null;
  let connSeq = 0;

  container.innerHTML = '';
  const styleEl = document.createElement('style');
  styleEl.textContent = STYLE;
  container.appendChild(styleEl);

  const root = document.createElement('div');
  root.className = 'ir-root';
  root.innerHTML = `
    <div class="ir-hdr">
      <div class="ir-title">
        <span>Live Iroh P2P Node · QUIC v1 + TLS 1.3</span>
        <span class="ir-badge warn" data-el="conn-badge"><span class="ir-dot"></span><span>Connecting…</span></span>
        <span class="ir-badge" data-el="quic-badge">QUIC Idle</span>
        <span class="ir-badge ${hasWebTransport ? 'wt' : ''}" data-el="wt-cap">${hasWebTransport ? 'WebTransport API Ready' : 'WebTransport API N/A'}</span>
      </div>
      <div class="ir-row">
        <button class="ir-btn sec" data-act="ping">Ping Relay</button>
        <button class="ir-btn sec" data-act="reconnect">Reconnect</button>
      </div>
    </div>

    <div class="ir-bar">
      <span class="ir-bar-lbl">Transport</span>
      <select class="ir-sel" data-in="transport">
        <option value="live_auto">Live Iroh Relay (WebSocket · iroh-relay-v2)</option>
        <option value="live_wt">Live WebTransport (HTTP/3 QUIC → WSS Fallback)</option>
        <option value="broadcast">Two-Tab P2P (BroadcastChannel)</option>
        <option value="loopback">Local Wire Loopback (Offline)</option>
      </select>
      <select class="ir-sel" data-in="preset">
        ${RELAY_PRESETS.map((p) => `<option value="${p.id}">${escapeHtml(p.label)}</option>`).join('')}
      </select>
      <input class="ir-in mono grow" data-in="relay-url" value="${escapeHtml(relayUrl)}" placeholder="https://use1-1.relay.n0.iroh.link/relay or wss://…">
      <button class="ir-btn" data-act="apply-relay">Connect</button>
    </div>

    <div class="ir-stage">
      <div class="ir-idcard">
        <div class="ir-card">
          <div class="ir-card-h">
            <span>Your Live Ed25519 EndpointId (NodeID)</span>
            <label style="display:inline-flex;align-items:center;gap:5px;text-transform:none;font-weight:500;cursor:pointer">
              <input type="checkbox" data-in="echo-self"> Auto-Echo Incoming
            </label>
          </div>
          <div class="ir-idval" data-el="my-id">${escapeHtml(localNodeId)}</div>
          <div class="ir-row">
            <button class="ir-btn sec" data-act="copy-id">Copy NodeID</button>
            <button class="ir-btn sec" data-act="copy-ticket">Copy Ticket</button>
            <button class="ir-btn sec" data-act="open-tab">Open 2nd Tab &amp; Auto-Pair ↗</button>
          </div>
        </div>

        <div class="ir-card">
          <div class="ir-card-h">
            <span>Connect to Remote Iroh Peer (Over Live Relay)</span>
            <span data-el="peer-mode-lbl" style="color:#7dd3fc"></span>
          </div>
          <div class="ir-row">
            <input class="ir-in mono grow" data-in="peer-id" value="${escapeHtml(initialPeerParam)}" placeholder="Paste 64-hex Peer NodeID or iroh://ticket…">
            <button class="ir-btn ok" data-act="dial-peer">Dial Peer</button>
          </div>
          <div class="ir-row">
            <button class="ir-btn" data-act="echo-peer">Echo Self via Live Relay</button>
            <button class="ir-btn sec" data-act="self-check">Verify DERP/DISCO/BLAKE3</button>
          </div>
        </div>
      </div>

      <div class="ir-stats" data-el="stats"></div>

      <div class="ir-lower">
        <div class="ir-panel">
          <div class="ir-panel-h">
            <span>Live End-to-End Encrypted QUIC v1 1-RTT Messages</span>
            <span data-el="alpn-lbl">ALPN: iroh/glorious-echo/1</span>
          </div>
          <div class="ir-feed" data-el="feed"></div>
          <form class="ir-row" data-el="msg-form">
            <input class="ir-in grow" data-in="msg-text" placeholder="Type message to encrypt in app.wasm &amp; send over live Iroh…">
            <button class="ir-btn" type="submit" data-act="send-msg" disabled>Send Encrypted</button>
          </form>
          <div class="ir-row">
            <button class="ir-btn sec" data-act="send-4kb" disabled>Send 4KB SHA-256 Burst</button>
            <button class="ir-btn danger" data-act="send-tamper" disabled>Send Tampered AEAD Probe</button>
          </div>
        </div>

        <div class="ir-panel">
          <div class="ir-panel-h">
            <span>Live Wire Capture (Click Any Frame for Hex &amp; QUIC Frames)</span>
            <span data-el="cap-count">0 frames</span>
          </div>
          <div class="ir-caplist" data-el="cap-list"></div>
          <div class="ir-insp" data-el="inspector">Click any live wire frame above to inspect raw bytes produced/verified by pure-Glorious <code>app.wasm</code>.</div>
        </div>
      </div>
    </div>
  `;
  container.appendChild(root);

  const connBadge = root.querySelector('[data-el="conn-badge"]');
  const quicBadge = root.querySelector('[data-el="quic-badge"]');
  const myIdEl = root.querySelector('[data-el="my-id"]');
  const peerModeLbl = root.querySelector('[data-el="peer-mode-lbl"]');
  const statsEl = root.querySelector('[data-el="stats"]');
  const feedEl = root.querySelector('[data-el="feed"]');
  const capListEl = root.querySelector('[data-el="cap-list"]');
  const capCountEl = root.querySelector('[data-el="cap-count"]');
  const inspEl = root.querySelector('[data-el="inspector"]');
  const transportSel = root.querySelector('[data-in="transport"]');
  const presetSel = root.querySelector('[data-in="preset"]');
  const relayUrlIn = root.querySelector('[data-in="relay-url"]');
  const peerIdIn = root.querySelector('[data-in="peer-id"]');
  const echoSelfCb = root.querySelector('[data-in="echo-self"]');
  const msgForm = root.querySelector('[data-el="msg-form"]');
  const msgTextIn = root.querySelector('[data-in="msg-text"]');
  const sendMsgBtn = root.querySelector('[data-act="send-msg"]');
  const send4kbBtn = root.querySelector('[data-act="send-4kb"]');
  const sendTamperBtn = root.querySelector('[data-act="send-tamper"]');

  if (initialRelayParam) {
    const match = RELAY_PRESETS.find((p) => p.url === initialRelayParam);
    presetSel.value = match ? match.id : 'custom';
  }

  function appendFeed(kind, meta, text) {
    const div = document.createElement('div');
    div.className = `ir-msg ${kind}`;
    div.innerHTML = (meta ? `<div class="ir-meta">${escapeHtml(meta)}</div>` : '') + `<div>${escapeHtml(text)}</div>`;
    feedEl.appendChild(div);
    while (feedEl.children.length > 80) feedEl.removeChild(feedEl.firstChild);
    feedEl.scrollTop = feedEl.scrollHeight;
    if (ctx.log && (kind === 'sys' || kind === 'err')) ctx.log(`[iroh] ${text}`);
  }

  function setConnBadge(label, cls) {
    activeTransportLabel = label;
    activeTransportClass = cls;
    connBadge.className = `ir-badge ${cls}`;
    connBadge.innerHTML = `<span class="ir-dot"></span><span>${escapeHtml(label)}</span>`;
  }

  function flushNode(handle, transport, isLocal) {
    if (!handle || !transport) return;
    const frames = api.popTxFrames(handle);
    for (const f of frames) transport.send(f);

    const events = api.popEvents(handle);
    for (const ev of events) {
      if (!isLocal) {
        // Show peer-side AEAD tamper rejection or burst verification clearly in the feed!
        if (ev.type === 'aead_rejected') {
          appendFeed('err', 'Echo Peer · RFC 9001 AEAD', `Tampered 1-RTT packet (${ev.bytes}B) REJECTED by peer AEAD tag check! (total rejected: ${ev.total_rejected})`);
        } else if (ev.type === 'burst_verified') {
          appendFeed('sys', 'Echo Peer · SHA-256', `Peer verified ${ev.bytes}B QUIC stream: ${ev.verified ? 'BYTE-FOR-BYTE MATCH ✓' : 'MISMATCH ✗'} (${ev.sha256.slice(0, 16)}…)`);
        }
        continue;
      }
      if (ev.type === 'relay_authed') {
        setConnBadge(transport.label, transport.kind === 'webtransport' ? 'wt' : 'ok');
        appendFeed('sys', 'iroh-relay-v2 Auth ✓', `Authenticated Ed25519 EndpointId ${ev.node_id.slice(0, 16)}… via pure-Glorious BLAKE3 + Ed25519 signature.`);
        api.sendPing(localHandle, Date.now());
        flushNode(localHandle, localTransport, true);
      } else if (ev.type === 'relay_denied') {
        setConnBadge('Auth Denied', 'bad');
        appendFeed('err', 'Relay Auth Denied', ev.reason || 'ServerDeniesAuth');
      } else if (ev.type === 'pong') {
        appendFeed('sys', 'Live Relay Pong', `Measured real relay RTT: ${ev.rtt_ms} ms (token ${ev.token})`);
      } else if (ev.type === 'peer_accepting') {
        appendFeed('sys', 'QUIC v1 Incoming', `Accepting TLS 1.3 + QUIC v1 Initial from peer ${ev.peer_id.slice(0, 16)}…`);
      } else if (ev.type === 'quic_established') {
        appendFeed('sys', 'QUIC v1 + TLS 1.3 Established ✓', `Peer ${ev.peer_id.slice(0, 16)}… · ALPN ${ev.alpn} · Ed25519 Mutual Auth ${ev.ed25519_verified ? 'VERIFIED ✓' : 'UNVERIFIED'} · sRTT ${ev.srtt_ms}ms`);
      } else if (ev.type === 'message') {
        appendFeed('rx', `${ev.is_echo ? 'Echo Reply' : 'Peer'} (${ev.from.slice(0, 12)}…) · stream #${ev.stream_id} · ${ev.bytes}B AEAD ✓`, ev.text);
      } else if (ev.type === 'burst_verified') {
        appendFeed('rx', `Incoming 4KB Stream · stream #${ev.stream_id}`, `Received ${ev.bytes}B · SHA-256 ${ev.verified ? 'VERIFIED ✓' : 'MISMATCH ✗'} (${ev.sha256.slice(0, 20)}…)`);
      } else if (ev.type === 'aead_rejected') {
        appendFeed('err', 'RFC 9001 AEAD Reject', `Dropped corrupted/tampered incoming QUIC packet (${ev.bytes}B) — AEAD tag mismatch!`);
      } else if (ev.type === 'endpoint_gone') {
        appendFeed('sys', 'Relay EndpointGone', `Peer ${ev.peer_id.slice(0, 16)}… disconnected from relay.`);
      } else if (ev.type === 'relay_status') {
        appendFeed('sys', 'Relay Status', `Server status: ${ev.status}`);
      }
    }

    if (isLocal) renderAll();
  }

  function renderInspector() {
    if (selectedCapId === null || !localHandle) return;
    const info = api.inspectCapture(localHandle, selectedCapId);
    if (!info || info.error) return;
    const aeadCol = info.aead === 'verified' ? '#34d399'
      : info.aead === 'sealed' ? '#7dd3fc'
      : (info.aead === 'rejected' || info.aead === 'tampered') ? '#fb7185'
      : '#94a3b8';
    const framesHtml = (info.frames || []).length > 0
      ? info.frames.map((f) => `<div>• <span style="color:#93c5fd">[${escapeHtml(f.space)} PN=${f.pn}]</span> ${escapeHtml(f.frame)}</div>`).join('')
      : '<div>• (Relay control frame / outer envelope)</div>';
    inspEl.innerHTML = `
      <div><strong>Frame #${info.id}</strong> · ${info.dir === 'tx' ? 'TX ↑' : 'RX ↓'} · <span style="color:#fbbf24">${escapeHtml(info.ft)}</span> · ${info.size}B${info.kind !== '-' ? ` · QUIC ${escapeHtml(info.kind)}` : ''}</div>
      <div style="color:${aeadCol};font-weight:700;margin:3px 0">AEAD / Auth: ${escapeHtml(info.aead.toUpperCase())} — ${escapeHtml(info.summary)}</div>
      <div style="margin:3px 0"><strong>Decoded Frames:</strong>${framesHtml}</div>
      <div style="color:#64748b">Wire Hex (first 64B): <span style="color:#94a3b8">${escapeHtml(info.wire_hex)}</span></div>
    `;
  }

  function renderAll() {
    if (destroyed || !localHandle) return;
    lastSnap = api.snapshot(localHandle);
    if (!lastSnap) return;
    const s = lastSnap;

    myIdEl.textContent = s.node_id;
    const qOk = s.quic_established;
    quicBadge.textContent = qOk
      ? `QUIC v1 + TLS 1.3 · Ed25519 ${s.ed25519_verified ? 'Verified ✓' : 'OK'}`
      : (s.has_peer ? 'QUIC Handshaking…' : 'QUIC Idle');
    quicBadge.className = `ir-badge ${qOk ? 'ok' : (s.has_peer ? 'warn' : '')}`;

    sendMsgBtn.disabled = !qOk;
    send4kbBtn.disabled = !qOk;
    sendTamperBtn.disabled = !qOk;

    const rttText = s.relay_rtt_ms >= 0 ? `${s.relay_rtt_ms} ms` : '—';
    const srttText = s.quic_established ? `${s.srtt_ms} ms` : '—';
    statsEl.innerHTML = [
      ['Relay RTT', rttText],
      ['QUIC sRTT', srttText],
      ['cwnd', `${s.cwnd} B`],
      ['Wire TX / RX', `${s.tx_bytes}B / ${s.rx_bytes}B`],
      ['Relay Frames', `${s.tx_frames}↑ / ${s.rx_frames}↓`],
      ['AEAD OK / Rej', `${s.aead_ok} / ${s.aead_rejected}`],
      ['Messages', `${s.msgs_sent}↑ / ${s.msgs_recv}↓`],
    ].map(([k, v]) => `<div class="ir-stat"><div class="ir-stat-k">${k}</div><div class="ir-stat-v">${escapeHtml(v)}</div></div>`).join('');

    const caps = s.captures || [];
    capCountEl.textContent = `${caps.length} recent frames`;
    capListEl.innerHTML = '';
    for (const c of caps.slice(-18).reverse()) {
      const row = document.createElement('div');
      const isBad = c.aead === 'rejected' || c.aead === 'tampered';
      row.className = `ir-caprow${isBad ? ' rej' : ''}${selectedCapId === c.id ? ' sel' : ''}`;
      const dirBadge = c.dir === 'tx' ? '↑ TX' : '↓ RX';
      const label = c.layer === 'quic' ? `QUIC ${c.kind}` : c.ft;
      row.innerHTML = `
        <span>#${c.id} <strong>${dirBadge}</strong> <span style="color:${c.layer === 'quic' ? '#38bdf8' : '#fbbf24'}">${escapeHtml(label)}</span> ${escapeHtml(c.summary).slice(0, 42)}</span>
        <span>${c.size}B</span>
      `;
      row.onclick = () => { selectedCapId = c.id; renderInspector(); renderAll(); };
      capListEl.appendChild(row);
    }
    if (selectedCapId !== null) renderInspector();
  }

  function teardownEchoPeer() {
    if (echoTransport) { echoTransport.close(); echoTransport = null; }
    if (echoHandle) { api.destroyNode(echoHandle); echoHandle = 0; echoNodeId = ''; }
  }

  function teardownAllTransports() {
    teardownEchoPeer();
    if (localTransport) { localTransport.close(); localTransport = null; }
    localSwitch = null;
  }

  async function openTransportFor(handle, isLocal, mode, url, seq) {
    const onFrame = (u8) => {
      if (destroyed || seq !== connSeq || !handle) return;
      api.onRelayFrame(handle, u8, Date.now());
      flushNode(handle, isLocal ? localTransport : echoTransport, isLocal);
    };

    if (mode === 'loopback') {
      if (!localSwitch) localSwitch = createLocalWireSwitch();
      const tr = localSwitch.attach(onFrame);
      if (isLocal) {
        setConnBadge('Local Wire Loopback', 'warn');
        appendFeed('sys', 'Loopback Mode', 'Using in-page wire loopback (same pure-Glorious iroh-relay-v2 + QUIC v1 binary frames).');
      }
      return tr;
    }

    if (mode === 'broadcast') {
      return createBroadcastTransport('glorious-iroh-live-v2', {
        onFrame,
        onStatus: (lbl, cls) => { if (isLocal) setConnBadge(lbl, cls); },
        onLog: (m) => { if (isLocal) appendFeed('sys', 'BroadcastChannel', m); },
      });
    }

    const wsUrl = toWsUrl(url);
    const httpsUrl = toHttpsUrl(url);

    // Real W3C WebTransport attempt when WebTransport mode is chosen!
    if (mode === 'live_wt') {
      try {
        const wt = await openWebTransportSession(httpsUrl, {
          onFrame,
          onClose: (reason) => { if (isLocal && seq === connSeq) setConnBadge(reason, 'bad'); },
          onLog: (m) => { if (isLocal) appendFeed('sys', 'WebTransport', m); },
        });
        if (destroyed || seq !== connSeq) { wt.close(); return null; }
        if (isLocal) {
          setConnBadge(wt.label, 'wt');
          appendFeed('sys', 'WebTransport Active ✓', `Connected via HTTP/3 QUIC WebTransport to ${httpsUrl}`);
        }
        return wt;
      } catch (err) {
        if (isLocal) {
          appendFeed('sys', 'WebTransport → WSS Fallback', `${err.message || err}. Falling back to Live Iroh Relay WebSocket (${wsUrl})…`);
        }
      }
    }

    return openRelayWebSocket(wsUrl, {
      onOpen: (proto) => {
        if (isLocal && seq === connSeq) {
          setConnBadge(`Live Relay (${proto})`, 'warn');
          appendFeed('sys', 'WebSocket Connected', `Opened ${wsUrl} (negotiated ${proto}). Waiting for ServerChallenge…`);
        }
      },
      onFrame,
      onError: (msg) => {
        if (isLocal && seq === connSeq) {
          setConnBadge('Relay Unreachable', 'bad');
          appendFeed('err', 'Transport Error', `${msg}. Tip: switch Transport to BroadcastChannel or Local Wire Loopback if offline.`);
        }
      },
      onClose: (msg) => {
        if (isLocal && seq === connSeq) {
          setConnBadge('Disconnected', 'warn');
          appendFeed('sys', 'Relay Closed', msg);
        }
      },
      onLog: (m) => { if (isLocal) appendFeed('sys', 'Iroh Relay', m); },
    });
  }

  function waitForRelayAuth(handle, seq, timeoutMs = 7000) {
    return new Promise((resolve, reject) => {
      const t0 = Date.now();
      const iv = setInterval(() => {
        if (destroyed || seq !== connSeq || !handle) { clearInterval(iv); reject(new Error('cancelled')); return; }
        const s = api.snapshot(handle);
        if (s && s.relay_authed) { clearInterval(iv); resolve(s); }
        else if (Date.now() - t0 > timeoutMs) { clearInterval(iv); reject(new Error('Relay authentication timed out')); }
      }, 35);
    });
  }

  async function startEchoPeerAndDial(seq) {
    teardownEchoPeer();
    echoHandle = api.createNode(randomBytes(32), true);
    echoNodeId = api.getNodeId(echoHandle);
    peerModeLbl.textContent = `Live Echo Peer (${echoNodeId.slice(0, 10)}…)`;
    peerIdIn.value = echoNodeId;

    if (transportMode === 'broadcast') {
      appendFeed('sys', 'Two-Tab Mode', 'Echo peer disabled in BroadcastChannel mode — click "Open 2nd Tab & Auto-Pair" or paste another tab\'s NodeID!');
      return;
    }

    appendFeed('sys', 'Live Echo Peer', `Spawning 2nd independent WASM Iroh node (${echoNodeId.slice(0, 16)}…) on ${transportMode === 'loopback' ? 'Loopback' : toWsUrl(relayUrl)}…`);
    echoTransport = await openTransportFor(echoHandle, false, transportMode, relayUrl, seq);
    if (!echoTransport) return;
    if (destroyed || seq !== connSeq) { echoTransport.close(); echoTransport = null; return; }

    try {
      await Promise.all([
        waitForRelayAuth(localHandle, seq),
        waitForRelayAuth(echoHandle, seq),
      ]);
      if (destroyed || seq !== connSeq) return;
      appendFeed('sys', 'Dialing QUIC v1', `Initiating real RFC 9000/9001 QUIC v1 + TLS 1.3 handshake to Echo Peer ${echoNodeId.slice(0, 16)}… over live relay!`);
      api.connectPeer(localHandle, echoNodeId, Date.now());
      flushNode(localHandle, localTransport, true);
    } catch (err) {
      if (!destroyed && seq === connSeq) {
        appendFeed('err', 'Echo Peer Timeout', err.message || String(err));
      }
    }
  }

  async function connectAll({ autoEcho = true, dialPeerHex = '' } = {}) {
    const seq = ++connSeq;
    teardownAllTransports();
    // Recreate local handle cleanly on transport switch so relay auth state resets cleanly while keeping identity!
    api.destroyNode(localHandle);
    localHandle = api.createNode(localSeed, echoSelfCb.checked);
    localNodeId = api.getNodeId(localHandle);
    selectedCapId = null;
    setConnBadge('Connecting…', 'warn');
    renderAll();

    try {
      localTransport = await openTransportFor(localHandle, true, transportMode, relayUrl, seq);
      if (!localTransport) return;
      if (destroyed || seq !== connSeq) { localTransport.close(); localTransport = null; return; }

      if (dialPeerHex) {
        peerModeLbl.textContent = `Remote Peer (${dialPeerHex.slice(0, 10)}…)`;
        await waitForRelayAuth(localHandle, seq);
        if (destroyed || seq !== connSeq) return;
        appendFeed('sys', 'Dialing Remote Peer', `Sending real QUIC v1 Initial to ${dialPeerHex.slice(0, 16)}… over live relay!`);
        api.connectPeer(localHandle, dialPeerHex, Date.now());
        flushNode(localHandle, localTransport, true);
      } else if (autoEcho && transportMode !== 'broadcast') {
        await startEchoPeerAndDial(seq);
      } else {
        peerModeLbl.textContent = 'Listening for incoming peers';
      }
    } catch (err) {
      if (!destroyed && seq === connSeq) {
        setConnBadge('Error', 'bad');
        appendFeed('err', 'Connect Error', err.message || String(err));
      }
    }
  }

  // RFC 9002 PTO timeout pump (250ms cadence)
  tickTimer = setInterval(() => {
    if (destroyed) return;
    const now = Date.now();
    if (localHandle && localTransport) {
      if (api.tick(localHandle, now) > 0) flushNode(localHandle, localTransport, true);
    }
    if (echoHandle && echoTransport) {
      if (api.tick(echoHandle, now) > 0) flushNode(echoHandle, echoTransport, false);
    }
  }, 250);

  // UI Wire-up
  transportSel.onchange = () => {
    transportMode = transportSel.value;
    const isRemote = transportMode === 'live_auto' || transportMode === 'live_wt';
    presetSel.disabled = !isRemote;
    relayUrlIn.disabled = !isRemote;
    connectAll({ autoEcho: transportMode !== 'broadcast' });
  };

  presetSel.onchange = () => {
    const found = RELAY_PRESETS.find((p) => p.id === presetSel.value);
    if (found && found.url) {
      relayUrl = found.url;
      relayUrlIn.value = relayUrl;
      connectAll({ autoEcho: true });
    } else {
      relayUrlIn.focus();
    }
  };

  root.querySelector('[data-act="apply-relay"]').onclick = () => {
    relayUrl = relayUrlIn.value.trim() || RELAY_PRESETS[0].url;
    connectAll({ autoEcho: true });
  };

  root.querySelector('[data-act="reconnect"]').onclick = () => {
    const parsed = parsePeerInput(peerIdIn.value);
    connectAll({ autoEcho: !parsed.peerId || parsed.peerId === echoNodeId, dialPeerHex: parsed.peerId && parsed.peerId !== echoNodeId ? parsed.peerId : '' });
  };

  root.querySelector('[data-act="ping"]').onclick = () => {
    if (!localHandle || !localTransport) return;
    api.sendPing(localHandle, Date.now());
    flushNode(localHandle, localTransport, true);
  };

  echoSelfCb.onchange = () => {
    api.setEchoMode(localHandle, echoSelfCb.checked);
    appendFeed('sys', 'Auto-Echo', echoSelfCb.checked ? 'Enabled: incoming peer messages will be echoed back automatically.' : 'Disabled.');
  };

  root.querySelector('[data-act="copy-id"]').onclick = async () => {
    try { await navigator.clipboard.writeText(localNodeId); appendFeed('sys', 'Copied', `Copied NodeID ${localNodeId.slice(0, 20)}… to clipboard.`); }
    catch (_) { appendFeed('sys', 'NodeID', localNodeId); }
  };

  root.querySelector('[data-act="copy-ticket"]').onclick = async () => {
    const ticket = `iroh://${localNodeId}@${encodeURIComponent(relayUrl)}`;
    try { await navigator.clipboard.writeText(ticket); appendFeed('sys', 'Copied Ticket', ticket); }
    catch (_) { appendFeed('sys', 'Ticket', ticket); }
  };

  root.querySelector('[data-act="open-tab"]').onclick = () => {
    // Enable auto-echo on this tab or leave ready for live two-tab chat!
    teardownEchoPeer();
    peerModeLbl.textContent = 'Waiting for Tab 2…';
    const u = new URL(window.location.href);
    u.searchParams.set('iroh_peer', localNodeId);
    u.searchParams.set('iroh_relay', relayUrl);
    if (!u.hash) u.hash = '#id=iroh_quic';
    window.open(u.toString(), '_blank', 'noopener');
    appendFeed('sys', 'Two-Tab Auto-Pair', `Opened Tab 2 pre-configured to dial your NodeID (${localNodeId.slice(0, 16)}…) over the live Iroh Relay!`);
  };

  root.querySelector('[data-act="dial-peer"]').onclick = () => {
    const parsed = parsePeerInput(peerIdIn.value);
    if (!parsed.peerId) {
      appendFeed('err', 'Invalid NodeID', 'Enter a 64-character hex Ed25519 EndpointId or iroh://<nodeId>@<relay> ticket.');
      return;
    }
    if (parsed.relayUrl && parsed.relayUrl !== relayUrl) {
      relayUrl = parsed.relayUrl;
      relayUrlIn.value = relayUrl;
      connectAll({ autoEcho: false, dialPeerHex: parsed.peerId });
      return;
    }
    teardownEchoPeer();
    peerModeLbl.textContent = `Remote Peer (${parsed.peerId.slice(0, 10)}…)`;
    appendFeed('sys', 'Dialing Peer', `Initiating QUIC v1 + TLS 1.3 handshake to ${parsed.peerId.slice(0, 16)}…`);
    api.connectPeer(localHandle, parsed.peerId, Date.now());
    flushNode(localHandle, localTransport, true);
  };

  root.querySelector('[data-act="echo-peer"]').onclick = () => {
    startEchoPeerAndDial(connSeq);
  };

  root.querySelector('[data-act="self-check"]').onclick = () => {
    const res = api.selfCheck(localHandle);
    if (res) {
      appendFeed('sys', 'packages/iroh/ Self-Check ✓', `DERP RelayFrame codec: ${res.derp_codec ? 'OK ✓' : 'FAIL'} · DISCO ChaCha20-Poly1305: ${res.disco_aead ? 'OK ✓' : 'FAIL'} · BLAKE3: ${res.blake3_hex.slice(0, 16)}…`);
    }
  };

  msgForm.onsubmit = (ev) => {
    ev.preventDefault();
    const txt = msgTextIn.value.trim();
    if (!txt) return;
    const sid = api.sendMessage(localHandle, txt, Date.now());
    if (sid >= 0) {
      appendFeed('tx', `You · QUIC 1-RTT stream #${sid} · AEAD Sealed`, txt);
      msgTextIn.value = '';
      flushNode(localHandle, localTransport, true);
    }
  };

  send4kbBtn.onclick = () => {
    const sid = api.send4kbBurst(localHandle, Date.now());
    if (sid >= 0) {
      appendFeed('tx', `You · 4KB Burst (stream #${sid})`, 'Sent 4,096B payload + SHA-256 digest encrypted in QUIC v1 1-RTT frames over live relay.');
      flushNode(localHandle, localTransport, true);
    }
  };

  sendTamperBtn.onclick = () => {
    const n = api.sendTamperedProbe(localHandle, Date.now());
    if (n > 0) {
      appendFeed('err', 'AEAD Tamper Probe Sent', 'Flipped 1 byte inside live encrypted QUIC 1-RTT ciphertext (XOR 0xFF) — watch peer reject it!');
      flushNode(localHandle, localTransport, true);
    }
  };

  // Initial live connection!
  const initialParsed = parsePeerInput(initialPeerParam);
  connectAll({ autoEcho: !initialParsed.peerId, dialPeerHex: initialParsed.peerId });

  function teardown() {
    destroyed = true;
    connSeq += 1;
    if (tickTimer) { clearInterval(tickTimer); tickTimer = null; }
    teardownAllTransports();
    api.destroyNode(localHandle);
    localHandle = 0;
    api.dispose();
    container.innerHTML = '';
  }

  return {
    destroy: teardown,
    unmount: teardown,
    async onRecompile(wasmBytes) {
      if (!wasmBytes || destroyed) return;
      teardownAllTransports();
      api.destroyNode(localHandle);
      api.dispose();
      api = await loadIrohWasm(wasmBytes);
      localHandle = api.createNode(localSeed, echoSelfCb.checked);
      localNodeId = api.getNodeId(localHandle);
      appendFeed('sys', 'Hot-Reloaded app.wasm', `Recompiled pure-Glorious WASM engine live (${wasmBytes.length} bytes).`);
      connectAll({ autoEcho: transportMode !== 'broadcast' });
    },
  };
}
