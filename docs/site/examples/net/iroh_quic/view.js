// Live Iroh / QUIC v1 + TLS 1.3 Network Simulator — Interactive Browser View
// 100% real pure-Glorious RFC 9000/9001/9002 + TLS 1.3 + Iroh Relay compiled to WASM.

const dec = new TextDecoder();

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
        else arr.fill(0x33);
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

async function loadQuicWasm(wasmBytesOrUrl) {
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

  return {
    raw: ex,
    create(seed) { return ex.sim_create(BigInt(seed)); },
    destroy(h) { if (h) ex.sim_destroy(h); },
    setConfig(h, loss, lat, nat) { ex.sim_set_config(h, loss | 0, lat | 0, nat ? 1 : 0); },
    step(h, dtMs) { return ex.sim_step(h, dtMs | 0); },
    send4kb(h) { return ex.sim_send_4kb(h); },
    tamper(h) { return ex.sim_tamper_inflight(h); },
    snapshot(h) {
      const n = ex.sim_get_snapshot(h, outBuf, BUF_CAP);
      if (n <= 0) return null;
      return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
    },
    inspect(h, pktId) {
      const n = ex.sim_inspect_packet(h, pktId | 0, outBuf, BUF_CAP);
      if (n <= 0) return null;
      return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
    },
    dispose() { ex.dealloc(outBuf); }
  };
}

const STYLE = `
.iq-root{font-family:Inter,ui-sans-serif,system-ui,-apple-system,sans-serif;background:#0a0f1e;color:#e6edf7;border:1px solid #1e2a45;border-radius:14px;overflow:hidden;box-shadow:0 16px 40px rgba(0,0,0,.45)}
.iq-hdr{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:10px;padding:12px 16px;background:linear-gradient(135deg,#101a34,#0c1326);border-bottom:1px solid #1e2a45}
.iq-title{font-size:15px;font-weight:700;display:flex;align-items:center;gap:8px}
.iq-badge{font-size:11px;font-weight:600;padding:3px 8px;border-radius:999px;background:#162544;color:#7dd3fc;border:1px solid #264373}
.iq-badge.ok{background:#0f2e22;color:#34d399;border-color:#1c5e42}
.iq-badge.warn{background:#3b260b;color:#fbbf24;border-color:#78440c}
.iq-badge.bad{background:#3a141c;color:#fb7185;border-color:#7f1d1d}
.iq-controls{display:flex;flex-wrap:wrap;gap:12px;align-items:center;padding:10px 16px;background:#0d1428;border-bottom:1px solid #1e2a45}
.iq-ctrl{display:flex;align-items:center;gap:7px;font-size:12px;color:#cbd5e1}
.iq-ctrl input[type="range"]{width:105px;accent-color:#38bdf8}
.iq-btn{background:#2563eb;color:#fff;border:none;border-radius:8px;padding:7px 11px;font-size:12px;font-weight:600;cursor:pointer;transition:.15s}
.iq-btn:hover{background:#3b82f6}
.iq-btn:disabled{opacity:.45;cursor:not-allowed}
.iq-btn.danger{background:#be123c}
.iq-btn.danger:hover{background:#e11d48}
.iq-btn.sec{background:#182442;color:#cbd5e1;border:1px solid #2b3d68}
.iq-btn.sec:hover{background:#22335c;color:#fff}
.iq-btn.toggle-on{background:#b45309;color:#fef3c7;border:1px solid #f59e0b}
.iq-stage{padding:12px 16px;display:flex;flex-direction:column;gap:12px}
.iq-canvas{width:100%;height:260px;display:block;border-radius:10px;background:#060a14;border:1px solid #1d2b4a;cursor:pointer}
.iq-stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(125px,1fr));gap:8px}
.iq-stat{background:#0f172d;border:1px solid #1d2b4a;border-radius:9px;padding:8px 10px}
.iq-stat-k{font-size:10px;text-transform:uppercase;letter-spacing:.6px;color:#94a3b8}
.iq-stat-v{font-size:14px;font-weight:700;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;margin-top:2px;color:#f1f5f9}
.iq-lower{display:grid;grid-template-columns:1.2fr 1fr;gap:12px}
@media(max-width:860px){.iq-lower{grid-template-columns:1fr}}
.iq-panel{background:#0d1428;border:1px solid #1d2b4a;border-radius:10px;padding:10px 12px;display:flex;flex-direction:column;gap:8px}
.iq-panel-h{font-size:11px;font-weight:700;text-transform:uppercase;letter-spacing:.6px;color:#94a3b8;display:flex;justify-content:space-between;align-items:center}
.iq-graph{width:100%;height:145px;display:block;border-radius:8px;background:#060a14;border:1px solid #18233d}
.iq-pktlist{max-height:175px;overflow-y:auto;display:flex;flex-direction:column;gap:4px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px}
.iq-pktrow{display:flex;justify-content:space-between;gap:8px;padding:5px 8px;border-radius:6px;background:#0a1122;border:1px solid #17233f;cursor:pointer}
.iq-pktrow:hover{border-color:#38bdf8}
.iq-pktrow.sel{background:#172554;border-color:#60a5fa}
.iq-pktrow.rej{background:#2d0d16;border-color:#f43f5e;color:#fda4af}
.iq-pktrow.drop{background:#24140d;border-color:#ea580c;color:#fdba74}
.iq-insp{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px;line-height:1.5;color:#cbd5e1;background:#060a14;border:1px solid #18233d;border-radius:8px;padding:9px;word-break:break-all}
`;

const KIND_COLOR = {
  Initial: '#f59e0b',
  Handshake: '#a78bfa',
  '1-RTT': '#38bdf8'
};

export async function mount(container, ctx = {}) {
  let destroyed = false;
  const wasmSrc = ctx.wasmBytes || ctx.wasmUrl || new URL('./app.wasm', import.meta.url).href;
  let api = await loadQuicWasm(wasmSrc);
  let seedCounter = 42;
  let simHandle = api.create(seedCounter);
  let lossPct = 0;
  let latencyMs = 55;
  let natBlocked = false;
  let paused = false;
  let selectedPktId = null;
  let lastSnap = api.snapshot(simHandle);
  let pktScreenPos = [];
  let rafId = 0;
  let lastFrameTs = performance.now();

  container.innerHTML = '';
  const styleEl = document.createElement('style');
  styleEl.textContent = STYLE;
  container.appendChild(styleEl);

  const root = document.createElement('div');
  root.className = 'iq-root';
  root.innerHTML = `
    <div class="iq-hdr">
      <div class="iq-title">
        <span>Iroh QUIC v1 + TLS 1.3 Live Simulator</span>
        <span class="iq-badge" data-el="tls-badge">Handshaking...</span>
        <span class="iq-badge" data-el="route-badge">Direct UDP</span>
      </div>
      <div style="display:flex;gap:6px;flex-wrap:wrap">
        <button class="iq-btn sec" data-act="pause">Pause</button>
        <button class="iq-btn sec" data-act="reset">Reset &amp; Replay Handshake</button>
      </div>
    </div>
    <div class="iq-controls">
      <label class="iq-ctrl">Packet Loss <input type="range" min="0" max="50" step="1" value="0" data-in="loss"><strong data-val="loss">0%</strong></label>
      <label class="iq-ctrl">Latency <input type="range" min="15" max="220" step="5" value="55" data-in="lat"><strong data-val="lat">55ms</strong></label>
      <button class="iq-btn sec" data-act="nat">NAT Blocked (Relay Mode): OFF</button>
      <button class="iq-btn" data-act="send4k">Send 4KB Stream</button>
      <button class="iq-btn danger" data-act="tamper">Tamper In-Flight Byte</button>
    </div>
    <div class="iq-stage">
      <canvas class="iq-canvas" data-el="net-canvas"></canvas>
      <div class="iq-stats" data-el="stats"></div>
      <div class="iq-lower">
        <div class="iq-panel">
          <div class="iq-panel-h"><span>Packet Capture (Click Any Packet to Decrypt &amp; Inspect)</span><span data-el="pkt-count">0 pkts</span></div>
          <div class="iq-pktlist" data-el="pkt-list"></div>
          <div class="iq-insp" data-el="inspector">Click any packet in flight or in the capture log above to inspect its decrypted QUIC frames and RFC 9001 AEAD status.</div>
        </div>
        <div class="iq-panel">
          <div class="iq-panel-h"><span>RFC 9002 Congestion Window (cwnd) &amp; sRTT</span><span data-el="cwnd-lbl"></span></div>
          <canvas class="iq-graph" data-el="cwnd-canvas"></canvas>
          <div class="iq-insp" data-el="stream-box">Stream Integrity: Ready — click <strong>Send 4KB Stream</strong> to stream 4,096 bytes over QUIC 1-RTT &amp; verify SHA-256 on arrival.</div>
        </div>
      </div>
    </div>
  `;
  container.appendChild(root);

  const netCanvas = root.querySelector('[data-el="net-canvas"]');
  const cwndCanvas = root.querySelector('[data-el="cwnd-canvas"]');
  const tlsBadge = root.querySelector('[data-el="tls-badge"]');
  const routeBadge = root.querySelector('[data-el="route-badge"]');
  const statsEl = root.querySelector('[data-el="stats"]');
  const pktListEl = root.querySelector('[data-el="pkt-list"]');
  const pktCountEl = root.querySelector('[data-el="pkt-count"]');
  const inspEl = root.querySelector('[data-el="inspector"]');
  const streamBox = root.querySelector('[data-el="stream-box"]');
  const cwndLbl = root.querySelector('[data-el="cwnd-lbl"]');
  const lossInput = root.querySelector('[data-in="loss"]');
  const latInput = root.querySelector('[data-in="lat"]');
  const lossVal = root.querySelector('[data-val="loss"]');
  const latVal = root.querySelector('[data-val="lat"]');
  const natBtn = root.querySelector('[data-act="nat"]');
  const sendBtn = root.querySelector('[data-act="send4k"]');
  const tamperBtn = root.querySelector('[data-act="tamper"]');
  const pauseBtn = root.querySelector('[data-act="pause"]');
  const resetBtn = root.querySelector('[data-act="reset"]');

  function syncConfig() {
    api.setConfig(simHandle, lossPct, latencyMs, natBlocked);
    natBtn.textContent = `NAT Blocked (Relay Mode): ${natBlocked ? 'ON' : 'OFF'}`;
    natBtn.className = `iq-btn ${natBlocked ? 'toggle-on' : 'sec'}`;
    routeBadge.textContent = natBlocked ? 'Iroh Relay (DERP Frames)' : 'Direct UDP';
    routeBadge.className = `iq-badge ${natBlocked ? 'warn' : ''}`;
  }
  syncConfig();

  lossInput.oninput = () => { lossPct = parseInt(lossInput.value, 10); lossVal.textContent = `${lossPct}%`; syncConfig(); };
  latInput.oninput = () => { latencyMs = parseInt(latInput.value, 10); latVal.textContent = `${latencyMs}ms`; syncConfig(); };
  natBtn.onclick = () => { natBlocked = !natBlocked; syncConfig(); };
  sendBtn.onclick = () => {
    const sid = api.send4kb(simHandle);
    if (sid >= 0) {
      lastSnap = api.snapshot(simHandle);
      renderDom();
    }
  };
  tamperBtn.onclick = () => {
    const pid = api.tamper(simHandle);
    if (pid > 0) selectedPktId = pid;
    lastSnap = api.snapshot(simHandle);
    renderInspector();
    renderDom();
  };
  pauseBtn.onclick = () => { paused = !paused; pauseBtn.textContent = paused ? 'Resume' : 'Pause'; };
  resetBtn.onclick = () => {
    api.destroy(simHandle);
    seedCounter += 1;
    simHandle = api.create(seedCounter);
    selectedPktId = null;
    syncConfig();
    lastSnap = api.snapshot(simHandle);
    renderDom();
    renderInspector();
  };

  netCanvas.onclick = (ev) => {
    const rect = netCanvas.getBoundingClientRect();
    const mx = ev.clientX - rect.left;
    const my = ev.clientY - rect.top;
    let best = null;
    let bestD = 26;
    for (const p of pktScreenPos) {
      const d = Math.hypot(p.x - mx, p.y - my);
      if (d < bestD) { bestD = d; best = p.id; }
    }
    if (best !== null) {
      selectedPktId = best;
      renderInspector();
      renderPacketList();
    }
  };

  function renderInspector() {
    if (selectedPktId === null) return;
    const info = api.inspect(simHandle, selectedPktId);
    if (!info || info.error) return;
    const stText = info.status === 0 ? 'IN FLIGHT'
      : info.status === 1 ? 'DELIVERED & AEAD VERIFIED ✓'
      : info.status === 2 ? 'DROPPED BY PACKET LOSS ✕'
      : 'AEAD TAG VERIFICATION REJECTED ✗ (RFC 9001)';
    const stColor = info.status === 1 ? '#34d399' : info.status === 3 ? '#fb7185' : info.status === 2 ? '#fb923c' : '#7dd3fc';
    const framesHtml = (info.frames || []).map((f) =>
      `<div>• <span style="color:#93c5fd">[${f.space} PN=${f.pn}]</span> ${f.frame}</div>`
    ).join('') || '<div>• PADDING</div>';
    inspEl.innerHTML = `
      <div><strong>Packet #${info.id}</strong> · ${info.from} → ${info.to} · <span style="color:${KIND_COLOR[info.kind] || '#38bdf8'}">${info.kind}</span> · ${info.size}B · ${info.relay ? 'via Iroh Relay' : 'Direct UDP'}</div>
      <div style="color:${stColor};font-weight:700;margin:3px 0">${stText}${info.tampered ? ` (Byte @${info.tamper_offset} XOR 0xFF)` : ''}</div>
      <div style="margin:4px 0"><strong>Decrypted QUIC Frames:</strong>${framesHtml}</div>
      <div style="color:#64748b">Wire Hex (first 48B): <span style="color:#94a3b8">${info.wire_hex}</span></div>
    `;
  }

  function renderPacketList() {
    if (!lastSnap) return;
    const pkts = lastSnap.packets || [];
    pktCountEl.textContent = `${pkts.length} recent pkts`;
    const recent = pkts.slice(-14).reverse();
    pktListEl.innerHTML = '';
    for (const p of recent) {
      const row = document.createElement('div');
      const cls = p.status === 3 ? ' rej' : p.status === 2 ? ' drop' : '';
      row.className = `iq-pktrow${cls}${selectedPktId === p.id ? ' sel' : ''}`;
      const badge = p.status === 3 ? 'AEAD REJECT' : p.status === 2 ? 'LOST' : p.status === 0 ? 'IN-FLIGHT' : 'OK';
      row.innerHTML = `
        <span>#${p.id} ${p.from === 'cli' ? 'C→S' : 'S→C'}${p.relay ? ' [RLY]' : ''} <strong style="color:${KIND_COLOR[p.kind] || '#38bdf8'}">${p.kind}</strong> ${p.summary}</span>
        <span>${p.size}B · ${badge}</span>
      `;
      row.onclick = () => { selectedPktId = p.id; renderInspector(); renderPacketList(); };
      pktListEl.appendChild(row);
    }
  }

  function renderDom() {
    if (!lastSnap) return;
    const s = lastSnap;
    tlsBadge.textContent = s.established ? `TLS 1.3 Established · ALPN ${s.alpn}` : 'TLS 1.3 Handshaking...';
    tlsBadge.className = `iq-badge ${s.established ? 'ok' : 'warn'}`;
    sendBtn.disabled = !s.established;
    tamperBtn.textContent = s.tamper_armed ? 'Tamper ARMED (Next Pkt!)' : 'Tamper In-Flight Byte';

    statsEl.innerHTML = [
      ['cwnd', `${s.cwnd} B`],
      ['sRTT', `${s.srtt_ms} ms`],
      ['In-Flight', `${s.inflight} B`],
      ['TX / RX Pkts', `${s.tx_pkts} / ${s.rx_pkts}`],
      ['Retransmits', `${s.retransmits}`],
      ['AEAD Rejected', `${s.tamper_rejected}`],
      ['Dropped / Relayed', `${s.dropped} / ${s.relayed}`],
      ['Stream Bytes', `${s.stream_recv} / ${s.stream_sent}`]
    ].map(([k, v]) => `<div class="iq-stat"><div class="iq-stat-k">${k}</div><div class="iq-stat-v">${v}</div></div>`).join('');

    cwndLbl.textContent = `cwnd ${s.cwnd}B · ssthresh ${s.ssthresh > 500000 ? '∞' : s.ssthresh + 'B'} · sRTT ${s.srtt_ms}ms`;

    if (s.streams_done > 0) {
      streamBox.innerHTML = `
        <div style="color:${s.stream_verified ? '#34d399' : '#fb7185'};font-weight:700">
          ${s.streams_done} Stream(s) Delivered (${s.stream_recv}B) · SHA-256 ${s.stream_verified ? 'VERIFIED BYTE-FOR-BYTE ✓' : 'MISMATCH ✗'}
        </div>
        <div style="color:#94a3b8;margin-top:3px">Digest: ${s.stream_sha256}</div>
      `;
    }
    renderPacketList();
    if (selectedPktId !== null) renderInspector();
  }

  function drawNetworkCanvas() {
    const s = lastSnap;
    if (!s) return;
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = netCanvas.clientWidth || 720;
    const h = netCanvas.clientHeight || 260;
    if (netCanvas.width !== Math.round(w * dpr) || netCanvas.height !== Math.round(h * dpr)) {
      netCanvas.width = Math.round(w * dpr);
      netCanvas.height = Math.round(h * dpr);
    }
    const g = netCanvas.getContext('2d');
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, w, h);

    // Subtle grid
    g.strokeStyle = 'rgba(30,48,84,0.35)';
    g.lineWidth = 1;
    for (let x = 24; x < w; x += 36) { g.beginPath(); g.moveTo(x, 0); g.lineTo(x, h); g.stroke(); }
    for (let y = 24; y < h; y += 36) { g.beginPath(); g.moveTo(0, y); g.lineTo(w, y); g.stroke(); }

    const cx = 86, cy = h * 0.62;
    const sx = w - 86, sy = h * 0.62;
    const rx = w * 0.5, ry = h * 0.22;

    // Direct UDP lane
    g.save();
    g.setLineDash(natBlocked ? [6, 6] : []);
    g.strokeStyle = natBlocked ? 'rgba(244,63,94,0.4)' : 'rgba(56,189,248,0.45)';
    g.lineWidth = natBlocked ? 2 : 3;
    g.beginPath(); g.moveTo(cx + 42, cy); g.lineTo(sx - 42, sy); g.stroke();
    g.restore();

    // NAT firewall wall when blocked
    if (natBlocked) {
      g.fillStyle = 'rgba(225,29,72,0.18)';
      g.strokeStyle = '#fb7185';
      g.lineWidth = 2;
      g.fillRect(rx - 28, cy - 28, 56, 56);
      g.strokeRect(rx - 28, cy - 28, 56, 56);
      g.fillStyle = '#fda4af';
      g.font = '700 10px ui-monospace,monospace';
      g.textAlign = 'center';
      g.fillText('NAT', rx, cy - 4);
      g.fillText('BLOCKED', rx, cy + 10);
    }

    // Relay lanes
    g.save();
    g.strokeStyle = natBlocked ? 'rgba(251,191,36,0.75)' : 'rgba(148,163,184,0.22)';
    g.lineWidth = natBlocked ? 2.5 : 1.5;
    g.beginPath();
    g.moveTo(cx + 30, cy - 24); g.quadraticCurveTo(cx + (rx - cx) * 0.45, ry, rx - 46, ry + 6);
    g.moveTo(rx + 46, ry + 6); g.quadraticCurveTo(sx - (sx - rx) * 0.45, ry, sx - 30, sy - 24);
    g.stroke();
    g.restore();

    // Draw nodes
    function drawNode(x, y, title, sub, stroke, fill) {
      g.fillStyle = fill;
      g.strokeStyle = stroke;
      g.lineWidth = 2;
      g.beginPath();
      g.roundRect(x - 56, y - 30, 112, 60, 12);
      g.fill(); g.stroke();
      g.fillStyle = '#f8fafc';
      g.font = '700 12px Inter,sans-serif';
      g.textAlign = 'center';
      g.fillText(title, x, y - 6);
      g.fillStyle = '#94a3b8';
      g.font = '10px ui-monospace,monospace';
      g.fillText(sub, x, y + 12);
    }
    drawNode(cx, cy, 'Iroh Client', `id:${s.cli_nid.slice(0, 8)}`, '#38bdf8', '#0d1b36');
    drawNode(sx, sy, 'Iroh Server', `id:${s.srv_nid.slice(0, 8)}`, s.established ? '#34d399' : '#a78bfa', '#0d1b36');
    drawNode(rx, ry, 'Iroh Relay', `relayed: ${s.relayed}`, natBlocked ? '#fbbf24' : '#475569', natBlocked ? '#2b1e0a' : '#0f172a');

    // Animate packets
    pktScreenPos = [];
    const now = s.now_ms;
    for (const p of (s.packets || [])) {
      const span = Math.max(1, p.arrive - p.depart);
      const rawT = (now - p.depart) / span;
      // Show active in-flight packets + recently rejected/dropped bursts for 450ms!
      const isActive = p.status === 0;
      const burstAge = now - p.arrive;
      const isBurst = (p.status === 2 || p.status === 3) && burstAge >= 0 && burstAge < 650;
      if (!isActive && !isBurst) continue;

      const u = Math.max(0, Math.min(1, isActive ? rawT : (p.status === 2 ? 0.55 : 0.96)));
      const dirT = p.from === 'cli' ? u : 1 - u;
      let px, py;
      if (p.relay) {
        if (dirT < 0.5) {
          const k = dirT * 2;
          px = cx + (rx - cx) * k;
          py = cy - 18 + (ry + 8 - (cy - 18)) * k - Math.sin(k * Math.PI) * 18;
        } else {
          const k = (dirT - 0.5) * 2;
          px = rx + (sx - rx) * k;
          py = ry + 8 + (sy - 18 - (ry + 8)) * k - Math.sin(k * Math.PI) * 18;
        }
      } else {
        px = (cx + 42) + ((sx - 42) - (cx + 42)) * dirT;
        py = cy + (p.from === 'cli' ? -12 : 12);
      }

      pktScreenPos.push({ id: p.id, x: px, y: py });
      const alpha = isBurst ? Math.max(0, 1 - burstAge / 650) : 1;
      g.save();
      g.globalAlpha = alpha;
      const col = (p.tampered || p.status === 3) ? '#fb7185'
        : p.status === 2 ? '#fb923c'
        : (KIND_COLOR[p.kind] || '#38bdf8');

      // Glow ring on tamper/reject or selection
      if (p.tampered || p.status === 3 || selectedPktId === p.id) {
        g.strokeStyle = col;
        g.lineWidth = 2;
        g.beginPath();
        g.arc(px, py, isBurst ? 16 + (burstAge / 40) : 14, 0, Math.PI * 2);
        g.stroke();
      }
      g.fillStyle = col;
      g.beginPath();
      g.roundRect(px - 18, py - 9, 36, 18, 6);
      g.fill();
      g.fillStyle = '#060a14';
      g.font = '700 9px ui-monospace,monospace';
      g.textAlign = 'center';
      g.fillText(p.status === 3 ? 'BAD' : p.status === 2 ? 'DROP' : `#${p.id}`, px, py + 3);

      if (p.status === 3) {
        g.fillStyle = '#fda4af';
        g.font = '700 11px Inter,sans-serif';
        g.fillText('✗ AEAD TAG REJECTED', px, py - 18);
      } else if (p.status === 2) {
        g.fillStyle = '#fdba74';
        g.font = '700 10px Inter,sans-serif';
        g.fillText('✕ LOST', px, py - 16);
      } else if (p.tampered) {
        g.fillStyle = '#fda4af';
        g.font = '700 9px ui-monospace,monospace';
        g.fillText('TAMPERED!', px, py - 14);
      }
      g.restore();
    }
  }

  function drawCwndGraph() {
    const s = lastSnap;
    if (!s) return;
    const hist = s.history || [];
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = cwndCanvas.clientWidth || 320;
    const h = cwndCanvas.clientHeight || 145;
    if (cwndCanvas.width !== Math.round(w * dpr) || cwndCanvas.height !== Math.round(h * dpr)) {
      cwndCanvas.width = Math.round(w * dpr);
      cwndCanvas.height = Math.round(h * dpr);
    }
    const g = cwndCanvas.getContext('2d');
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, w, h);
    if (hist.length < 2) return;

    const padL = 44, padR = 12, padT = 14, padB = 22;
    const gw = w - padL - padR;
    const gh = h - padT - padB;
    let maxCwnd = 18000;
    let maxRtt = 150;
    for (const pt of hist) {
      if (pt[1] > maxCwnd) maxCwnd = pt[1] * 1.15;
      if (pt[2] > maxRtt) maxRtt = pt[2] * 1.2;
    }

    // Gridlines
    g.strokeStyle = '#18243f';
    g.lineWidth = 1;
    for (let i = 0; i <= 3; i++) {
      const y = padT + (gh * i) / 3;
      g.beginPath(); g.moveTo(padL, y); g.lineTo(w - padR, y); g.stroke();
      g.fillStyle = '#64748b';
      g.font = '9px ui-monospace,monospace';
      g.textAlign = 'right';
      g.fillText(`${Math.round((maxCwnd * (3 - i)) / 3000)}KB`, padL - 5, y + 3);
    }

    // In-flight area
    g.fillStyle = 'rgba(56,189,248,0.18)';
    g.beginPath();
    hist.forEach((pt, idx) => {
      const x = padL + (gw * idx) / (hist.length - 1);
      const y = padT + gh - (Math.min(pt[3], maxCwnd) / maxCwnd) * gh;
      if (idx === 0) g.moveTo(x, padT + gh);
      g.lineTo(x, y);
    });
    g.lineTo(padL + gw, padT + gh);
    g.closePath();
    g.fill();

    // cwnd line
    g.strokeStyle = '#34d399';
    g.lineWidth = 2;
    g.beginPath();
    hist.forEach((pt, idx) => {
      const x = padL + (gw * idx) / (hist.length - 1);
      const y = padT + gh - (pt[1] / maxCwnd) * gh;
      if (idx === 0) g.moveTo(x, y); else g.lineTo(x, y);
    });
    g.stroke();

    // sRTT dashed line
    g.save();
    g.setLineDash([4, 3]);
    g.strokeStyle = '#fbbf24';
    g.lineWidth = 1.6;
    g.beginPath();
    hist.forEach((pt, idx) => {
      const x = padL + (gw * idx) / (hist.length - 1);
      const y = padT + gh - (pt[2] / maxRtt) * gh;
      if (idx === 0) g.moveTo(x, y); else g.lineTo(x, y);
    });
    g.stroke();
    g.restore();

    // Legend
    g.font = '10px ui-monospace,monospace';
    g.textAlign = 'left';
    g.fillStyle = '#34d399'; g.fillText('— cwnd', padL, h - 6);
    g.fillStyle = '#38bdf8'; g.fillText('■ in-flight', padL + 58, h - 6);
    g.fillStyle = '#fbbf24'; g.fillText('-- sRTT', padL + 136, h - 6);
  }

  let domTick = 0;
  function frame(ts) {
    if (destroyed) return;
    const dt = Math.min(40, Math.max(8, ts - lastFrameTs));
    lastFrameTs = ts;
    if (!paused) {
      // Run simulation at ~0.35x wall time so individual packets are readable & clickable in flight!
      api.step(simHandle, Math.max(4, Math.round(dt * 0.35)));
      lastSnap = api.snapshot(simHandle);
      domTick++;
      if (domTick % 6 === 0) renderDom();
    }
    drawNetworkCanvas();
    drawCwndGraph();
    rafId = requestAnimationFrame(frame);
  }

  renderDom();
  rafId = requestAnimationFrame(frame);

  return {
    destroy() {
      destroyed = true;
      cancelAnimationFrame(rafId);
      api.destroy(simHandle);
      api.dispose();
      container.innerHTML = '';
    },
    async onRecompile(wasmBytes) {
      if (!wasmBytes) return;
      api.destroy(simHandle);
      api.dispose();
      api = await loadQuicWasm(wasmBytes);
      simHandle = api.create(seedCounter);
      syncConfig();
      lastSnap = api.snapshot(simHandle);
      renderDom();
    }
  };
}
