// In-Browser `glorious-gpu-inspect` Occupancy & SMEM Profiler (`gpu_profiler_lab`)
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const DEC = new TextDecoder("utf-8");
const ENC = new TextEncoder();

const ARCH_COLORS = [
  { id: "sm_86", name: "RTX 3080 (sm_86)", stroke: "#38bdf8", glow: "rgba(56,189,248,0.28)" },
  { id: "sm_90", name: "H100 (sm_90)", stroke: "#34d399", glow: "rgba(52,211,153,0.28)" },
  { id: "sm_120a", name: "RTX 5090 (sm_120a)", stroke: "#fbbf24", glow: "rgba(251,191,36,0.28)" },
];

async function instantiateWasm(bytesOrUrl) {
  let bytes;
  if (bytesOrUrl instanceof Uint8Array) {
    bytes = bytesOrUrl;
  } else if (bytesOrUrl instanceof ArrayBuffer) {
    bytes = new Uint8Array(bytesOrUrl);
  } else {
    const url = typeof bytesOrUrl === "string" ? bytesOrUrl : new URL("./app.wasm", import.meta.url);
    const resp = await fetch(url);
    if (!resp.ok) throw new Error(`Failed to fetch ${url}: ${resp.status}`);
    bytes = new Uint8Array(await resp.arrayBuffer());
  }
  let mem = null;
  const imports = {
    wasi_snapshot_preview1: {
      fd_write(_fd, iovs, n, nwr) {
        if (!mem) return 0;
        const dv = new DataView(mem.buffer);
        let tot = 0;
        for (let i = 0; i < n; i++) tot += dv.getUint32(iovs + i * 8 + 4, true);
        dv.setUint32(nwr, tot, true);
        return 0;
      },
      proc_exit() {},
      clock_time_get(_c, _p, out) {
        if (mem) new DataView(mem.buffer).setBigUint64(out, BigInt(Date.now()) * 1000000n, true);
        return 0;
      },
      random_get(buf, len) {
        if (mem) new Uint8Array(mem.buffer, buf, len).fill(42);
        return 0;
      },
      args_sizes_get(a, b) {
        if (mem) {
          const dv = new DataView(mem.buffer);
          dv.setUint32(a, 0, true);
          dv.setUint32(b, 0, true);
        }
        return 0;
      },
      args_get() { return 0; },
    },
  };
  const mod = await WebAssembly.compile(bytes);
  const needsImports = WebAssembly.Module.imports(mod).length > 0;
  const inst = await WebAssembly.instantiate(mod, needsImports ? imports : {});
  mem = inst.exports.memory;
  return { raw: inst.exports, memory: mem };
}

function makeApi(wasm) {
  const { raw } = wasm;
  const unpackJson = (packed) => {
    const u = BigInt.asUintN(64, packed);
    const ptr = Number(u >> 32n);
    const len = Number(u & 0xffffffffn);
    const str = DEC.decode(new Uint8Array(raw.memory.buffer, ptr, len));
    if (raw.__wasm_free) raw.__wasm_free(ptr);
    return JSON.parse(str);
  };
  const writeStr = (s) => {
    const b = ENC.encode(s);
    const ptr = raw.__wasm_alloc(Math.max(1, b.length), 16) >>> 0;
    new Uint8Array(raw.memory.buffer, ptr, b.length).set(b);
    return { ptr, len: b.length };
  };
  return {
    occupancyPctX10: (archId, bs, regs, smem) => raw.occupancy_pct_x10(archId, bs, regs, smem),
    occupancyCurve: (regs, smem, selBs) => unpackJson(raw.occupancy_curve_json(regs, smem, selBs)),
    smemHeatmap: (stride, elemBytes = 4) => unpackJson(raw.smem_bank_heatmap_json(stride, elemBytes)),
    presetKernel: (presetId) => unpackJson(raw.preset_kernel_json(presetId)),
    analyzePtx: (src, archId, bs, stride) => {
      const inp = writeStr(src);
      try {
        return unpackJson(raw.analyze_ptx_json(inp.ptr, inp.len, archId, bs, stride));
      } finally {
        if (raw.__wasm_free) raw.__wasm_free(inp.ptr);
      }
    },
  };
}

const STYLE = `
.gpl-root {
  --bg: #0b1020; --panel: #11182c; --panel2: #161f38; --border: #24304f;
  --text: #e2e8f0; --muted: #94a3b8; --accent: #38bdf8; --good: #34d399;
  --warn: #fbbf24; --bad: #f87171;
  font-family: ui-sans-serif, system-ui, -apple-system, sans-serif;
  color: var(--text); background: var(--bg); border: 1px solid var(--border);
  border-radius: 14px; padding: 16px; box-sizing: border-box;
}
.gpl-root * { box-sizing: border-box; }
.gpl-header { display: flex; flex-wrap: wrap; gap: 10px; align-items: center; justify-content: space-between; margin-bottom: 14px; }
.gpl-title { font-size: 16px; font-weight: 700; display: flex; align-items: center; gap: 8px; }
.gpl-badge { font-size: 11px; font-weight: 600; padding: 2px 8px; border-radius: 999px; background: rgba(56,189,248,0.15); color: #7dd3fc; border: 1px solid rgba(56,189,248,0.35); }
.gpl-presets { display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 12px; }
.gpl-btn {
  background: var(--panel2); color: var(--text); border: 1px solid var(--border);
  border-radius: 8px; padding: 6px 11px; font-size: 12px; font-weight: 600; cursor: pointer;
  transition: all 0.15s ease;
}
.gpl-btn:hover { border-color: var(--accent); color: #fff; }
.gpl-btn.active { background: rgba(56,189,248,0.2); border-color: var(--accent); color: #e0f2fe; }
.gpl-btn.tiny { padding: 3px 8px; font-size: 11px; }
.gpl-controls {
  display: grid; grid-template-columns: repeat(auto-fit, minmax(185px, 1fr));
  gap: 10px; background: var(--panel); border: 1px solid var(--border);
  border-radius: 10px; padding: 12px; margin-bottom: 14px;
}
.gpl-ctrl label { display: flex; justify-content: space-between; font-size: 12px; color: var(--muted); margin-bottom: 5px; }
.gpl-ctrl label strong { color: var(--text); font-family: ui-monospace, SFMono-Regular, monospace; }
.gpl-ctrl input[type="range"] { width: 100%; accent-color: var(--accent); cursor: pointer; }
.gpl-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(320px, 1fr)); gap: 14px; margin-bottom: 14px; }
.gpl-card { background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 12px; display: flex; flex-direction: column; gap: 10px; }
.gpl-card-head { display: flex; align-items: center; justify-content: space-between; gap: 8px; font-size: 13px; font-weight: 700; }
.gpl-canvas { width: 100%; height: 230px; display: block; border-radius: 8px; background: #080d1a; border: 1px solid #1d2944; }
.gpl-metrics { display: grid; grid-template-columns: repeat(3, 1fr); gap: 8px; }
.gpl-metric { background: #0d1426; border: 1px solid #1e2a45; border-radius: 8px; padding: 8px; }
.gpl-metric .k { font-size: 11px; color: var(--muted); }
.gpl-metric .v { font-size: 15px; font-weight: 700; font-family: ui-monospace, monospace; margin-top: 2px; }
.gpl-ptx {
  width: 100%; min-height: 185px; background: #070b16; color: #cbd5e1;
  border: 1px solid #1f2b47; border-radius: 8px; padding: 10px;
  font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 12px; line-height: 1.48;
  resize: vertical;
}
.gpl-diags { display: flex; flex-direction: column; gap: 8px; max-height: 220px; overflow-y: auto; }
.gpl-diag { border-radius: 8px; padding: 9px 11px; border: 1px solid; font-size: 12px; line-height: 1.4; }
.gpl-diag.error { background: rgba(248,113,113,0.1); border-color: rgba(248,113,113,0.45); }
.gpl-diag.warning { background: rgba(251,191,36,0.1); border-color: rgba(251,191,36,0.45); }
.gpl-diag.ok { background: rgba(52,211,153,0.1); border-color: rgba(52,211,153,0.4); }
.gpl-diag-code { font-family: ui-monospace, monospace; font-weight: 700; margin-right: 6px; }
.gpl-fix { color: var(--muted); margin-top: 4px; font-size: 11px; }
.gpl-hints { display: flex; flex-direction: column; gap: 5px; font-size: 12px; color: #cbd5e1; }
.gpl-hint { background: rgba(56,189,248,0.08); border-left: 3px solid var(--accent); padding: 6px 9px; border-radius: 4px; }
.gpl-stride-pills { display: flex; flex-wrap: wrap; gap: 4px; margin-top: 4px; }
`;

export async function mount(container, ctx = {}) {
  let wasm = await instantiateWasm(ctx.wasmBytes || ctx.wasmUrl || new URL("./app.wasm", import.meta.url));
  let api = makeApi(wasm);

  const state = {
    presetId: 0,
    archId: 0,
    blockSize: 256,
    regs: 24,
    smem: 0,
    stride: 1,
    ptx: "",
    pulse: 0,
  };

  const preset0 = api.presetKernel(0);
  state.ptx = preset0.ptx;
  state.regs = preset0.regs;
  state.smem = preset0.smem;
  state.blockSize = preset0.blockSize;
  state.stride = preset0.stride;

  container.innerHTML = "";
  const styleEl = document.createElement("style");
  styleEl.textContent = STYLE;
  container.appendChild(styleEl);

  const root = document.createElement("div");
  root.className = "gpl-root";
  root.innerHTML = `
    <div class="gpl-header">
      <div class="gpl-title">
        <span>glorious-gpu-inspect</span>
        <span class="gpl-badge">WASM Static PTX + Occupancy Engine</span>
      </div>
      <div class="gpl-presets" data-role="archs"></div>
    </div>
    <div class="gpl-presets" data-role="presets"></div>
    <div class="gpl-controls">
      <div class="gpl-ctrl">
        <label><span>Block Size</span><strong data-val="bs">256</strong></label>
        <input type="range" min="32" max="1024" step="32" value="256" data-in="bs" />
      </div>
      <div class="gpl-ctrl">
        <label><span>Regs / Thread</span><strong data-val="regs">24</strong></label>
        <input type="range" min="8" max="255" step="1" value="24" data-in="regs" />
      </div>
      <div class="gpl-ctrl">
        <label><span>Shared Mem / Block</span><strong data-val="smem">0 B</strong></label>
        <input type="range" min="0" max="131072" step="1024" value="0" data-in="smem" />
      </div>
      <div class="gpl-ctrl">
        <label><span>SMEM Warp Stride</span><strong data-val="stride">1</strong></label>
        <input type="range" min="1" max="36" step="1" value="1" data-in="stride" />
        <div class="gpl-stride-pills" data-role="stride-pills"></div>
      </div>
    </div>
    <div class="gpl-grid">
      <div class="gpl-card">
        <div class="gpl-card-head">
          <span>Multi-Arch Occupancy vs Block Size</span>
          <span style="font-size:11px;color:#94a3b8">Click curve to select block size</span>
        </div>
        <canvas class="gpl-canvas" data-canvas="occ"></canvas>
        <div class="gpl-metrics" data-role="occ-metrics"></div>
        <div class="gpl-hints" data-role="hints"></div>
      </div>
      <div class="gpl-card">
        <div class="gpl-card-head">
          <span>32-Bank Shared Memory Conflict Heatmap</span>
          <span data-role="bank-badge" class="gpl-badge">1-way Conflict-Free</span>
        </div>
        <canvas class="gpl-canvas" data-canvas="smem"></canvas>
        <div class="gpl-metrics" data-role="smem-metrics"></div>
      </div>
    </div>
    <div class="gpl-grid">
      <div class="gpl-card">
        <div class="gpl-card-head">
          <span>Kernel PTX Source (Live Analyzed by Glorious WASM)</span>
          <span style="font-size:11px;color:#94a3b8" data-role="ptx-meta"></span>
        </div>
        <textarea class="gpl-ptx" spellcheck="false" data-in="ptx"></textarea>
      </div>
      <div class="gpl-card">
        <div class="gpl-card-head">
          <span>Static GPU Diagnostics (GPU001..GPU007)</span>
          <span data-role="diag-count" class="gpl-badge">0 issues</span>
        </div>
        <div class="gpl-diags" data-role="diags"></div>
      </div>
    </div>
  `;
  container.appendChild(root);

  const q = (sel) => root.querySelector(sel);
  const occCanvas = q('[data-canvas="occ"]');
  const smemCanvas = q('[data-canvas="smem"]');
  const ptxArea = q('[data-in="ptx"]');
  const bsIn = q('[data-in="bs"]');
  const regsIn = q('[data-in="regs"]');
  const smemIn = q('[data-in="smem"]');
  const strideIn = q('[data-in="stride"]');

  const presetNames = ["Coalesced SAXPY", "Spilling Heavy Kernel", "32-Bank Stride Conflict", "Divergent Barrier"];
  const presetsEl = q('[data-role="presets"]');
  presetNames.forEach((name, id) => {
    const b = document.createElement("button");
    b.className = "gpl-btn" + (id === 0 ? " active" : "");
    b.textContent = name;
    b.dataset.preset = String(id);
    b.addEventListener("click", () => loadPreset(id));
    presetsEl.appendChild(b);
  });

  const archsEl = q('[data-role="archs"]');
  ARCH_COLORS.forEach((a, id) => {
    const b = document.createElement("button");
    b.className = "gpl-btn tiny" + (id === 0 ? " active" : "");
    b.textContent = a.name;
    b.style.borderLeft = `3px solid ${a.stroke}`;
    b.dataset.arch = String(id);
    b.addEventListener("click", () => {
      state.archId = id;
      archsEl.querySelectorAll("button").forEach((el) => el.classList.toggle("active", Number(el.dataset.arch) === id));
      renderAll();
    });
    archsEl.appendChild(b);
  });

  const stridePills = q('[data-role="stride-pills"]');
  [1, 2, 4, 8, 16, 32, 33].forEach((s) => {
    const b = document.createElement("button");
    b.className = "gpl-btn tiny";
    b.textContent = String(s);
    b.addEventListener("click", () => {
      state.stride = s;
      strideIn.value = String(s);
      renderAll();
    });
    stridePills.appendChild(b);
  });

  function loadPreset(id) {
    const p = api.presetKernel(id);
    state.presetId = id;
    state.regs = p.regs;
    state.smem = p.smem;
    state.blockSize = p.blockSize;
    state.stride = p.stride;
    state.ptx = p.ptx;
    bsIn.value = String(state.blockSize);
    regsIn.value = String(state.regs);
    smemIn.value = String(state.smem);
    strideIn.value = String(state.stride);
    ptxArea.value = state.ptx;
    presetsEl.querySelectorAll("button").forEach((el) => el.classList.toggle("active", Number(el.dataset.preset) === id));
    renderAll();
  }

  let latestCurve = null;
  let latestHeat = null;
  let rafId = 0;
  let destroyed = false;

  function sizeCanvas(canvas) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const rect = canvas.getBoundingClientRect();
    const w = Math.max(280, Math.floor(rect.width || 460));
    const h = Math.max(200, Math.floor(rect.height || 230));
    if (canvas.width !== w * dpr || canvas.height !== h * dpr) {
      canvas.width = w * dpr;
      canvas.height = h * dpr;
    }
    const c = canvas.getContext("2d");
    c.setTransform(dpr, 0, 0, dpr, 0, 0);
    return { c, w, h };
  }

  function drawOccupancyCanvas() {
    if (!latestCurve) return;
    const { c, w, h } = sizeCanvas(occCanvas);
    const pad = { l: 44, r: 16, t: 22, b: 30 };
    const pw = w - pad.l - pad.r;
    const ph = h - pad.t - pad.b;

    c.clearRect(0, 0, w, h);
    c.fillStyle = "#080d1a";
    c.fillRect(0, 0, w, h);

    // Grid
    c.strokeStyle = "#19243d";
    c.lineWidth = 1;
    c.font = "11px ui-monospace, monospace";
    c.fillStyle = "#64748b";
    for (let pct = 0; pct <= 100; pct += 25) {
      const y = pad.t + ph * (1 - pct / 100);
      c.beginPath();
      c.moveTo(pad.l, y);
      c.lineTo(pad.l + pw, y);
      c.stroke();
      c.fillText(`${pct}%`, 6, y + 4);
    }

    const bss = latestCurve.blockSizes;
    const xOf = (bs) => pad.l + ((bs - 32) / (1024 - 32)) * pw;
    const yOf = (occX10) => pad.t + ph * (1 - Math.min(1000, occX10) / 1000);

    [32, 128, 256, 512, 768, 1024].forEach((bs) => {
      const x = xOf(bs);
      c.strokeStyle = "#131c31";
      c.beginPath();
      c.moveTo(x, pad.t);
      c.lineTo(x, pad.t + ph);
      c.stroke();
      c.fillStyle = "#64748b";
      c.fillText(String(bs), x - 11, h - 10);
    });

    // Selected vertical cursor
    const cx = xOf(state.blockSize);
    c.strokeStyle = "rgba(148,163,184,0.45)";
    c.setLineDash([4, 4]);
    c.beginPath();
    c.moveTo(cx, pad.t);
    c.lineTo(cx, pad.t + ph);
    c.stroke();
    c.setLineDash([]);

    // Draw all 3 curves
    latestCurve.archs.forEach((arch, idx) => {
      const col = ARCH_COLORS[idx];
      const active = idx === state.archId;
      c.save();
      c.strokeStyle = col.stroke;
      c.lineWidth = active ? 3 : 1.7;
      c.globalAlpha = active ? 1 : 0.65;
      c.beginPath();
      arch.curve.forEach((occX10, i) => {
        const x = xOf(bss[i]);
        const y = yOf(occX10);
        if (i === 0) c.moveTo(x, y);
        else c.lineTo(x, y);
      });
      c.stroke();

      // Highlight selected point
      const sy = yOf(arch.selected.occX10);
      c.fillStyle = col.glow;
      c.beginPath();
      c.arc(cx, sy, active ? 8 : 5, 0, Math.PI * 2);
      c.fill();
      c.fillStyle = col.stroke;
      c.beginPath();
      c.arc(cx, sy, active ? 4 : 2.8, 0, Math.PI * 2);
      c.fill();
      c.restore();
    });

    // Legend (compact spacing so all 3 archs fit cleanly without right-edge clipping)
    c.save();
    c.font = "10px ui-monospace, monospace";
    let lx = pad.l;
    ARCH_COLORS.forEach((col, idx) => {
      const a = latestCurve.archs[idx];
      const pct = Math.round(a.selected.occX10 / 10);
      const label = `${col.id} ${pct}%`;
      const itemW = Math.ceil(c.measureText(label).width) + 18;
      c.fillStyle = col.stroke;
      c.fillRect(lx, 7, 7, 7);
      c.fillStyle = idx === state.archId ? "#f8fafc" : "#94a3b8";
      c.fillText(label, lx + 10, 14);
      lx += itemW;
    });
    c.restore();
  }

  function drawSmemCanvas() {
    if (!latestHeat) return;
    const { c, w, h } = sizeCanvas(smemCanvas);
    c.clearRect(0, 0, w, h);
    c.fillStyle = "#080d1a";
    c.fillRect(0, 0, w, h);

    const padX = 16;
    const usableW = w - padX * 2;
    const colW = usableW / 32;
    const laneY = 26;
    const bankY = h - 76;
    const maxHits = Math.max(1, latestHeat.maxWayConflict);
    const pulse = 0.72 + 0.28 * Math.sin(state.pulse * 4.0);

    c.font = "10px ui-monospace, monospace";
    c.fillStyle = "#94a3b8";
    c.fillText("Warp Lanes 0..31", padX, 14);
    c.fillText("32 Shared Memory Banks (4-byte wide)", padX, h - 8);

    // Draw lane -> bank routing lines
    for (let lane = 0; lane < 32; lane++) {
      const bank = latestHeat.laneBanks[lane];
      const hits = latestHeat.bankHits[bank];
      const x1 = padX + (lane + 0.5) * colW;
      const x2 = padX + (bank + 0.5) * colW;
      let stroke = "rgba(52,211,153,0.45)";
      if (hits >= 8) stroke = `rgba(248,113,113,${0.4 + 0.35 * pulse})`;
      else if (hits >= 2) stroke = "rgba(251,191,36,0.55)";
      c.strokeStyle = stroke;
      c.lineWidth = hits >= 8 ? 1.5 : 1.0;
      c.beginPath();
      c.moveTo(x1, laneY + 14);
      c.bezierCurveTo(x1, (laneY + bankY) * 0.52, x2, (laneY + bankY) * 0.48, x2, bankY);
      c.stroke();

      // Lane pill
      c.fillStyle = hits >= 8 ? "#ef4444" : hits >= 2 ? "#f59e0b" : "#10b981";
      c.fillRect(padX + lane * colW + 1, laneY, Math.max(3, colW - 2), 12);
    }

    // Draw 32 bank heat bars
    const barMaxH = 44;
    for (let b = 0; b < 32; b++) {
      const hits = latestHeat.bankHits[b];
      const bx = padX + b * colW + 1;
      const bw = Math.max(3, colW - 2);
      const bh = hits === 0 ? 4 : Math.max(10, (hits / maxHits) * barMaxH);
      let fill = "#1e293b";
      if (hits === 1) fill = "#10b981";
      else if (hits >= 2 && hits < 8) fill = "#f59e0b";
      else if (hits >= 8) fill = `rgba(239,68,68,${0.75 + 0.25 * pulse})`;
      c.fillStyle = fill;
      c.fillRect(bx, bankY + (barMaxH - bh), bw, bh);
      if (b % 4 === 0) {
        c.fillStyle = "#64748b";
        c.fillText(String(b), bx, bankY + barMaxH + 14);
      }
    }
  }

  function renderAll() {
    q('[data-val="bs"]').textContent = String(state.blockSize);
    q('[data-val="regs"]').textContent = String(state.regs);
    q('[data-val="smem"]').textContent = state.smem >= 1024 ? `${(state.smem / 1024).toFixed(0)} KiB` : `${state.smem} B`;
    q('[data-val="stride"]').textContent = String(state.stride);

    latestCurve = api.occupancyCurve(state.regs, state.smem, state.blockSize);
    latestHeat = api.smemHeatmap(state.stride, 4);
    const analysis = api.analyzePtx(state.ptx, state.archId, state.blockSize, state.stride);

    // Occupancy metrics for selected arch
    const selArch = latestCurve.archs[state.archId];
    const s = selArch.selected;
    const occPct = (s.occX10 / 10).toFixed(1);
    const occColor = s.occX10 >= 750 ? "#34d399" : s.occX10 >= 500 ? "#fbbf24" : "#f87171";
    q('[data-role="occ-metrics"]').innerHTML = `
      <div class="gpl-metric"><div class="k">${selArch.id} Occupancy</div><div class="v" style="color:${occColor}">${occPct}%</div></div>
      <div class="gpl-metric"><div class="k">Active Warps / SM</div><div class="v">${s.activeWarps} / ${selArch.maxWarps}</div></div>
      <div class="gpl-metric"><div class="k">Primary Limiter</div><div class="v" style="font-size:13px">${s.limiter}</div></div>
    `;
    q('[data-role="hints"]').innerHTML = selArch.hints.map((h) => `<div class="gpl-hint">${h}</div>`).join("");

    // SMEM metrics
    const way = latestHeat.maxWayConflict;
    const bankBadge = q('[data-role="bank-badge"]');
    bankBadge.textContent = way === 1 ? "1-way Conflict-Free" : `${way}-way Bank Conflict!`;
    bankBadge.style.color = way === 1 ? "#34d399" : way < 8 ? "#fbbf24" : "#f87171";
    bankBadge.style.borderColor = way === 1 ? "rgba(52,211,153,0.45)" : way < 8 ? "rgba(251,191,36,0.45)" : "rgba(248,113,113,0.55)";
    bankBadge.style.background = way === 1 ? "rgba(52,211,153,0.12)" : way < 8 ? "rgba(251,191,36,0.12)" : "rgba(248,113,113,0.14)";

    q('[data-role="smem-metrics"]').innerHTML = `
      <div class="gpl-metric"><div class="k">Max Way Conflict</div><div class="v" style="color:${way === 1 ? "#34d399" : way < 8 ? "#fbbf24" : "#f87171"}">${way}x</div></div>
      <div class="gpl-metric"><div class="k">Active Banks</div><div class="v">${latestHeat.activeBanks} / 32</div></div>
      <div class="gpl-metric"><div class="k">Pad Fix Stride</div><div class="v" style="color:#38bdf8">${latestHeat.recommendedStride}</div></div>
    `;

    // PTX static metrics & diagnostics
    const m = analysis.metrics;
    q('[data-role="ptx-meta"]').textContent = `est ${m.estRegsPerThread} regs · ${m.smemBytes}B smem · ${m.localSpillBytes}B spill`;
    const diags = analysis.diagnostics;
    const diagBadge = q('[data-role="diag-count"]');
    diagBadge.textContent = diags.length === 0 ? "0 issues (Clean)" : `${diags.length} diagnostic${diags.length > 1 ? "s" : ""}`;
    diagBadge.style.color = diags.length === 0 ? "#34d399" : "#f87171";

    const diagsEl = q('[data-role="diags"]');
    if (diags.length === 0) {
      diagsEl.innerHTML = `<div class="gpl-diag ok"><span class="gpl-diag-code">PASS</span>No spills, bank conflicts, uncoalesced AoS loads, or divergent barriers detected.</div>`;
    } else {
      diagsEl.innerHTML = diags.map((d) => `
        <div class="gpl-diag ${d.severity}">
          <div><span class="gpl-diag-code">${d.code}</span><strong>${d.category}</strong> (line ${d.line})</div>
          <div style="margin-top:3px">${d.message}</div>
          <div class="gpl-fix">Fix: ${d.fix}</div>
        </div>
      `).join("");
    }

    drawOccupancyCanvas();
    drawSmemCanvas();
  }

  bsIn.addEventListener("input", () => { state.blockSize = Number(bsIn.value); renderAll(); });
  regsIn.addEventListener("input", () => { state.regs = Number(regsIn.value); renderAll(); });
  smemIn.addEventListener("input", () => { state.smem = Number(smemIn.value); renderAll(); });
  strideIn.addEventListener("input", () => { state.stride = Number(strideIn.value); renderAll(); });
  ptxArea.addEventListener("input", () => { state.ptx = ptxArea.value; renderAll(); });

  occCanvas.addEventListener("click", (ev) => {
    const rect = occCanvas.getBoundingClientRect();
    const x = ev.clientX - rect.left;
    const t = Math.max(0, Math.min(1, (x - 44) / Math.max(1, rect.width - 60)));
    const bs = Math.max(32, Math.min(1024, Math.round((32 + t * 992) / 32) * 32));
    state.blockSize = bs;
    bsIn.value = String(bs);
    renderAll();
  });

  const ro = typeof ResizeObserver !== "undefined" ? new ResizeObserver(() => { drawOccupancyCanvas(); drawSmemCanvas(); }) : null;
  if (ro) { ro.observe(occCanvas); ro.observe(smemCanvas); }

  ptxArea.value = state.ptx;
  renderAll();

  const tick = () => {
    if (destroyed) return;
    state.pulse += 0.03;
    if (latestHeat && latestHeat.maxWayConflict >= 8) drawSmemCanvas();
    rafId = requestAnimationFrame(tick);
  };
  rafId = requestAnimationFrame(tick);

  return {
    destroy() {
      destroyed = true;
      if (rafId) cancelAnimationFrame(rafId);
      if (ro) ro.disconnect();
      container.innerHTML = "";
    },
    async onRecompile(wasmBytes, _wgslText) {
      if (!wasmBytes) return;
      wasm = await instantiateWasm(wasmBytes);
      api = makeApi(wasm);
      renderAll();
    },
  };
}
