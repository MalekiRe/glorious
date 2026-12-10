// AoS vs SoaVec vs GpuSoa Memory Layout & Warp-Alloc Animator (`soa_warp_lab`)
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const DEC = new TextDecoder("utf-8");
const ENC = new TextEncoder();

const FIELD_COLORS = ["#38bdf8", "#34d399", "#fbbf24", "#c084fc", "#f472b6", "#fb7185", "#2dd4bf", "#a3e635"];
const TYPES = ["f32", "f64", "i32", "u8"];

const STAGE_TITLES = [
  "Stage 0: Per-Lane Allocation Requests (32 parallel threads)",
  "Round 1: shfl.up(delta = 1) — pair neighbors",
  "Round 2: shfl.up(delta = 2) — stride-2 prefix scan",
  "Round 3: shfl.up(delta = 4) — stride-4 prefix scan",
  "Round 4: shfl.up(delta = 8) — stride-8 prefix scan",
  "Round 5: shfl.up(delta = 16) — warp-wide inclusive sum complete",
  "Commit: Lane 0 fires 1 single L2 atomicAdd + shfl.idx(0) broadcast!",
];

async function instantiateWasm(bytesOrUrl) {
  let bytes;
  if (bytesOrUrl instanceof Uint8Array) bytes = bytesOrUrl;
  else if (bytesOrUrl instanceof ArrayBuffer) bytes = new Uint8Array(bytesOrUrl);
  else {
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
    analyzeSchema: (schema, cap, focusCol) => {
      const inp = writeStr(schema);
      try {
        return unpackJson(raw.analyze_schema_json(inp.ptr, inp.len, cap, focusCol));
      } finally {
        if (raw.__wasm_free) raw.__wasm_free(inp.ptr);
      }
    },
    warpAllocSim: (seed, mode, align, head) => unpackJson(raw.warp_alloc_sim_json(seed, mode, align, head)),
    hostcallRing: (tick, numSlots = 8) => unpackJson(raw.hostcall_ring_json(tick, numSlots)),
  };
}

const STYLE = `
.swl-root {
  --bg: #0b1020; --panel: #11182c; --panel2: #16203a; --border: #24304f;
  --text: #e2e8f0; --muted: #94a3b8; --accent: #38bdf8; --good: #34d399;
  --warn: #fbbf24; --bad: #f87171;
  font-family: ui-sans-serif, system-ui, -apple-system, sans-serif;
  color: var(--text); background: var(--bg); border: 1px solid var(--border);
  border-radius: 14px; padding: 16px; box-sizing: border-box;
}
.swl-root * { box-sizing: border-box; }
.swl-top { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; margin-bottom: 14px; }
.swl-title { font-size: 16px; font-weight: 700; display: flex; align-items: center; gap: 8px; }
.swl-badge { font-size: 11px; font-weight: 600; padding: 2px 8px; border-radius: 999px; background: rgba(52,211,153,0.14); color: #6ee7b7; border: 1px solid rgba(52,211,153,0.35); }
.swl-tabs { display: flex; gap: 6px; }
.swl-btn {
  background: var(--panel2); color: var(--text); border: 1px solid var(--border);
  border-radius: 8px; padding: 6px 12px; font-size: 12px; font-weight: 600; cursor: pointer;
}
.swl-btn:hover { border-color: var(--accent); color: #fff; }
.swl-btn.active { background: rgba(56,189,248,0.2); border-color: var(--accent); color: #e0f2fe; }
.swl-btn.tiny { padding: 4px 8px; font-size: 11px; }
.swl-card { background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 12px; margin-bottom: 12px; }
.swl-fields { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; margin-bottom: 10px; }
.swl-field-chip {
  display: flex; align-items: center; gap: 6px; background: #0c1326;
  border: 1px solid var(--border); border-radius: 8px; padding: 5px 8px; font-size: 12px;
}
.swl-field-chip.off { opacity: 0.45; }
.swl-field-chip.focus { border-color: var(--accent); box-shadow: 0 0 0 1px rgba(56,189,248,0.35); }
.swl-dot { width: 10px; height: 10px; border-radius: 3px; flex-shrink: 0; }
.swl-select {
  background: #16203a; color: #e2e8f0; border: 1px solid #2c3a5e; border-radius: 5px;
  font-size: 11px; font-family: ui-monospace, monospace; padding: 2px 4px;
}
.swl-canvas { width: 100%; height: 280px; display: block; border-radius: 8px; background: #070b16; border: 1px solid #1d2944; }
.swl-meters { display: grid; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr)); gap: 10px; margin-top: 12px; }
.swl-meter { background: #0c1326; border: 1px solid #1e2a45; border-radius: 8px; padding: 10px; }
.swl-meter-head { display: flex; justify-content: space-between; font-size: 12px; margin-bottom: 6px; }
.swl-bar-bg { width: 100%; height: 8px; background: #1e293b; border-radius: 999px; overflow: hidden; }
.swl-bar-fill { height: 100%; border-radius: 999px; transition: width 0.25s ease; }
.swl-row { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; justify-content: space-between; margin-bottom: 10px; }
.swl-split { display: grid; grid-template-columns: repeat(auto-fit, minmax(280px, 1fr)); gap: 12px; }
.swl-ring-grid { display: grid; grid-template-columns: repeat(4, 1fr); gap: 6px; }
.swl-slot {
  background: #0b1121; border: 1px solid #223052; border-radius: 7px; padding: 7px; font-size: 11px;
  font-family: ui-monospace, monospace; transition: all 0.2s ease;
}
.swl-slot.READY { border-color: #38bdf8; background: rgba(56,189,248,0.12); }
.swl-slot.SERVING { border-color: #fbbf24; background: rgba(251,191,36,0.14); }
.swl-slot.DONE { border-color: #34d399; background: rgba(52,211,153,0.12); }
.swl-console {
  background: #060a14; border: 1px solid #1d2944; border-radius: 8px; padding: 10px;
  font-family: ui-monospace, monospace; font-size: 11px; line-height: 1.5; height: 170px; overflow-y: auto;
  color: #a7f3d0;
}
.swl-stat-grid { display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-bottom: 10px; }
.swl-stat { background: #0c1326; border: 1px solid #1f2b48; border-radius: 8px; padding: 8px; }
.swl-stat .k { font-size: 11px; color: var(--muted); }
.swl-stat .v { font-size: 15px; font-weight: 700; font-family: ui-monospace, monospace; margin-top: 2px; }
`;

export async function mount(container, ctx = {}) {
  let wasm = await instantiateWasm(ctx.wasmBytes || ctx.wasmUrl || new URL("./app.wasm", import.meta.url));
  let api = makeApi(wasm);

  const state = {
    tab: "layout", // "layout" | "warp"
    fields: [
      { name: "pos_x", type: "f32", enabled: true },
      { name: "pos_y", type: "f32", enabled: true },
      { name: "mass", type: "f64", enabled: true },
      { name: "entity_id", type: "i32", enabled: true },
      { name: "flags", type: "u8", enabled: true },
    ],
    focusCol: 0,
    cap: 40,
    // Tab 2 state
    seed: 7,
    activeMode: 0,
    align: 16,
    stage: 0,
    playing: true,
    arenaHead: 1024,
    hostcallTick: 0,
    consoleLines: [],
  };

  container.innerHTML = "";
  const styleEl = document.createElement("style");
  styleEl.textContent = STYLE;
  container.appendChild(styleEl);

  const root = document.createElement("div");
  root.className = "swl-root";
  root.innerHTML = `
    <div class="swl-top">
      <div class="swl-title">
        <span>SoA Memory & Warp-Alloc Lab</span>
        <span class="swl-badge">Glorious WASM Layout + Warp Engine</span>
      </div>
      <div class="swl-tabs">
        <button class="swl-btn active" data-tab="layout">1. AoS vs SoaVec vs GpuSoa</button>
        <button class="swl-btn" data-tab="warp">2. Warp-Aggregated GpuArena + Hostcall</button>
      </div>
    </div>

    <div data-pane="layout">
      <div class="swl-card">
        <div class="swl-row">
          <strong style="font-size:13px">Struct Fields (toggle, change type, or click name to focus column scan)</strong>
          <div style="display:flex;gap:8px;align-items:center;font-size:12px;color:#94a3b8">
            <span>Elements: <strong data-val="cap" style="color:#e2e8f0">40</strong></span>
            <input type="range" min="16" max="128" step="8" value="40" data-in="cap" style="width:110px" />
          </div>
        </div>
        <div class="swl-fields" data-role="fields"></div>
        <canvas class="swl-canvas" data-canvas="layout"></canvas>
        <div class="swl-meters" data-role="meters"></div>
      </div>
    </div>

    <div data-pane="warp" style="display:none">
      <div class="swl-card">
        <div class="swl-row">
          <strong style="font-size:13px" data-role="stage-title">Stage 0</strong>
          <div style="display:flex;flex-wrap:wrap;gap:6px">
            <button class="swl-btn tiny" data-act="prev">Prev</button>
            <button class="swl-btn tiny active" data-act="play">Pause</button>
            <button class="swl-btn tiny" data-act="next">Next</button>
            <button class="swl-btn tiny" data-act="seed">New Requests</button>
            <select class="swl-select" data-in="mode">
              <option value="0">Warp: Full 32 lanes</option>
              <option value="1">Warp: Even 16 lanes</option>
              <option value="2">Warp: First 24 lanes</option>
              <option value="3">Warp: Divergent Mask</option>
            </select>
          </div>
        </div>
        <div class="swl-stat-grid" data-role="warp-stats"></div>
        <canvas class="swl-canvas" data-canvas="warp" style="height:265px"></canvas>
      </div>
      <div class="swl-split">
        <div class="swl-card" style="margin-bottom:0">
          <div class="swl-row" style="margin-bottom:8px">
            <strong style="font-size:13px">Pinned-Memory HostcallServer Ring (8 Slots)</strong>
            <span class="swl-badge" data-role="hc-badge">0 completed</span>
          </div>
          <div class="swl-ring-grid" data-role="hc-ring"></div>
        </div>
        <div class="swl-card" style="margin-bottom:0">
          <div class="swl-row" style="margin-bottom:8px">
            <strong style="font-size:13px">CPU HostcallServer::poll_once() Stream</strong>
            <span style="font-size:11px;color:#94a3b8">GPU -> PCIe Pinned -> CPU Console</span>
          </div>
          <div class="swl-console" data-role="hc-console"></div>
        </div>
      </div>
    </div>
  `;
  container.appendChild(root);

  const q = (sel) => root.querySelector(sel);
  const layoutCanvas = q('[data-canvas="layout"]');
  const warpCanvas = q('[data-canvas="warp"]');

  let layoutData = null;
  let warpData = null;
  let timerId = 0;
  let destroyed = false;

  function sizeCanvas(canvas, defaultH = 280) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const rect = canvas.getBoundingClientRect();
    const w = Math.max(300, Math.floor(rect.width || 720));
    const h = Math.max(200, Math.floor(rect.height || defaultH));
    if (canvas.width !== w * dpr || canvas.height !== h * dpr) {
      canvas.width = w * dpr;
      canvas.height = h * dpr;
    }
    const c = canvas.getContext("2d");
    c.setTransform(dpr, 0, 0, dpr, 0, 0);
    return { c, w, h };
  }

  function renderFieldEditor() {
    const el = q('[data-role="fields"]');
    el.innerHTML = "";
    let activeIdx = 0;
    state.fields.forEach((f, idx) => {
      const colIdx = f.enabled ? activeIdx++ : -1;
      const chip = document.createElement("div");
      chip.className = "swl-field-chip" + (!f.enabled ? " off" : "") + (colIdx === state.focusCol ? " focus" : "");

      const cb = document.createElement("input");
      cb.type = "checkbox";
      cb.checked = f.enabled;
      cb.addEventListener("change", () => {
        const enabledCount = state.fields.filter((x) => x.enabled).length;
        if (!cb.checked && enabledCount <= 1) {
          cb.checked = true;
          return;
        }
        f.enabled = cb.checked;
        if (state.focusCol >= state.fields.filter((x) => x.enabled).length) state.focusCol = 0;
        renderLayout();
      });

      const dot = document.createElement("span");
      dot.className = "swl-dot";
      dot.style.background = FIELD_COLORS[idx % FIELD_COLORS.length];

      const nameBtn = document.createElement("span");
      nameBtn.textContent = f.name;
      nameBtn.style.cursor = "pointer";
      nameBtn.style.fontWeight = "600";
      nameBtn.title = "Click to measure cache-line/coalescing scan of this field";
      nameBtn.addEventListener("click", () => {
        if (!f.enabled) return;
        state.focusCol = colIdx;
        renderLayout();
      });

      const sel = document.createElement("select");
      sel.className = "swl-select";
      TYPES.forEach((t) => {
        const opt = document.createElement("option");
        opt.value = t;
        opt.textContent = t;
        opt.selected = t === f.type;
        sel.appendChild(opt);
      });
      sel.addEventListener("change", () => {
        f.type = sel.value;
        renderLayout();
      });

      chip.append(cb, dot, nameBtn, sel);
      el.appendChild(chip);
    });
  }

  function drawLayoutCanvas() {
    if (!layoutData || layoutData.error) return;
    const { c, w, h } = sizeCanvas(layoutCanvas, 280);
    c.clearRect(0, 0, w, h);
    c.fillStyle = "#070b16";
    c.fillRect(0, 0, w, h);

    const padL = 16;
    const usableW = w - 32;
    const fields = layoutData.fields;
    const colorMap = new Map();
    state.fields.forEach((f, idx) => colorMap.set(f.name, FIELD_COLORS[idx % FIELD_COLORS.length]));

    const drawBand = (y, title, subtitle, totalBytes, alignLine, drawBytesFn) => {
      c.font = "bold 12px ui-sans-serif, system-ui";
      c.fillStyle = "#e2e8f0";
      c.fillText(title, padL, y);
      c.font = "11px ui-monospace, monospace";
      c.fillStyle = "#94a3b8";
      c.fillText(subtitle, padL + 235, y);

      const barY = y + 8;
      const barH = 44;
      const shownBytes = Math.min(totalBytes, 256);
      const pxPerByte = usableW / shownBytes;

      c.fillStyle = "#0f172a";
      c.fillRect(padL, barY, usableW, barH);
      drawBytesFn(barY, barH, shownBytes, pxPerByte);

      // Alignment grid markers (64B cache lines or 256B GPU sectors)
      c.strokeStyle = "rgba(248,250,252,0.42)";
      c.lineWidth = 1.2;
      for (let b = 0; b <= shownBytes; b += alignLine) {
        const x = padL + b * pxPerByte;
        c.beginPath();
        c.moveTo(x, barY - 2);
        c.lineTo(x, barY + barH + 3);
        c.stroke();
        c.fillStyle = "#94a3b8";
        c.font = "9px ui-monospace, monospace";
        if (b < shownBytes) c.fillText(`${b}B`, x + 2, barY + barH + 12);
      }
    };

    // 1. AoS Band
    const aosStride = layoutData.aos.stride;
    drawBand(
      22,
      "1. Array of Structs (AoS)",
      `stride=${aosStride}B (pad=${layoutData.aos.padPerElem}B/elem) · total=${layoutData.aos.totalBytes}B`,
      Math.max(256, layoutData.aos.totalBytes),
      64,
      (barY, barH, shownBytes, pxPerByte) => {
        const nElems = Math.ceil(shownBytes / aosStride);
        for (let e = 0; e < nElems; e++) {
          const base = e * aosStride;
          // Fill padding background first
          const x0 = padL + base * pxPerByte;
          const ew = Math.min(shownBytes - base, aosStride) * pxPerByte;
          c.fillStyle = "#1e293b";
          c.fillRect(x0, barY, ew, barH);
          fields.forEach((f, fi) => {
            const fb = base + f.aosOffset;
            if (fb >= shownBytes) return;
            const fw = Math.min(shownBytes - fb, f.size) * pxPerByte;
            c.fillStyle = colorMap.get(f.name) || FIELD_COLORS[fi % FIELD_COLORS.length];
            c.globalAlpha = fi === layoutData.focusCol ? 1.0 : 0.34;
            c.fillRect(padL + fb * pxPerByte + 0.5, barY + 2, Math.max(1, fw - 1), barH - 4);
            c.globalAlpha = 1.0;
          });
        }
      }
    );

    // 2. CPU SoaVec<T> (64B AVX2 aligned columns)
    drawBand(
      114,
      "2. CPU SoaVec<T> (64B AVX2)",
      `64B aligned columns · 0 struct pad · total=${layoutData.soaCpu.totalBytes}B`,
      Math.max(256, layoutData.soaCpu.totalBytes),
      64,
      (barY, barH, shownBytes, pxPerByte) => {
        fields.forEach((f, fi) => {
          const start = f.cpuSoaOffset;
          const span = layoutData.cap * f.size;
          if (start >= shownBytes) return;
          const visible = Math.min(shownBytes - start, span);
          c.fillStyle = colorMap.get(f.name) || FIELD_COLORS[fi % FIELD_COLORS.length];
          c.globalAlpha = fi === layoutData.focusCol ? 1.0 : 0.42;
          c.fillRect(padL + start * pxPerByte, barY + 2, Math.max(2, visible * pxPerByte - 1), barH - 4);
          c.globalAlpha = 1.0;
          if (visible * pxPerByte > 36) {
            c.fillStyle = "#060b16";
            c.font = "bold 10px ui-monospace, monospace";
            c.fillText(`${f.name}[0..${layoutData.cap}]`, padL + start * pxPerByte + 4, barY + 25);
          }
        });
      }
    );

    // 3. GPU GpuSoa<T> (256B Warp-32 padded columns)
    drawBand(
      206,
      "3. GPU GpuSoa<T> (256B Warp-32)",
      `paddedCap=${layoutData.gpuPaddedCap} · 256B L2 sector align · total=${layoutData.gpuSoa.totalBytes}B`,
      Math.max(256, layoutData.gpuSoa.totalBytes),
      64,
      (barY, barH, _shownBytes, _pxPerByte) => {
        // Scale entire GPU slab proportionally so every column's 256B alignment is clearly visible
        const total = Math.max(256, layoutData.gpuSoa.totalBytes);
        const pxB = usableW / total;
        fields.forEach((f, fi) => {
          const start = f.gpuSoaOffset;
          const activeSpan = layoutData.cap * f.size;
          const padSpan = (layoutData.gpuPaddedCap - layoutData.cap) * f.size;
          c.fillStyle = colorMap.get(f.name) || FIELD_COLORS[fi % FIELD_COLORS.length];
          c.globalAlpha = fi === layoutData.focusCol ? 1.0 : 0.45;
          c.fillRect(padL + start * pxB, barY + 2, Math.max(2, activeSpan * pxB - 1), barH - 4);
          if (padSpan > 0) {
            c.fillStyle = "#334155";
            c.fillRect(padL + (start + activeSpan) * pxB, barY + 2, Math.max(1, padSpan * pxB), barH - 4);
          }
          c.globalAlpha = 1.0;
          if (activeSpan * pxB > 40) {
            c.fillStyle = "#060b16";
            c.font = "bold 10px ui-monospace, monospace";
            c.fillText(`${f.name} @${start}B`, padL + start * pxB + 4, barY + 25);
          }
        });
      }
    );
  }

  function renderLayout() {
    renderFieldEditor();
    q('[data-val="cap"]').textContent = String(state.cap);
    const schema = state.fields.filter((f) => f.enabled).map((f) => `${f.name}:${f.type}`).join(",");
    layoutData = api.analyzeSchema(schema, state.cap, state.focusCol);
    if (layoutData.error) return;

    const fName = layoutData.fields[layoutData.focusCol]?.name || "field";
    const aosCpu = layoutData.aos.cpuUtilX10 / 10;
    const soaCpu = layoutData.soaCpu.cpuUtilX10 / 10;
    const aosGpu = layoutData.aos.gpuCoalesceX10 / 10;
    const soaGpu = layoutData.gpuSoa.gpuCoalesceX10 / 10;

    q('[data-role="meters"]').innerHTML = `
      <div class="swl-meter">
        <div class="swl-meter-head"><span>AoS CPU Cache-Line Util (<code>${fName}</code>)</span><strong style="color:#f87171">${aosCpu.toFixed(1)}% (${layoutData.aos.cpuCacheLines32} lines)</strong></div>
        <div class="swl-bar-bg"><div class="swl-bar-fill" style="width:${Math.min(100, aosCpu)}%;background:#f87171"></div></div>
      </div>
      <div class="swl-meter">
        <div class="swl-meter-head"><span>SoaVec CPU Cache-Line Util (<code>${fName}</code>)</span><strong style="color:#34d399">${soaCpu.toFixed(1)}% (${layoutData.soaCpu.cpuCacheLines32} lines)</strong></div>
        <div class="swl-bar-bg"><div class="swl-bar-fill" style="width:${Math.min(100, soaCpu)}%;background:#34d399"></div></div>
      </div>
      <div class="swl-meter">
        <div class="swl-meter-head"><span>AoS GPU L2 Coalescing (Warp-32)</span><strong style="color:#fbbf24">${aosGpu.toFixed(1)}% (${layoutData.aos.gpuSectors32} sectors)</strong></div>
        <div class="swl-bar-bg"><div class="swl-bar-fill" style="width:${Math.min(100, aosGpu)}%;background:#fbbf24"></div></div>
      </div>
      <div class="swl-meter">
        <div class="swl-meter-head"><span>GpuSoa L2 Coalescing (Warp-32)</span><strong style="color:#38bdf8">${soaGpu.toFixed(1)}% (${layoutData.gpuSoa.gpuSectors32} sectors)</strong></div>
        <div class="swl-bar-bg"><div class="swl-bar-fill" style="width:${Math.min(100, soaGpu)}%;background:#38bdf8"></div></div>
      </div>
    `;
    drawLayoutCanvas();
  }

  function drawWarpCanvas() {
    if (!warpData) return;
    const { c, w, h } = sizeCanvas(warpCanvas, 265);
    c.clearRect(0, 0, w, h);
    c.fillStyle = "#070b16";
    c.fillRect(0, 0, w, h);

    const padX = 14;
    const usableW = w - padX * 2;
    const colW = usableW / 32;
    const roundIdx = Math.min(5, state.stage);
    const vals = warpData.rounds[roundIdx];
    const reqs = warpData.requests;

    // Draw shuffle arrows for stages 1..5
    if (state.stage >= 1 && state.stage <= 5) {
      const delta = 1 << (state.stage - 1);
      c.strokeStyle = "rgba(56,189,248,0.55)";
      c.lineWidth = 1.2;
      for (let lane = delta; lane < 32; lane++) {
        const x1 = padX + (lane - delta + 0.5) * colW;
        const x2 = padX + (lane + 0.5) * colW;
        const arcH = Math.min(46, 10 + delta * 2.1);
        c.beginPath();
        c.moveTo(x1, 74);
        c.quadraticCurveTo((x1 + x2) * 0.5, 74 - arcH, x2, 74);
        c.stroke();
      }
      c.fillStyle = "#7dd3fc";
      c.font = "bold 11px ui-monospace, monospace";
      c.fillText(`__shfl_up_sync(0xffffffff, inc, delta=${delta})  —  ${32 - delta} parallel lane additions`, padX, 20);
    } else if (state.stage === 0) {
      c.fillStyle = "#fbbf24";
      c.font = "bold 11px ui-monospace, monospace";
      c.fillText(`Naive CUDA: ${warpData.naiveAtomics} simultaneous L2 atomicAdd() stalls -> Glorious warp-aggregates first!`, padX, 20);
    } else {
      c.fillStyle = "#34d399";
      c.font = "bold 11px ui-monospace, monospace";
      c.fillText(`COMMIT: Lane 0 executes 1 atomicAdd(head, +${warpData.bumpBytes}B) -> broadcasts base @${warpData.arenaHeadBefore}B to all 32 lanes!`, padX, 20);
    }

    // 32 Lane boxes
    const boxY = 78;
    const boxH = 54;
    for (let l = 0; l < 32; l++) {
      const x = padX + l * colW + 1;
      const bw = Math.max(4, colW - 2);
      const active = reqs[l] > 0;
      const isLeader = state.stage === 6 && l === 0;
      c.fillStyle = isLeader ? "rgba(52,211,153,0.35)" : active ? "rgba(56,189,248,0.18)" : "#0f172a";
      c.strokeStyle = isLeader ? "#34d399" : active ? "#38bdf8" : "#1e293b";
      c.lineWidth = isLeader ? 2 : 1;
      c.fillRect(x, boxY, bw, boxH);
      c.strokeRect(x, boxY, bw, boxH);

      c.fillStyle = "#64748b";
      c.font = "9px ui-monospace, monospace";
      c.fillText(String(l), x + 2, boxY + 11);

      c.fillStyle = active ? "#f8fafc" : "#475569";
      c.font = "bold 9px ui-monospace, monospace";
      const label = state.stage === 6 ? (active ? `+${warpData.laneOffsets[l] - warpData.arenaHeadBefore}` : "-") : String(vals[l]);
      if (bw >= 16) c.fillText(label, x + 2, boxY + 34);
    }

    // VRAM GpuArena Slab Allocation Map
    const slabY = 166;
    const slabH = 52;
    c.fillStyle = "#94a3b8";
    c.font = "bold 11px ui-monospace, monospace";
    c.fillText(`GpuArena VRAM Slab  [head: ${warpData.arenaHeadBefore}B -> ${warpData.arenaHeadAfter}B  (+${warpData.bumpBytes}B in 1 atomic)]`, padX, slabY - 8);
    c.fillStyle = "#0e1629";
    c.strokeStyle = "#24304f";
    c.fillRect(padX, slabY, usableW, slabH);
    c.strokeRect(padX, slabY, usableW, slabH);

    const total = Math.max(1, warpData.totalBytes);
    const progress = state.stage === 6 ? 1 : state.stage / 6;
    for (let l = 0; l < 32; l++) {
      if (reqs[l] === 0) continue;
      const rel = warpData.laneOffsets[l] - warpData.arenaHeadBefore;
      const sx = padX + (rel / total) * usableW * progress;
      const sw = Math.max(2, (reqs[l] / total) * usableW * progress - 1);
      c.fillStyle = FIELD_COLORS[l % FIELD_COLORS.length];
      c.globalAlpha = state.stage === 6 ? 0.92 : 0.35;
      c.fillRect(sx, slabY + 4, sw, slabH - 8);
      c.globalAlpha = 1.0;
    }

    // Contention callout bar
    c.fillStyle = "#cbd5e1";
    c.font = "11px ui-monospace, monospace";
    const ratio = warpData.aggregatedAtomics > 0 ? Math.round(warpData.naiveAtomics / warpData.aggregatedAtomics) : 0;
    c.fillText(`L2 Atomic Contention Reduction: ${warpData.naiveAtomics} atomics -> ${warpData.aggregatedAtomics} atomic (${ratio}x less contention)`, padX, slabY + slabH + 22);
  }

  function renderWarpAndHostcall() {
    warpData = api.warpAllocSim(state.seed, state.activeMode, state.align, state.arenaHead);
    q('[data-role="stage-title"]').textContent = STAGE_TITLES[state.stage];
    const ratio = warpData.aggregatedAtomics > 0 ? Math.round(warpData.naiveAtomics / warpData.aggregatedAtomics) : 0;
    q('[data-role="warp-stats"]').innerHTML = `
      <div class="swl-stat"><div class="k">Active Lanes</div><div class="v">${warpData.activeLanes} / 32</div></div>
      <div class="swl-stat"><div class="k">Naive L2 Atomics</div><div class="v" style="color:#f87171">${warpData.naiveAtomics}</div></div>
      <div class="swl-stat"><div class="k">Glorious Aggregated</div><div class="v" style="color:#34d399">${warpData.aggregatedAtomics} (${ratio}x)</div></div>
      <div class="swl-stat"><div class="k">Warp Bump Bytes</div><div class="v" style="color:#38bdf8">${warpData.bumpBytes} B</div></div>
    `;
    drawWarpCanvas();

    const hc = api.hostcallRing(state.hostcallTick, 8);
    q('[data-role="hc-badge"]').textContent = `${hc.completed} RPCs served`;
    q('[data-role="hc-ring"]').innerHTML = hc.slots.map((s) => `
      <div class="swl-slot ${s.state}">
        <div style="display:flex;justify-content:space-between"><strong>#${s.slot}</strong><span>${s.state}</span></div>
        <div style="color:#7dd3fc;margin-top:3px;font-size:10px">${s.opcode}</div>
        <div style="color:#94a3b8;font-size:10px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis">${s.payload}</div>
      </div>
    `).join("");

    const doneSlot = hc.slots.find((s) => s.state === "DONE");
    if (doneSlot) {
      state.consoleLines.push(`[tick ${hc.tick}] ${doneSlot.opcode} -> ${doneSlot.payload}`);
      if (state.consoleLines.length > 14) state.consoleLines.shift();
    }
    const conEl = q('[data-role="hc-console"]');
    conEl.textContent = state.consoleLines.length ? state.consoleLines.join("\n") : "[HostcallServer] polling pinned ring buffer...";
    conEl.scrollTop = conEl.scrollHeight;
  }

  // Tab switching
  root.querySelectorAll("[data-tab]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.tab = btn.dataset.tab;
      root.querySelectorAll("[data-tab]").forEach((b) => b.classList.toggle("active", b.dataset.tab === state.tab));
      q('[data-pane="layout"]').style.display = state.tab === "layout" ? "" : "none";
      q('[data-pane="warp"]').style.display = state.tab === "warp" ? "" : "none";
      if (state.tab === "layout") renderLayout();
      else renderWarpAndHostcall();
    });
  });

  q('[data-in="cap"]').addEventListener("input", (e) => {
    state.cap = Number(e.target.value);
    renderLayout();
  });

  q('[data-act="prev"]').addEventListener("click", () => {
    state.stage = (state.stage + 6) % 7;
    renderWarpAndHostcall();
  });
  q('[data-act="next"]').addEventListener("click", () => {
    state.stage = (state.stage + 1) % 7;
    state.hostcallTick += 1;
    renderWarpAndHostcall();
  });
  q('[data-act="play"]').addEventListener("click", (e) => {
    state.playing = !state.playing;
    e.target.textContent = state.playing ? "Pause" : "Play";
    e.target.classList.toggle("active", state.playing);
  });
  q('[data-act="seed"]').addEventListener("click", () => {
    state.seed += 1;
    state.stage = 0;
    renderWarpAndHostcall();
  });
  q('[data-in="mode"]').addEventListener("change", (e) => {
    state.activeMode = Number(e.target.value);
    state.stage = 0;
    renderWarpAndHostcall();
  });

  const ro = typeof ResizeObserver !== "undefined" ? new ResizeObserver(() => {
    if (state.tab === "layout") drawLayoutCanvas();
    else drawWarpCanvas();
  }) : null;
  if (ro) { ro.observe(layoutCanvas); ro.observe(warpCanvas); }

  renderLayout();
  renderWarpAndHostcall();

  timerId = setInterval(() => {
    if (destroyed) return;
    if (state.tab === "warp" && state.playing) {
      state.stage = (state.stage + 1) % 7;
      if (state.stage === 0) state.arenaHead = (state.arenaHead + (warpData?.bumpBytes || 512)) % 65536;
      state.hostcallTick += 1;
      renderWarpAndHostcall();
    }
  }, 1150);

  return {
    destroy() {
      destroyed = true;
      if (timerId) clearInterval(timerId);
      if (ro) ro.disconnect();
      container.innerHTML = "";
    },
    async onRecompile(wasmBytes, _wgslText) {
      if (!wasmBytes) return;
      wasm = await instantiateWasm(wasmBytes);
      api = makeApi(wasm);
      renderLayout();
      renderWarpAndHostcall();
    },
  };
}
