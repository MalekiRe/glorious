// Live Binary Hotpatching (`glorious-patch`) Safety Simulator (`hotpatch_sim`)
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const DEC = new TextDecoder("utf-8");

const PATCH_CARDS = [
  {
    id: 0,
    title: "Body-only hotfix",
    expected: "SAFE [patch]",
    kind: "safe",
    diff: "fn step_output(s: &State) -> i64 {\n-  s.count * s.mult\n+  s.count * s.mult + 100\n}",
  },
  {
    id: 1,
    title: "Reorder struct fields",
    expected: "LAYOUT [zero-move]",
    kind: "layout",
    diff: "struct State {\n-  count: i64, mult: i64\n+  mult: i64, count: i64\n}",
  },
  {
    id: 2,
    title: "Add field bonus: i64",
    expected: "LAYOUT [side-table]",
    kind: "layout",
    diff: "struct State {\n   count: i64, mult: i64,\n+  bonus: i64 // __glo_ext_get\n}",
  },
  {
    id: 3,
    title: "Widen effect / {} -> / {Console}",
    expected: "REJECT [effect-widening]",
    kind: "reject",
    diff: "-fn step_output(s: &State) -> i64 / {}\n+fn step_output(s: &State) -> i64 / {Console}",
  },
  {
    id: 4,
    title: "Grow #[repr(C)] struct",
    expected: "REJECT [ffi-layout]",
    kind: "reject",
    diff: "#[repr(C)] struct CHeader {\n   a: i64, b: i64,\n+  extra: i64 // 16B -> 24B!\n}",
  },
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
  return {
    init: () => raw.sim_init(),
    free: (h) => raw.sim_free(h),
    tick: (h) => unpackJson(raw.sim_tick(h)),
    snapshot: (h) => unpackJson(raw.sim_snapshot(h)),
    applyPatch: (h, id) => unpackJson(raw.sim_apply_patch(h, id)),
    rollback: (h) => unpackJson(raw.sim_rollback(h)),
  };
}

const STYLE = `
.hps-root {
  --bg: #0b1020; --panel: #11182c; --panel2: #16203a; --border: #24304f;
  --text: #e2e8f0; --muted: #94a3b8; --accent: #38bdf8; --good: #34d399;
  --warn: #fbbf24; --bad: #f87171;
  font-family: ui-sans-serif, system-ui, -apple-system, sans-serif;
  color: var(--text); background: var(--bg); border: 1px solid var(--border);
  border-radius: 14px; padding: 16px; box-sizing: border-box;
}
.hps-root * { box-sizing: border-box; }
.hps-top { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; margin-bottom: 12px; }
.hps-title { font-size: 16px; font-weight: 700; display: flex; align-items: center; gap: 8px; }
.hps-pill { font-size: 11px; font-weight: 700; padding: 3px 9px; border-radius: 999px; font-family: ui-monospace, monospace; }
.hps-pill.live { background: rgba(52,211,153,0.16); color: #6ee7b7; border: 1px solid rgba(52,211,153,0.4); }
.hps-pill.ver { background: rgba(56,189,248,0.16); color: #7dd3fc; border: 1px solid rgba(56,189,248,0.4); }
.hps-btn {
  background: var(--panel2); color: var(--text); border: 1px solid var(--border);
  border-radius: 8px; padding: 6px 11px; font-size: 12px; font-weight: 600; cursor: pointer;
}
.hps-btn:hover { border-color: var(--accent); color: #fff; }
.hps-btn:disabled { opacity: 0.4; cursor: not-allowed; }
.hps-btn.rollback { border-color: rgba(251,191,36,0.55); color: #fde68a; background: rgba(251,191,36,0.12); }
.hps-grid { display: grid; grid-template-columns: 1.2fr 1fr; gap: 14px; margin-bottom: 14px; }
@media (max-width: 780px) { .hps-grid { grid-template-columns: 1fr; } }
.hps-card { background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 12px; }
.hps-stats { display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-bottom: 10px; }
.hps-stat { background: #0b1121; border: 1px solid #1e2a45; border-radius: 8px; padding: 8px; }
.hps-stat .k { font-size: 11px; color: var(--muted); }
.hps-stat .v { font-size: 15px; font-weight: 700; font-family: ui-monospace, monospace; margin-top: 2px; }
.hps-canvas { width: 100%; height: 175px; display: block; border-radius: 8px; background: #070b16; border: 1px solid #1d2944; }
.hps-layout-bar { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 10px; }
.hps-slot {
  background: #0d152a; border: 1px solid #26355a; border-radius: 7px; padding: 6px 9px;
  font-family: ui-monospace, monospace; font-size: 11px;
}
.hps-slot.ext { border-color: #c084fc; background: rgba(192,132,252,0.13); color: #e9d5ff; }
.hps-patches { display: grid; grid-template-columns: repeat(auto-fit, minmax(215px, 1fr)); gap: 10px; margin-bottom: 12px; }
.hps-pcard {
  background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 10px;
  display: flex; flex-direction: column; justify-content: space-between; gap: 8px; cursor: pointer;
  transition: transform 0.12s ease, border-color 0.15s ease;
}
.hps-pcard:hover { transform: translateY(-2px); border-color: var(--accent); }
.hps-pcard.reject:hover { border-color: var(--bad); }
.hps-pcard pre {
  margin: 0; background: #070b16; border: 1px solid #1a243d; border-radius: 6px; padding: 7px;
  font-family: ui-monospace, monospace; font-size: 10.5px; line-height: 1.4; color: #cbd5e1; overflow-x: auto;
}
.hps-tag { font-size: 10px; font-weight: 700; padding: 2px 6px; border-radius: 4px; font-family: ui-monospace, monospace; align-self: flex-start; }
.hps-tag.safe { background: rgba(52,211,153,0.15); color: #6ee7b7; }
.hps-tag.layout { background: rgba(56,189,248,0.15); color: #7dd3fc; }
.hps-tag.reject { background: rgba(248,113,113,0.16); color: #fca5a5; }
.hps-log {
  background: #060a14; border: 1px solid #1d2944; border-radius: 8px; padding: 10px;
  font-family: ui-monospace, monospace; font-size: 11px; line-height: 1.5; height: 220px; overflow-y: auto;
}
.hps-log-entry { padding: 5px 7px; border-radius: 5px; margin-bottom: 6px; border-left: 3px solid; }
.hps-log-entry.PATCHED { background: rgba(52,211,153,0.09); border-color: #34d399; }
.hps-log-entry.BLOCKED { background: rgba(248,113,113,0.1); border-color: #f87171; }
.hps-log-entry.ROLLED_BACK { background: rgba(251,191,36,0.1); border-color: #fbbf24; }
`;

export async function mount(container, ctx = {}) {
  let wasm = await instantiateWasm(ctx.wasmBytes || ctx.wasmUrl || new URL("./app.wasm", import.meta.url));
  let api = makeApi(wasm);
  let simPtr = api.init();

  const state = {
    running: true,
    snap: api.snapshot(simPtr),
    logs: [],
    markers: [], // { frame, label, color }
  };

  container.innerHTML = "";
  const styleEl = document.createElement("style");
  styleEl.textContent = STYLE;
  container.appendChild(styleEl);

  const root = document.createElement("div");
  root.className = "hps-root";
  root.innerHTML = `
    <div class="hps-top">
      <div class="hps-title">
        <span>glorious-patch Live Safety Simulator</span>
        <span class="hps-pill live" data-role="pid">PID 4096 · RUNNING</span>
        <span class="hps-pill ver" data-role="ver">v1</span>
      </div>
      <div style="display:flex;gap:7px;flex-wrap:wrap">
        <button class="hps-btn rollback" data-act="rollback" disabled>Rollback v1</button>
        <button class="hps-btn" data-act="toggle">Pause</button>
        <button class="hps-btn" data-act="reset">Restart PID</button>
      </div>
    </div>

    <div class="hps-patches" data-role="patches"></div>

    <div class="hps-grid">
      <div class="hps-card">
        <div class="hps-stats" data-role="stats"></div>
        <canvas class="hps-canvas" data-canvas="spark"></canvas>
        <div class="hps-layout-bar" data-role="layout"></div>
      </div>
      <div class="hps-card">
        <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:8px;font-size:13px;font-weight:700">
          <span>Semantic Safety Gate & Audit Log</span>
          <span style="font-size:11px;color:#94a3b8" data-role="tramp">__glo_x86_step_v1</span>
        </div>
        <div class="hps-log" data-role="log"></div>
      </div>
    </div>
  `;
  container.appendChild(root);

  const q = (sel) => root.querySelector(sel);
  const sparkCanvas = q('[data-canvas="spark"]');
  let timerId = 0;
  let destroyed = false;

  // Render 5 one-click patch cards
  const patchesEl = q('[data-role="patches"]');
  PATCH_CARDS.forEach((p) => {
    const card = document.createElement("div");
    card.className = `hps-pcard ${p.kind}`;
    card.innerHTML = `
      <div>
        <div style="font-size:13px;font-weight:700;margin-bottom:4px">${p.title}</div>
        <span class="hps-tag ${p.kind}">${p.expected}</span>
      </div>
      <pre>${p.diff}</pre>
      <button class="hps-btn" style="width:100%;font-size:11px">Apply Live Patch</button>
    `;
    card.addEventListener("click", () => {
      const res = api.applyPatch(simPtr, p.id);
      state.snap = res;
      state.logs.unshift({
        frame: res.frame,
        ver: res.version,
        status: res.status,
        verdict: res.verdict,
        detail: res.detail,
        tramp: res.trampoline,
      });
      if (state.logs.length > 20) state.logs.pop();
      if (res.status === "PATCHED") {
        state.markers.push({ frame: res.frame, label: `v${res.version}`, color: p.kind === "safe" ? "#34d399" : "#38bdf8" });
        if (state.markers.length > 10) state.markers.shift();
      }
      render();
    });
    patchesEl.appendChild(card);
  });

  function drawSparkline() {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const rect = sparkCanvas.getBoundingClientRect();
    const w = Math.max(280, Math.floor(rect.width || 480));
    const h = Math.max(150, Math.floor(rect.height || 175));
    if (sparkCanvas.width !== w * dpr || sparkCanvas.height !== h * dpr) {
      sparkCanvas.width = w * dpr;
      sparkCanvas.height = h * dpr;
    }
    const c = sparkCanvas.getContext("2d");
    c.setTransform(dpr, 0, 0, dpr, 0, 0);

    c.clearRect(0, 0, w, h);
    c.fillStyle = "#070b16";
    c.fillRect(0, 0, w, h);

    const pts = state.snap.sparkline || [];
    if (pts.length === 0) return;

    const minV = Math.min(-20, ...pts);
    const maxV = Math.max(180, ...pts);
    const span = Math.max(1, maxV - minV);
    const pad = { l: 38, r: 14, t: 18, b: 22 };
    const pw = w - pad.l - pad.r;
    const ph = h - pad.t - pad.b;

    // Horizontal grid
    c.strokeStyle = "#17223a";
    c.lineWidth = 1;
    c.font = "10px ui-monospace, monospace";
    c.fillStyle = "#64748b";
    for (let i = 0; i <= 4; i++) {
      const y = pad.t + (ph * i) / 4;
      const val = Math.round(maxV - (span * i) / 4);
      c.beginPath();
      c.moveTo(pad.l, y);
      c.lineTo(pad.l + pw, y);
      c.stroke();
      c.fillText(String(val), 5, y + 3);
    }

    const xOf = (i) => pad.l + (pts.length <= 1 ? 0 : (i / (pts.length - 1)) * pw);
    const yOf = (v) => pad.t + ph * (1 - (v - minV) / span);

    // Draw patch markers
    const firstFrame = state.snap.frame - pts.length + 1;
    state.markers.forEach((m) => {
      const idx = m.frame - firstFrame;
      if (idx >= 0 && idx < pts.length) {
        const mx = xOf(idx);
        c.strokeStyle = m.color;
        c.setLineDash([3, 3]);
        c.beginPath();
        c.moveTo(mx, pad.t);
        c.lineTo(mx, pad.t + ph);
        c.stroke();
        c.setLineDash([]);
        c.fillStyle = m.color;
        c.fillText(m.label, mx + 3, pad.t + 10);
      }
    });

    // Sparkline curve
    const lineColor = state.snap.formula === 2 ? "#c084fc" : state.snap.formula === 1 ? "#34d399" : "#38bdf8";
    c.strokeStyle = lineColor;
    c.lineWidth = 2.4;
    c.beginPath();
    pts.forEach((v, i) => {
      const x = xOf(i);
      const y = yOf(v);
      if (i === 0) c.moveTo(x, y);
      else c.lineTo(x, y);
    });
    c.stroke();

    // Glowing live head dot
    const lx = xOf(pts.length - 1);
    const ly = yOf(pts[pts.length - 1]);
    c.fillStyle = lineColor;
    c.beginPath();
    c.arc(lx, ly, 4.5, 0, Math.PI * 2);
    c.fill();

    c.fillStyle = "#94a3b8";
    c.fillText(`live step_output() trace  (0 restarts, frame #${state.snap.frame})`, pad.l, h - 6);
  }

  function render() {
    const s = state.snap;
    q('[data-role="ver"]').textContent = `v${s.version}`;
    q('[data-role="tramp"]').textContent = s.trampoline;

    const rb = q('[data-act="rollback"]');
    rb.disabled = !s.canRollback;
    rb.textContent = s.canRollback ? `Rollback v${s.version} -> v${Math.max(1, s.version - 1)}` : "Rollback (at v1)";

    q('[data-role="stats"]').innerHTML = `
      <div class="hps-stat"><div class="k">Live Frame</div><div class="v" style="color:#38bdf8">#${s.frame}</div></div>
      <div class="hps-stat"><div class="k">State.count / mult</div><div class="v">${s.count} / ${s.mult}</div></div>
      <div class="hps-stat"><div class="k">Live Output y</div><div class="v" style="color:#34d399">${s.output}</div></div>
      <div class="hps-stat"><div class="k">Patches / Blocked</div><div class="v">${s.appliedPatches} / <span style="color:#f87171">${s.blockedPatches}</span></div></div>
    `;

    const orderNote = s.reordered ? "source=(mult,count) -> physical=(count@+0, mult@+8)" : "source=(count,mult) -> physical=(count@+0, mult@+8)";
    q('[data-role="layout"]').innerHTML =
      s.layout.fields
        .map((f) =>
          f.offset >= 0
            ? `<div class="hps-slot"><strong>.${f.name}</strong>: ${f.type} @+${f.offset} (${f.size}B)</div>`
            : `<div class="hps-slot ext"><strong>.${f.name}</strong>: ${f.type} = ${s.bonus} · side-table key=${String(s.extFieldKey).slice(0, 10)}..</div>`
        )
        .join("") + `<div style="width:100%;font-size:11px;color:#94a3b8;margin-top:2px">${orderNote}</div>`;

    const logEl = q('[data-role="log"]');
    if (state.logs.length === 0) {
      logEl.innerHTML = `<div style="color:#94a3b8">Click any patch card above to hotpatch the live Glorious process without restarting it.</div>`;
    } else {
      logEl.innerHTML = state.logs
        .map(
          (l) => `
        <div class="hps-log-entry ${l.status}">
          <div style="display:flex;justify-content:space-between">
            <strong>${l.verdict}</strong>
            <span style="color:#94a3b8">frame #${l.frame} · v${l.ver}</span>
          </div>
          <div style="margin-top:3px;color:#cbd5e1">${l.detail}</div>
        </div>
      `
        )
        .join("");
    }

    drawSparkline();
  }

  q('[data-act="rollback"]').addEventListener("click", () => {
    const res = api.rollback(simPtr);
    state.snap = res;
    state.logs.unshift({
      frame: res.frame,
      ver: res.version,
      status: res.status,
      verdict: res.verdict,
      detail: res.detail,
      tramp: res.trampoline,
    });
    state.markers.push({ frame: res.frame, label: `rb->v${res.version}`, color: "#fbbf24" });
    render();
  });

  q('[data-act="toggle"]').addEventListener("click", (e) => {
    state.running = !state.running;
    e.target.textContent = state.running ? "Pause" : "Resume";
    q('[data-role="pid"]').textContent = state.running ? "PID 4096 · RUNNING" : "PID 4096 · PAUSED";
  });

  q('[data-act="reset"]').addEventListener("click", () => {
    api.free(simPtr);
    simPtr = api.init();
    state.snap = api.snapshot(simPtr);
    state.logs = [];
    state.markers = [];
    render();
  });

  const ro = typeof ResizeObserver !== "undefined" ? new ResizeObserver(() => drawSparkline()) : null;
  if (ro) ro.observe(sparkCanvas);

  render();

  timerId = setInterval(() => {
    if (destroyed || !state.running) return;
    state.snap = api.tick(simPtr);
    render();
  }, 420);

  return {
    destroy() {
      destroyed = true;
      if (timerId) clearInterval(timerId);
      if (ro) ro.disconnect();
      if (simPtr) {
        api.free(simPtr);
        simPtr = 0;
      }
      container.innerHTML = "";
    },
    async onRecompile(wasmBytes, _wgslText) {
      if (!wasmBytes) return;
      wasm = await instantiateWasm(wasmBytes);
      api = makeApi(wasm);
      simPtr = api.init();
      state.snap = api.snapshot(simPtr);
      render();
    },
  };
}
