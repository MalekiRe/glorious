// Linear Ownership Escape Room & `comptime for_fields` Auto-UI (`escape_room`)
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const DEC = new TextDecoder("utf-8");
const ENC = new TextEncoder();

const STRUCT_SNIPPETS = {
  render: `struct RenderConfig {
    width: i64,
    height: i64,
    exposure: f64,
    bloom: Bool,
    vsync: Bool,
    msaa_samples: i64
}

// Zero #[derive], zero runtime RTTI — unrolled at compile time!
fn to_pretty_json<T>(v: &T) -> String {
    let mut out = String::from("{\\n");
    for_fields(v) { name, field =>
        out.push_str(name);
        JsonField::write_json(field, &mut out)
    };
    out
}`,
  gpu: `struct GpuKernelJob {
    block_size: i64,
    grid_blocks: i64,
    smem_kb: i64,
    use_tensor_core: Bool,
    deterministic: Bool,
    max_regs: i64
}

// The EXACT same generic \`for_fields\` function works on ANY struct!
fn to_ui_bundle<T>(v: &T) -> String {
    for_fields(v) { name, field =>
        // emits name, type_name_of(field), size_of_val(field), value
    }
}`,
};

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
    puzzleCount: () => raw.puzzle_count(),
    puzzleInfo: (id) => unpackJson(raw.puzzle_info_json(id)),
    verifyPuzzle: (id, code) => {
      const inp = writeStr(code);
      try {
        return unpackJson(raw.verify_puzzle_json(id, inp.ptr, inp.len));
      } finally {
        if (raw.__wasm_free) raw.__wasm_free(inp.ptr);
      }
    },
    reflectRenderConfig: (cfg) =>
      unpackJson(
        raw.reflect_render_config_json(
          BigInt(Math.round(cfg.width)),
          BigInt(Math.round(cfg.height)),
          Number(cfg.exposure),
          cfg.bloom ? 1 : 0,
          cfg.vsync ? 1 : 0,
          BigInt(Math.round(cfg.msaa_samples))
        )
      ),
    reflectGpuJob: (job) =>
      unpackJson(
        raw.reflect_gpu_job_json(
          BigInt(Math.round(job.block_size)),
          BigInt(Math.round(job.grid_blocks)),
          BigInt(Math.round(job.smem_kb)),
          job.use_tensor_core ? 1 : 0,
          job.deterministic ? 1 : 0,
          BigInt(Math.round(job.max_regs))
        )
      ),
  };
}

const STYLE = `
.er-root {
  --bg: #0b1020; --panel: #11182c; --panel2: #16203a; --border: #24304f;
  --text: #e2e8f0; --muted: #94a3b8; --accent: #38bdf8; --good: #34d399;
  --warn: #fbbf24; --bad: #f87171;
  font-family: ui-sans-serif, system-ui, -apple-system, sans-serif;
  color: var(--text); background: var(--bg); border: 1px solid var(--border);
  border-radius: 14px; padding: 16px; box-sizing: border-box;
}
.er-root * { box-sizing: border-box; }
.er-top { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; margin-bottom: 12px; }
.er-title { font-size: 16px; font-weight: 700; display: flex; align-items: center; gap: 8px; }
.er-badge { font-size: 11px; font-weight: 600; padding: 2px 8px; border-radius: 999px; background: rgba(192,132,252,0.16); color: #e9d5ff; border: 1px solid rgba(192,132,252,0.4); }
.er-btn {
  background: var(--panel2); color: var(--text); border: 1px solid var(--border);
  border-radius: 8px; padding: 6px 12px; font-size: 12px; font-weight: 600; cursor: pointer;
}
.er-btn:hover { border-color: var(--accent); color: #fff; }
.er-btn.active { background: rgba(56,189,248,0.2); border-color: var(--accent); color: #e0f2fe; }
.er-btn.primary { background: rgba(52,211,153,0.18); border-color: rgba(52,211,153,0.55); color: #a7f3d0; }
.er-btn.tiny { padding: 4px 8px; font-size: 11px; }
.er-prog-wrap { margin-bottom: 12px; }
.er-prog-head { display: flex; justify-content: space-between; font-size: 12px; margin-bottom: 5px; color: var(--muted); }
.er-prog-bar { width: 100%; height: 8px; background: #172038; border-radius: 999px; overflow: hidden; }
.er-prog-fill { height: 100%; background: linear-gradient(90deg, #38bdf8, #34d399); border-radius: 999px; transition: width 0.25s ease; }
.er-pills { display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 12px; }
.er-pill {
  background: var(--panel); border: 1px solid var(--border); color: var(--muted);
  border-radius: 8px; padding: 5px 9px; font-size: 11.5px; font-weight: 600; cursor: pointer;
}
.er-pill.cur { border-color: var(--accent); color: #e0f2fe; background: rgba(56,189,248,0.16); }
.er-pill.solved { border-color: rgba(52,211,153,0.55); color: #6ee7b7; }
.er-card { background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 12px; margin-bottom: 12px; }
.er-editor {
  width: 100%; min-height: 195px; background: #070b16; color: #e2e8f0;
  border: 1px solid #1f2b48; border-radius: 8px; padding: 10px;
  font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 12.5px; line-height: 1.5;
  resize: vertical;
}
.er-status { border-radius: 8px; padding: 9px 11px; font-size: 12px; margin-top: 10px; border: 1px solid; }
.er-status.ok { background: rgba(52,211,153,0.11); border-color: rgba(52,211,153,0.45); color: #a7f3d0; }
.er-status.err { background: rgba(248,113,113,0.11); border-color: rgba(248,113,113,0.45); color: #fecaca; }
.er-hint { background: rgba(251,191,36,0.1); border: 1px solid rgba(251,191,36,0.4); border-radius: 8px; padding: 8px 10px; font-size: 12px; color: #fde68a; margin-top: 8px; }
.er-grid2 { display: grid; grid-template-columns: repeat(auto-fit, minmax(290px, 1fr)); gap: 12px; }
.er-field-row {
  display: flex; align-items: center; justify-content: space-between; gap: 10px;
  background: #0c1326; border: 1px solid #1e2a45; border-radius: 8px; padding: 8px 10px; margin-bottom: 7px;
}
.er-field-meta { font-family: ui-monospace, monospace; font-size: 11px; color: var(--muted); }
.er-input {
  background: #16203a; color: #f8fafc; border: 1px solid #2d3c61; border-radius: 6px;
  padding: 4px 8px; width: 92px; font-family: ui-monospace, monospace; font-size: 12px;
}
.er-pre {
  margin: 0; background: #070b16; border: 1px solid #1e2a45; border-radius: 8px; padding: 11px;
  font-family: ui-monospace, monospace; font-size: 12px; line-height: 1.48; color: #a7f3d0; overflow-x: auto;
}
`;

export async function mount(container, ctx = {}) {
  let wasm = await instantiateWasm(ctx.wasmBytes || ctx.wasmUrl || new URL("./app.wasm", import.meta.url));
  let api = makeApi(wasm);

  const count = api.puzzleCount();
  const puzzles = [];
  for (let i = 0; i < count; i++) puzzles.push(api.puzzleInfo(i));

  const state = {
    tab: "escape", // "escape" | "reflect"
    cur: 0,
    drafts: puzzles.map((p) => p.starter),
    solved: new Set(),
    showHint: false,
    showSol: false,
    lastResult: null,
    structMode: "render",
    renderCfg: { width: 1920, height: 1080, exposure: 1.25, bloom: true, vsync: true, msaa_samples: 4 },
    gpuJob: { block_size: 256, grid_blocks: 1024, smem_kb: 32, use_tensor_core: true, deterministic: false, max_regs: 64 },
  };

  container.innerHTML = "";
  const styleEl = document.createElement("style");
  styleEl.textContent = STYLE;
  container.appendChild(styleEl);

  const root = document.createElement("div");
  root.className = "er-root";
  root.innerHTML = `
    <div class="er-top">
      <div class="er-title">
        <span>Linear Ownership Escape Room & for_fields Auto-UI</span>
        <span class="er-badge">Use&lt;[1, 1]&gt; + Zero-Derive comptime</span>
      </div>
      <div style="display:flex;gap:6px">
        <button class="er-btn active" data-tab="escape">1. Escape Room (8 Puzzles)</button>
        <button class="er-btn" data-tab="reflect">2. comptime for_fields Auto-UI</button>
      </div>
    </div>

    <div data-pane="escape">
      <div class="er-prog-wrap">
        <div class="er-prog-head">
          <span data-role="prog-label">0 / 8 Rooms Escaped</span>
          <span data-role="verifier-mode"></span>
        </div>
        <div class="er-prog-bar"><div class="er-prog-fill" data-role="prog-fill" style="width:0%"></div></div>
      </div>
      <div class="er-pills" data-role="pills"></div>
      <div class="er-card">
        <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;margin-bottom:6px">
          <strong style="font-size:14px" data-role="p-title"></strong>
          <span class="er-badge" data-role="p-badge"></span>
        </div>
        <div style="font-size:12.5px;color:#cbd5e1;margin-bottom:10px" data-role="p-goal"></div>
        <textarea class="er-editor" spellcheck="false" data-in="code"></textarea>
        <div style="display:flex;flex-wrap:wrap;gap:7px;margin-top:10px">
          <button class="er-btn primary" data-act="check">Verify Solution</button>
          <button class="er-btn" data-act="hint">Hint</button>
          <button class="er-btn" data-act="solution">Toggle Solution</button>
          <button class="er-btn" data-act="reset">Reset</button>
          <button class="er-btn" data-act="next" style="margin-left:auto">Next Room -&gt;</button>
        </div>
        <div data-role="hint-box"></div>
        <div data-role="sol-box"></div>
        <div data-role="result-box"></div>
      </div>
    </div>

    <div data-pane="reflect" style="display:none">
      <div class="er-card">
        <div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:8px;margin-bottom:10px">
          <div>
            <strong style="font-size:13.5px">Live Glorious <code>for_fields</code> Struct Reflection (Compiled to WASM)</strong>
            <div style="font-size:12px;color:#94a3b8">Toggle or edit any field — WASM unrolls <code>for_fields(v)</code> to regenerate UI metadata & JSON with zero derives.</div>
          </div>
          <div style="display:flex;gap:6px">
            <button class="er-btn tiny active" data-struct="render">RenderConfig</button>
            <button class="er-btn tiny" data-struct="gpu">GpuKernelJob</button>
          </div>
        </div>
        <div class="er-grid2">
          <div>
            <div style="font-size:12px;font-weight:700;margin-bottom:6px">Auto-Generated Interactive Controls (<span data-role="bytes-total"></span>)</div>
            <div data-role="auto-ui"></div>
          </div>
          <div style="display:flex;flex-direction:column;gap:10px">
            <div>
              <div style="font-size:12px;font-weight:700;margin-bottom:6px">Auto-Generated JSON (from Glorious WASM <code>to_pretty_json&lt;T&gt;</code>)</div>
              <pre class="er-pre" data-role="auto-json"></pre>
            </div>
            <div>
              <div style="font-size:12px;font-weight:700;margin-bottom:6px">Glorious Source (Zero Derives / Zero Runtime RTTI)</div>
              <pre class="er-pre" style="color:#cbd5e1;font-size:11px" data-role="struct-src"></pre>
            </div>
          </div>
        </div>
      </div>
    </div>
  `;
  container.appendChild(root);

  const q = (sel) => root.querySelector(sel);
  const codeArea = q('[data-in="code"]');
  const hasLiveCompiler = Boolean(ctx.compiler && typeof ctx.compiler.check === "function");
  q('[data-role="verifier-mode"]').textContent = hasLiveCompiler
    ? "Verifier: live gloriousc.wasm + WASM fallback"
    : "Verifier: compiled Glorious WASM checker";

  function renderEscapeRoom() {
    const p = puzzles[state.cur];
    const pct = Math.round((state.solved.size / puzzles.length) * 100);
    q('[data-role="prog-label"]').textContent = `${state.solved.size} / ${puzzles.length} Rooms Escaped (${pct}%)`;
    q('[data-role="prog-fill"]').style.width = `${pct}%`;

    const pillsEl = q('[data-role="pills"]');
    pillsEl.innerHTML = "";
    puzzles.forEach((pz, i) => {
      const b = document.createElement("button");
      b.className = "er-pill" + (i === state.cur ? " cur" : "") + (state.solved.has(i) ? " solved" : "");
      b.textContent = (state.solved.has(i) ? "✓ " : "") + pz.title;
      b.addEventListener("click", () => {
        state.cur = i;
        state.showHint = false;
        state.showSol = false;
        state.lastResult = null;
        renderEscapeRoom();
      });
      pillsEl.appendChild(b);
    });

    q('[data-role="p-title"]').textContent = p.title;
    q('[data-role="p-badge"]').textContent = p.badge;
    q('[data-role="p-goal"]').textContent = p.goal;
    codeArea.value = state.drafts[state.cur];

    q('[data-role="hint-box"]').innerHTML = state.showHint
      ? `<div class="er-hint"><strong>Hint:</strong> ${p.hint}</div>`
      : "";

    const solBox = q('[data-role="sol-box"]');
    if (state.showSol) {
      solBox.innerHTML = `
        <div style="margin-top:8px">
          <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:4px;font-size:11.5px;color:#94a3b8">
            <span>Reference Solution</span>
            <button class="er-btn tiny" data-act="apply-sol">Copy into Editor</button>
          </div>
          <pre class="er-pre" style="font-size:11.5px"></pre>
        </div>`;
      solBox.querySelector("pre").textContent = p.solution;
      solBox.querySelector('[data-act="apply-sol"]').addEventListener("click", () => {
        state.drafts[state.cur] = p.solution;
        codeArea.value = p.solution;
        runVerify();
      });
    } else {
      solBox.innerHTML = "";
    }

    const resBox = q('[data-role="result-box"]');
    if (!state.lastResult) {
      resBox.innerHTML = "";
    } else {
      const r = state.lastResult;
      resBox.innerHTML = `
        <div class="er-status ${r.ok ? "ok" : "err"}">
          <strong>[${r.code}]</strong> ${r.message}
          ${r.engine ? `<span style="float:right;opacity:0.75;font-size:11px">${r.engine}</span>` : ""}
        </div>`;
    }
  }

  async function runVerify() {
    const code = codeArea.value;
    state.drafts[state.cur] = code;
    const wasmRes = api.verifyPuzzle(state.cur, code);
    let finalRes = { ...wasmRes, engine: "Glorious WASM verifier" };

    if (hasLiveCompiler) {
      try {
        const compRes = await ctx.compiler.check(code);
        const compErrors = Array.isArray(compRes)
          ? compRes
          : Array.isArray(compRes?.errors)
          ? compRes.errors
          : Array.isArray(compRes?.diagnostics)
          ? compRes.diagnostics.filter((d) => d.severity === "error")
          : [];
        if (compErrors.length > 0) {
          const first = typeof compErrors[0] === "string" ? compErrors[0] : compErrors[0].message || JSON.stringify(compErrors[0]);
          finalRes = { ok: false, code: "COMPILER", message: first, engine: "gloriousc.wasm" };
        } else if (wasmRes.ok) {
          finalRes = { ok: true, code: "PASS", message: wasmRes.message, engine: "gloriousc.wasm + WASM" };
        }
      } catch (_err) {
        // Fallback cleanly to compiled Glorious WASM verifier
      }
    }

    state.lastResult = finalRes;
    if (finalRes.ok) state.solved.add(state.cur);
    renderEscapeRoom();
  }

  function renderReflectTab() {
    const isRender = state.structMode === "render";
    const bundle = isRender ? api.reflectRenderConfig(state.renderCfg) : api.reflectGpuJob(state.gpuJob);
    const backing = isRender ? state.renderCfg : state.gpuJob;

    q('[data-role="bytes-total"]').textContent = `${bundle.structName} · ${bundle.totalFieldBytes}B payload`;
    q('[data-role="auto-json"]').textContent = bundle.json;
    q('[data-role="struct-src"]').textContent = STRUCT_SNIPPETS[state.structMode];

    const uiEl = q('[data-role="auto-ui"]');
    uiEl.innerHTML = "";
    bundle.fields.forEach((f) => {
      const row = document.createElement("div");
      row.className = "er-field-row";
      const left = document.createElement("div");
      left.innerHTML = `<div style="font-weight:700;font-size:12.5px">${f.name}</div><div class="er-field-meta">${f.type} · ${f.bytes}B · widget=${f.widget}</div>`;

      const right = document.createElement("div");
      if (f.widget === "toggle") {
        const cb = document.createElement("input");
        cb.type = "checkbox";
        cb.checked = Boolean(backing[f.name]);
        cb.style.transform = "scale(1.25)";
        cb.style.cursor = "pointer";
        cb.addEventListener("change", () => {
          backing[f.name] = cb.checked;
          renderReflectTab();
        });
        right.appendChild(cb);
      } else if (f.widget === "float") {
        const inp = document.createElement("input");
        inp.type = "number";
        inp.step = "0.05";
        inp.className = "er-input";
        inp.value = String(backing[f.name]);
        inp.addEventListener("input", () => {
          const n = Number(inp.value);
          if (Number.isFinite(n)) {
            backing[f.name] = n;
            renderReflectTab();
          }
        });
        right.appendChild(inp);
      } else {
        const inp = document.createElement("input");
        inp.type = "number";
        inp.step = f.name === "block_size" ? "32" : "1";
        inp.className = "er-input";
        inp.value = String(backing[f.name]);
        inp.addEventListener("input", () => {
          const n = Number(inp.value);
          if (Number.isFinite(n)) {
            backing[f.name] = Math.trunc(n);
            renderReflectTab();
          }
        });
        right.appendChild(inp);
      }
      row.append(left, right);
      uiEl.appendChild(row);
    });
  }

  // Events
  root.querySelectorAll("[data-tab]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.tab = btn.dataset.tab;
      root.querySelectorAll("[data-tab]").forEach((b) => b.classList.toggle("active", b.dataset.tab === state.tab));
      q('[data-pane="escape"]').style.display = state.tab === "escape" ? "" : "none";
      q('[data-pane="reflect"]').style.display = state.tab === "reflect" ? "" : "none";
      if (state.tab === "reflect") renderReflectTab();
      else renderEscapeRoom();
    });
  });

  root.querySelectorAll("[data-struct]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.structMode = btn.dataset.struct;
      root.querySelectorAll("[data-struct]").forEach((b) => b.classList.toggle("active", b.dataset.struct === state.structMode));
      renderReflectTab();
    });
  });

  codeArea.addEventListener("input", () => {
    state.drafts[state.cur] = codeArea.value;
  });

  q('[data-act="check"]').addEventListener("click", () => runVerify());
  q('[data-act="hint"]').addEventListener("click", () => {
    state.showHint = !state.showHint;
    renderEscapeRoom();
  });
  q('[data-act="solution"]').addEventListener("click", () => {
    state.showSol = !state.showSol;
    renderEscapeRoom();
  });
  q('[data-act="reset"]').addEventListener("click", () => {
    state.drafts[state.cur] = puzzles[state.cur].starter;
    state.lastResult = null;
    renderEscapeRoom();
  });
  q('[data-act="next"]').addEventListener("click", () => {
    state.cur = (state.cur + 1) % puzzles.length;
    state.showHint = false;
    state.showSol = false;
    state.lastResult = null;
    renderEscapeRoom();
  });

  renderEscapeRoom();
  renderReflectTab();

  return {
    destroy() {
      container.innerHTML = "";
    },
    async onRecompile(wasmBytes, _wgslText) {
      if (!wasmBytes) return;
      wasm = await instantiateWasm(wasmBytes);
      api = makeApi(wasm);
      renderEscapeRoom();
      renderReflectTab();
    },
  };
}
