// Covey ECS Flagship 4: Pure-Glorious Flexbox + SDF UI Rasterizer & Live MCP Console — Gallery View
// Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

async function instantiateWasm(wasmBytesOrUrl) {
  let bytes;
  if (wasmBytesOrUrl instanceof Uint8Array || wasmBytesOrUrl instanceof ArrayBuffer) {
    bytes = wasmBytesOrUrl;
  } else {
    const resp = await fetch(wasmBytesOrUrl);
    if (!resp.ok) throw new Error(`Failed to fetch WASM (${resp.status})`);
    bytes = await resp.arrayBuffer();
  }
  let mem = null;
  const { instance } = await WebAssembly.instantiate(bytes, {
    wasi_snapshot_preview1: {
      fd_write(_fd, iovs, n, nwr) {
        const dv = new DataView(mem.buffer);
        let total = 0;
        for (let i = 0; i < n; i++) total += dv.getUint32(iovs + i * 8 + 4, true);
        dv.setUint32(nwr, total, true);
        return 0;
      },
      proc_exit(code) {
        throw new Error(`WASM proc_exit(${code})`);
      },
    },
  });
  mem = instance.exports.memory;
  return instance.exports;
}

export async function mount(container, ctx = {}) {
  const uid = `cui_${Math.random().toString(36).slice(2, 8)}`;
  container.innerHTML = "";
  const enc = new TextEncoder();
  const dec = new TextDecoder("utf-8");

  const root = document.createElement("div");
  root.className = `${uid}-wrap`;
  root.innerHTML = `
    <style>
      .${uid}-wrap {
        font-family: ui-sans-serif, system-ui, -apple-system, sans-serif;
        color: #e2e8f0;
        background: #070b14;
        border: 1px solid #1e293b;
        border-radius: 12px;
        overflow: hidden;
        display: flex;
        flex-direction: column;
      }
      .${uid}-toolbar {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        justify-content: space-between;
        gap: 10px;
        padding: 10px 14px;
        background: linear-gradient(180deg, #0d1424 0%, #090e1a 100%);
        border-bottom: 1px solid #1e293b;
      }
      .${uid}-group {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        gap: 8px;
      }
      .${uid}-slider-lbl {
        display: flex;
        align-items: center;
        gap: 6px;
        font-size: 11.5px;
        font-family: ui-monospace, monospace;
        color: #94a3b8;
      }
      .${uid}-slider-lbl input {
        width: 108px;
        accent-color: #38bdf8;
        cursor: pointer;
      }
      .${uid}-btn {
        background: #131c31;
        color: #cbd5e1;
        border: 1px solid #334155;
        border-radius: 7px;
        padding: 5px 10px;
        font-size: 12px;
        font-weight: 600;
        cursor: pointer;
        transition: all 0.14s ease;
      }
      .${uid}-btn:hover {
        border-color: #38bdf8;
        color: #fff;
      }
      .${uid}-btn.active {
        background: linear-gradient(135deg, #0284c7 0%, #6366f1 100%);
        border-color: #38bdf8;
        color: #fff;
      }
      .${uid}-btn.wire.active {
        background: linear-gradient(135deg, #db2777 0%, #be185d 100%);
        border-color: #f472b6;
      }
      .${uid}-stage {
        min-height: 360px;
        background:
          radial-gradient(circle at 20% 20%, rgba(56, 189, 248, 0.08), transparent 45%),
          radial-gradient(circle at 80% 80%, rgba(167, 139, 250, 0.08), transparent 45%),
          #050811;
        display: flex;
        flex-direction: column;
        align-items: center;
        justify-content: center;
        padding: 14px;
        gap: 8px;
        overflow: auto;
      }
      .${uid}-canvas {
        border-radius: 10px;
        border: 1px solid #334155;
        box-shadow: 0 14px 40px rgba(0, 0, 0, 0.55);
        image-rendering: pixelated;
        max-width: 100%;
      }
      .${uid}-meta {
        font-family: ui-monospace, monospace;
        font-size: 11px;
        color: #94a3b8;
      }
      .${uid}-mcp {
        border-top: 1px solid #1e293b;
        background: #090e1a;
        padding: 12px 14px;
        display: flex;
        flex-direction: column;
        gap: 8px;
      }
      .${uid}-mcp-hdr {
        display: flex;
        flex-wrap: wrap;
        justify-content: space-between;
        align-items: center;
        gap: 6px;
      }
      .${uid}-mcp-pills {
        display: flex;
        flex-wrap: wrap;
        gap: 6px;
      }
      .${uid}-pill {
        background: #0f172a;
        color: #7dd3fc;
        border: 1px solid #1e3a5f;
        border-radius: 6px;
        padding: 4px 8px;
        font-family: ui-monospace, monospace;
        font-size: 11px;
        cursor: pointer;
      }
      .${uid}-pill:hover {
        background: #1e293b;
        border-color: #38bdf8;
        color: #fff;
      }
      .${uid}-mcp-form {
        display: flex;
        gap: 6px;
      }
      .${uid}-input {
        flex: 1;
        background: #050811;
        color: #e2e8f0;
        border: 1px solid #334155;
        border-radius: 7px;
        padding: 7px 10px;
        font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
        font-size: 12px;
      }
      .${uid}-input:focus {
        outline: none;
        border-color: #38bdf8;
      }
      .${uid}-log {
        margin: 0;
        background: #050811;
        border: 1px solid #1e293b;
        border-radius: 8px;
        padding: 9px 11px;
        font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
        font-size: 11.5px;
        line-height: 1.45;
        color: #a5f3fc;
        max-height: 175px;
        overflow: auto;
        white-space: pre-wrap;
        word-break: break-word;
      }
    </style>
    <div class="${uid}-toolbar">
      <div class="${uid}-group">
        <label class="${uid}-slider-lbl">
          W: <span data-k="wval">560</span>px
          <input type="range" min="300" max="640" value="560" data-k="wslider" />
        </label>
        <label class="${uid}-slider-lbl">
          H: <span data-k="hval">340</span>px
          <input type="range" min="240" max="420" value="340" data-k="hslider" />
        </label>
      </div>
      <div class="${uid}-group">
        <button class="${uid}-btn active" data-theme="0">Dark</button>
        <button class="${uid}-btn" data-theme="1">Light</button>
        <button class="${uid}-btn" data-theme="2">Sunset</button>
        <button class="${uid}-btn wire" data-action="wire">Wireframe: OFF</button>
        <button class="${uid}-btn" data-action="step">Step Tick</button>
      </div>
    </div>
    <div class="${uid}-stage">
      <canvas class="${uid}-canvas" width="560" height="340"></canvas>
      <div class="${uid}-meta" data-k="meta">100% Pure-Glorious WASM ImageData · 19 Flexbox Nodes · SDF Anti-Aliased</div>
    </div>
    <div class="${uid}-mcp">
      <div class="${uid}-mcp-hdr">
        <strong style="font-size:12px;color:#cbd5e1;">Live Covey MCP JSON-RPC Console (Executed Inside Glorious WASM)</strong>
        <div class="${uid}-mcp-pills">
          <button class="${uid}-pill" data-cmd='{"jsonrpc":"2.0","id":1,"method":"inspect","params":{}}'>inspect</button>
          <button class="${uid}-pill" data-cmd='{"jsonrpc":"2.0","id":2,"method":"step","params":{}}'>step</button>
          <button class="${uid}-pill" data-cmd='{"jsonrpc":"2.0","id":3,"method":"set_theme","params":{"theme":"sunset"}}'>set_theme(sunset)</button>
          <button class="${uid}-pill" data-cmd='{"jsonrpc":"2.0","id":4,"method":"explain","params":{}}'>explain</button>
          <button class="${uid}-pill" data-cmd='{"jsonrpc":"2.0","id":5,"method":"list_widgets","params":{}}'>list_widgets</button>
        </div>
      </div>
      <form class="${uid}-mcp-form" data-k="form">
        <input class="${uid}-input" data-k="cmd" placeholder='Type inspect, step, set_theme light, explain, list_widgets, or raw JSON-RPC...' />
        <button class="${uid}-btn active" type="submit">Send RPC</button>
      </form>
      <pre class="${uid}-log" data-k="log"></pre>
    </div>
  `;
  container.appendChild(root);

  const canvas = root.querySelector("canvas");
  const ctx2d = canvas.getContext("2d", { alpha: false });
  const wSlider = root.querySelector('[data-k="wslider"]');
  const hSlider = root.querySelector('[data-k="hslider"]');
  const wVal = root.querySelector('[data-k="wval"]');
  const hVal = root.querySelector('[data-k="hval"]');
  const metaEl = root.querySelector('[data-k="meta"]');
  const themeBtns = Array.from(root.querySelectorAll("[data-theme]"));
  const btnWire = root.querySelector('[data-action="wire"]');
  const btnStep = root.querySelector('[data-action="step"]');
  const form = root.querySelector('[data-k="form"]');
  const cmdInput = root.querySelector('[data-k="cmd"]');
  const logEl = root.querySelector('[data-k="log"]');
  const quickPills = Array.from(root.querySelectorAll("[data-cmd]"));

  let wasm = null;
  let appPtr = 0;
  let vw = 560;
  let vh = 340;
  let themeId = 0;
  let wireframe = false;
  let rpcSeq = 1;

  function syncThemeButtons() {
    if (wasm && appPtr) themeId = wasm.get_theme_id(appPtr);
    themeBtns.forEach((b) => b.classList.toggle("active", Number(b.dataset.theme) === themeId));
  }

  function present() {
    if (!wasm || !appPtr) return;
    if (canvas.width !== vw) canvas.width = vw;
    if (canvas.height !== vh) canvas.height = vh;
    const ptr = wasm.fb_ptr(appPtr) >>> 0;
    const rgbaBytes = new Uint8ClampedArray(wasm.memory.buffer, ptr, vw * vh * 4);
    ctx2d.putImageData(new ImageData(rgbaBytes, vw, vh), 0, 0);
    const nodes = wasm.get_node_count(appPtr);
    const touched = Number(wasm.get_pixels_touched(appPtr)).toLocaleString();
    const layoutMode = vw >= 450 ? "Row + Sidebar" : "Stacked Column (<450px)";
    metaEl.textContent = `Pure-Glorious WASM SDF · ${vw}×${vh} · ${nodes} Flexbox Nodes · ${layoutMode} · ${touched} px`;
    syncThemeButtons();
  }

  function runMcpJson(rawReqStr) {
    if (!wasm || !appPtr) return;
    let payload = rawReqStr.trim();
    if (!payload) return;
    // Allow friendly shorthand commands in addition to raw JSON-RPC 2.0
    if (!payload.startsWith("{")) {
      const parts = payload.split(/\s+/);
      const method = parts[0];
      const params = method === "set_theme" && parts[1] ? { theme: parts[1] } : {};
      payload = JSON.stringify({ jsonrpc: "2.0", id: rpcSeq++, method, params });
    }
    const bytes = enc.encode(payload);
    const p = wasm.__wasm_alloc(bytes.length, 16) >>> 0;
    new Uint8Array(wasm.memory.buffer, p, bytes.length).set(bytes);
    const outLen = wasm.mcp_call(appPtr, p, bytes.length);
    const outPtr = wasm.mcp_reply_ptr(appPtr) >>> 0;
    const replyRaw = dec.decode(new Uint8Array(wasm.memory.buffer, outPtr, outLen));
    wasm.__wasm_free(p);

    let pretty = replyRaw;
    try {
      pretty = JSON.stringify(JSON.parse(replyRaw), null, 2);
    } catch (_) {}
    logEl.textContent = `> ${payload}\n${pretty}`;
    present();
  }

  async function boot(source) {
    const nextWasm = await instantiateWasm(source);
    const nextPtr = nextWasm.init(vw, vh);
    nextWasm.set_theme(nextPtr, themeId);
    nextWasm.set_wireframe(nextPtr, wireframe ? 1 : 0);
    if (wasm && appPtr) {
      try { wasm.destroy(appPtr); } catch (_) {}
    }
    wasm = nextWasm;
    appPtr = nextPtr;
    present();
  }

  const initialSource = ctx.wasmBytes ?? ctx.wasmUrl ?? new URL("./app.wasm", import.meta.url);
  await boot(initialSource);
  // Seed MCP console with an initial live `inspect` call from WASM!
  runMcpJson('{"jsonrpc":"2.0","id":1,"method":"inspect","params":{}}');

  wSlider.addEventListener("input", () => {
    vw = Number(wSlider.value);
    wVal.textContent = String(vw);
    if (wasm && appPtr) {
      wasm.set_viewport(appPtr, vw, vh);
      present();
    }
  });
  hSlider.addEventListener("input", () => {
    vh = Number(hSlider.value);
    hVal.textContent = String(vh);
    if (wasm && appPtr) {
      wasm.set_viewport(appPtr, vw, vh);
      present();
    }
  });
  themeBtns.forEach((btn) => {
    btn.addEventListener("click", () => {
      themeId = Number(btn.dataset.theme);
      if (wasm && appPtr) {
        wasm.set_theme(appPtr, themeId);
        present();
      }
    });
  });
  btnWire.addEventListener("click", () => {
    wireframe = !wireframe;
    btnWire.classList.toggle("active", wireframe);
    btnWire.textContent = wireframe ? "Wireframe: ON" : "Wireframe: OFF";
    if (wasm && appPtr) {
      wasm.set_wireframe(appPtr, wireframe ? 1 : 0);
      present();
    }
  });
  btnStep.addEventListener("click", () => {
    if (wasm && appPtr) {
      wasm.step_tick(appPtr);
      present();
    }
  });
  quickPills.forEach((pill) => {
    pill.addEventListener("click", () => {
      cmdInput.value = pill.dataset.cmd;
      runMcpJson(pill.dataset.cmd);
    });
  });
  form.addEventListener("submit", (ev) => {
    ev.preventDefault();
    runMcpJson(cmdInput.value);
  });

  return {
    destroy() {
      if (wasm && appPtr) {
        try { wasm.destroy(appPtr); } catch (_) {}
      }
      wasm = null;
      appPtr = 0;
      container.innerHTML = "";
    },
    async onRecompile(wasmBytes, _wgslText) {
      if (wasmBytes) {
        await boot(wasmBytes);
      }
    },
  };
}
