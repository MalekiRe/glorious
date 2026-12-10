// Covey ECS Flagship 1: 10k-Entity Bullet-Hell Arena — Gallery View
// Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const CANVAS_W = 480;
const CANVAS_H = 320;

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
  const uid = `ca_${Math.random().toString(36).slice(2, 8)}`;
  container.innerHTML = "";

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
        gap: 0;
      }
      .${uid}-hud {
        display: grid;
        grid-template-columns: repeat(5, minmax(0, 1fr));
        gap: 8px;
        padding: 10px 14px;
        background: linear-gradient(180deg, #0d1424 0%, #090e1a 100%);
        border-bottom: 1px solid #1e293b;
      }
      .${uid}-stat {
        background: #0f172a;
        border: 1px solid #1e293b;
        border-radius: 8px;
        padding: 6px 10px;
        display: flex;
        flex-direction: column;
        gap: 2px;
      }
      .${uid}-stat-label {
        font-size: 10px;
        text-transform: uppercase;
        letter-spacing: 0.08em;
        color: #64748b;
      }
      .${uid}-stat-val {
        font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
        font-size: 15px;
        font-weight: 700;
        color: #38bdf8;
      }
      .${uid}-stage {
        position: relative;
        background: #050811;
        display: flex;
        justify-content: center;
        align-items: center;
        padding: 10px;
      }
      .${uid}-canvas {
        width: 100%;
        max-width: 820px;
        aspect-ratio: 3 / 2;
        image-rendering: pixelated;
        border-radius: 8px;
        border: 1px solid #1e293b;
        box-shadow: 0 0 36px rgba(56, 189, 248, 0.12);
        cursor: crosshair;
        touch-action: none;
      }
      .${uid}-hint {
        position: absolute;
        bottom: 18px;
        left: 20px;
        font-size: 11px;
        font-family: ui-monospace, monospace;
        color: rgba(226, 232, 240, 0.72);
        background: rgba(7, 11, 20, 0.72);
        padding: 4px 8px;
        border-radius: 6px;
        border: 1px solid rgba(56, 189, 248, 0.25);
        pointer-events: none;
      }
      .${uid}-bar {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
        padding: 10px 14px;
        background: #0b1120;
        border-top: 1px solid #1e293b;
      }
      .${uid}-group {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        gap: 6px;
      }
      .${uid}-btn {
        background: #131c31;
        color: #cbd5e1;
        border: 1px solid #334155;
        border-radius: 7px;
        padding: 6px 11px;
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
        box-shadow: 0 0 12px rgba(56, 189, 248, 0.35);
      }
      .${uid}-btn.accent {
        border-color: #f472b6;
        color: #fbcfe8;
      }
      .${uid}-btn.accent:hover {
        background: #be185d;
        color: #fff;
      }
    </style>
    <div class="${uid}-hud">
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Active Entities</span>
        <span class="${uid}-stat-val" data-k="entities">0</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Score</span>
        <span class="${uid}-stat-val" data-k="score" style="color:#f472b6">0</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Wave / Kills</span>
        <span class="${uid}-stat-val" data-k="wave" style="color:#fbbf24">W1 · 0</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Frame Rate</span>
        <span class="${uid}-stat-val" data-k="fps" style="color:#34d399">60 FPS</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">ECS Tick</span>
        <span class="${uid}-stat-val" data-k="tick" style="color:#a78bfa">0 µs</span>
      </div>
    </div>
    <div class="${uid}-stage">
      <canvas class="${uid}-canvas" width="${CANVAS_W}" height="${CANVAS_H}"></canvas>
      <div class="${uid}-hint">Move: Mouse or WASD/Arrows · Space: Fire · N: Nova Shockwave</div>
    </div>
    <div class="${uid}-bar">
      <div class="${uid}-group">
        <span style="font-size:11px;color:#94a3b8;margin-right:4px">Stress Target:</span>
        <button class="${uid}-btn" data-tier="1000">1k Entities</button>
        <button class="${uid}-btn active" data-tier="5000">5k Entities</button>
        <button class="${uid}-btn" data-tier="10000">10k Entities</button>
      </div>
      <div class="${uid}-group">
        <button class="${uid}-btn active" data-action="autofire">Auto-Fire: ON</button>
        <button class="${uid}-btn accent" data-action="nova">Nova Burst</button>
        <button class="${uid}-btn" data-action="reset">Reset</button>
      </div>
    </div>
  `;
  container.appendChild(root);

  const canvas = root.querySelector("canvas");
  const ctx2d = canvas.getContext("2d", { alpha: false });
  const elEntities = root.querySelector('[data-k="entities"]');
  const elScore = root.querySelector('[data-k="score"]');
  const elWave = root.querySelector('[data-k="wave"]');
  const elFps = root.querySelector('[data-k="fps"]');
  const elTick = root.querySelector('[data-k="tick"]');
  const tierButtons = Array.from(root.querySelectorAll("[data-tier]"));
  const btnAutoFire = root.querySelector('[data-action="autofire"]');
  const btnNova = root.querySelector('[data-action="nova"]');
  const btnReset = root.querySelector('[data-action="reset"]');

  let wasm = null;
  let worldPtr = 0;
  let targetEntities = 5000;
  let autoFire = true;
  let mouseX = CANVAS_W * 0.5;
  let mouseY = CANVAS_H * 0.78;
  let mouseActive = false;
  let keysMask = 0;
  let rafId = 0;
  let destroyed = false;

  async function boot(source) {
    const nextWasm = await instantiateWasm(source);
    const nextPtr = nextWasm.init(CANVAS_W, CANVAS_H);
    nextWasm.set_target_entities(nextPtr, targetEntities);
    if (wasm && worldPtr) {
      try { wasm.destroy(worldPtr); } catch (_) {}
    }
    wasm = nextWasm;
    worldPtr = nextPtr;
  }

  const initialSource = ctx.wasmBytes ?? ctx.wasmUrl ?? new URL("./app.wasm", import.meta.url);
  await boot(initialSource);

  // Input handlers
  function updatePointer(ev) {
    const rect = canvas.getBoundingClientRect();
    mouseX = ((ev.clientX - rect.left) / rect.width) * CANVAS_W;
    mouseY = ((ev.clientY - rect.top) / rect.height) * CANVAS_H;
    mouseActive = true;
  }
  function onPointerLeave() { mouseActive = false; }
  function onPointerDown(ev) {
    updatePointer(ev);
    keysMask |= 16;
  }
  function onPointerUp() {
    keysMask &= ~16;
  }
  function keyBit(code) {
    if (code === "KeyW" || code === "ArrowUp") return 1;
    if (code === "KeyS" || code === "ArrowDown") return 2;
    if (code === "KeyA" || code === "ArrowLeft") return 4;
    if (code === "KeyD" || code === "ArrowRight") return 8;
    if (code === "Space") return 16;
    return 0;
  }
  function onKeyDown(ev) {
    if (ev.target && (ev.target.tagName === "INPUT" || ev.target.tagName === "TEXTAREA")) return;
    if (ev.code === "KeyN" && wasm && worldPtr) {
      wasm.trigger_nova(worldPtr);
      return;
    }
    const bit = keyBit(ev.code);
    if (bit) {
      keysMask |= bit;
      if (ev.code.startsWith("Arrow") || ev.code === "Space") ev.preventDefault();
    }
  }
  function onKeyUp(ev) {
    const bit = keyBit(ev.code);
    if (bit) keysMask &= ~bit;
  }

  canvas.addEventListener("pointermove", updatePointer);
  canvas.addEventListener("pointerleave", onPointerLeave);
  canvas.addEventListener("pointerdown", onPointerDown);
  window.addEventListener("pointerup", onPointerUp);
  window.addEventListener("keydown", onKeyDown);
  window.addEventListener("keyup", onKeyUp);

  tierButtons.forEach((btn) => {
    btn.addEventListener("click", () => {
      targetEntities = Number(btn.dataset.tier);
      tierButtons.forEach((b) => b.classList.toggle("active", b === btn));
      if (wasm && worldPtr) wasm.set_target_entities(worldPtr, targetEntities);
    });
  });

  btnAutoFire.addEventListener("click", () => {
    autoFire = !autoFire;
    btnAutoFire.classList.toggle("active", autoFire);
    btnAutoFire.textContent = autoFire ? "Auto-Fire: ON" : "Auto-Fire: OFF";
  });

  btnNova.addEventListener("click", () => {
    if (wasm && worldPtr) wasm.trigger_nova(worldPtr);
  });

  btnReset.addEventListener("click", () => {
    if (wasm && worldPtr) {
      wasm.reset(worldPtr);
      wasm.set_target_entities(worldPtr, targetEntities);
    }
  });

  let lastTs = performance.now();
  let fpsSmooth = 60;
  let tickSmoothUs = 0;
  let hudAccum = 0;

  function frame(now) {
    if (destroyed) return;
    const rawDt = Math.min(0.05, Math.max(0.001, (now - lastTs) / 1000));
    lastTs = now;
    fpsSmooth = fpsSmooth * 0.9 + (1 / rawDt) * 0.1;

    if (wasm && worldPtr) {
      wasm.set_input(worldPtr, mouseX, mouseY, mouseActive ? 1 : 0, keysMask, autoFire ? 1 : 0);
      const t0 = performance.now();
      const active = wasm.step(worldPtr, rawDt);
      const tickUs = (performance.now() - t0) * 1000;
      tickSmoothUs = tickSmoothUs === 0 ? tickUs : tickSmoothUs * 0.88 + tickUs * 0.12;

      const ptr = wasm.fb_ptr(worldPtr) >>> 0;
      const rgbaBytes = new Uint8ClampedArray(wasm.memory.buffer, ptr, CANVAS_W * CANVAS_H * 4);
      const img = new ImageData(rgbaBytes, CANVAS_W, CANVAS_H);
      ctx2d.putImageData(img, 0, 0);

      hudAccum += rawDt;
      if (hudAccum >= 0.08) {
        hudAccum = 0;
        elEntities.textContent = active.toLocaleString();
        elScore.textContent = Number(wasm.get_score(worldPtr)).toLocaleString();
        elWave.textContent = `W${wasm.get_wave(worldPtr)} · ${wasm.get_kills(worldPtr)}`;
        elFps.textContent = `${Math.round(fpsSmooth)} FPS`;
        elTick.textContent = `${Math.round(tickSmoothUs).toLocaleString()} µs`;
      }
    }
    rafId = requestAnimationFrame(frame);
  }

  rafId = requestAnimationFrame(frame);

  return {
    destroy() {
      destroyed = true;
      cancelAnimationFrame(rafId);
      canvas.removeEventListener("pointermove", updatePointer);
      canvas.removeEventListener("pointerleave", onPointerLeave);
      canvas.removeEventListener("pointerdown", onPointerDown);
      window.removeEventListener("pointerup", onPointerUp);
      window.removeEventListener("keydown", onKeyDown);
      window.removeEventListener("keyup", onKeyUp);
      if (wasm && worldPtr) {
        try { wasm.destroy(worldPtr); } catch (_) {}
      }
      wasm = null;
      worldPtr = 0;
      container.innerHTML = "";
    },
    async onRecompile(wasmBytes, _wgslText) {
      if (wasmBytes) {
        await boot(wasmBytes);
      }
    },
  };
}
