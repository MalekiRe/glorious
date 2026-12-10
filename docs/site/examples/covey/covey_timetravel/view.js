// Covey ECS Flagship 2: Time-Travel & Speculative Timeline Forking Arena — Gallery View
// Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const CANVAS_W = 520;
const CANVAS_H = 340;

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
  const uid = `ctt_${Math.random().toString(36).slice(2, 8)}`;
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
      }
      .${uid}-hud {
        display: grid;
        grid-template-columns: repeat(4, minmax(0, 1fr));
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
        font-size: 14px;
        font-weight: 700;
        color: #38bdf8;
      }
      .${uid}-stage {
        position: relative;
        background: #060913;
        display: flex;
        flex-direction: column;
        align-items: center;
        padding: 10px 14px 6px;
        gap: 8px;
      }
      .${uid}-canvas {
        width: 100%;
        max-width: 820px;
        aspect-ratio: 520 / 340;
        border-radius: 8px;
        border: 1px solid #1e293b;
        box-shadow: 0 0 36px rgba(244, 114, 182, 0.12);
      }
      .${uid}-legend {
        display: flex;
        flex-wrap: wrap;
        gap: 14px;
        font-size: 11px;
        color: #94a3b8;
      }
      .${uid}-dot {
        display: inline-block;
        width: 9px;
        height: 9px;
        border-radius: 999px;
        margin-right: 5px;
        vertical-align: middle;
      }
      .${uid}-scrubber-box {
        padding: 10px 14px;
        background: #0b1120;
        border-top: 1px solid #1e293b;
        display: flex;
        flex-direction: column;
        gap: 6px;
      }
      .${uid}-track-wrap {
        position: relative;
        display: flex;
        align-items: center;
        height: 26px;
      }
      .${uid}-slider {
        width: 100%;
        accent-color: #38bdf8;
        cursor: pointer;
        z-index: 2;
      }
      .${uid}-fork-pin {
        position: absolute;
        top: 0;
        bottom: 0;
        width: 3px;
        background: #f43fb9;
        box-shadow: 0 0 10px #f43fb9;
        border-radius: 2px;
        pointer-events: none;
        z-index: 1;
        display: none;
      }
      .${uid}-controls {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
        padding: 10px 14px;
        background: #090f1d;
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
        background: #0284c7;
        border-color: #38bdf8;
        color: #fff;
      }
      .${uid}-btn.fork {
        background: linear-gradient(135deg, #db2777 0%, #9333ea 100%);
        border-color: #f472b6;
        color: #fff;
        box-shadow: 0 0 14px rgba(244, 63, 185, 0.35);
      }
      .${uid}-btn.fork:hover {
        filter: brightness(1.12);
      }
      .${uid}-select {
        background: #131c31;
        color: #e2e8f0;
        border: 1px solid #334155;
        border-radius: 7px;
        padding: 6px 8px;
        font-size: 12px;
      }
    </style>
    <div class="${uid}-hud">
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Timeline Frame</span>
        <span class="${uid}-stat-val" data-k="frame">0 / 300</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Fork Point</span>
        <span class="${uid}-stat-val" data-k="fork" style="color:#f472b6">Frame 45</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Mean Divergence</span>
        <span class="${uid}-stat-val" data-k="mdiv" style="color:#c084fc">0.0 px</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Max Divergence</span>
        <span class="${uid}-stat-val" data-k="xdiv" style="color:#fbbf24">0.0 px</span>
      </div>
    </div>
    <div class="${uid}-stage">
      <canvas class="${uid}-canvas" width="${CANVAS_W}" height="${CANVAS_H}"></canvas>
      <div class="${uid}-legend">
        <span><i class="${uid}-dot" style="background:#38e8ff"></i>Original World (Deterministic Ring Buffer)</span>
        <span><i class="${uid}-dot" style="background:#f43fb9"></i>Speculative Forked World</span>
        <span><i class="${uid}-dot" style="background:#fbbf24"></i>Rogue Comet Perturbation</span>
        <span><i class="${uid}-dot" style="background:#a78bfa"></i>Δ Trajectory Vector</span>
      </div>
    </div>
    <div class="${uid}-scrubber-box">
      <div style="display:flex;justify-content:space-between;font-size:11px;color:#94a3b8;font-family:ui-monospace,monospace;">
        <span>Frame 0 (t=0.00s)</span>
        <span data-k="scrub-hint">Drag scrubber to rewind 300-frame snapshot buffer</span>
        <span>Frame 300 (t=5.00s)</span>
      </div>
      <div class="${uid}-track-wrap">
        <div class="${uid}-fork-pin" data-k="pin"></div>
        <input class="${uid}-slider" type="range" min="0" max="300" value="45" />
      </div>
    </div>
    <div class="${uid}-controls">
      <div class="${uid}-group">
        <button class="${uid}-btn active" data-action="play">Pause</button>
        <button class="${uid}-btn" data-action="prev">-1f</button>
        <button class="${uid}-btn" data-action="next">+1f</button>
        <button class="${uid}-btn" data-action="reset">Rewind 0</button>
      </div>
      <div class="${uid}-group">
        <select class="${uid}-select" data-k="mode">
          <option value="0">Fork Tweak: Spawn Rogue Comet</option>
          <option value="1">Fork Tweak: Radial Impulse Shock</option>
          <option value="2">Fork Tweak: Gravity Surge (+85%)</option>
        </select>
        <button class="${uid}-btn fork" data-action="fork">Fork Timeline Here!</button>
        <button class="${uid}-btn" data-action="clearfork">Clear Fork</button>
      </div>
    </div>
  `;
  container.appendChild(root);

  const canvas = root.querySelector("canvas");
  const ctx2d = canvas.getContext("2d", { alpha: false });
  const slider = root.querySelector(`.${uid}-slider`);
  const pin = root.querySelector('[data-k="pin"]');
  const modeSel = root.querySelector('[data-k="mode"]');
  const elFrame = root.querySelector('[data-k="frame"]');
  const elFork = root.querySelector('[data-k="fork"]');
  const elMdiv = root.querySelector('[data-k="mdiv"]');
  const elXdiv = root.querySelector('[data-k="xdiv"]');
  const btnPlay = root.querySelector('[data-action="play"]');
  const btnPrev = root.querySelector('[data-action="prev"]');
  const btnNext = root.querySelector('[data-action="next"]');
  const btnReset = root.querySelector('[data-action="reset"]');
  const btnFork = root.querySelector('[data-action="fork"]');
  const btnClearFork = root.querySelector('[data-action="clearfork"]');

  let wasm = null;
  let appPtr = 0;
  let playing = true;
  let rafId = 0;
  let destroyed = false;
  let maxFrames = 300;
  let stepAccum = 0;

  function present() {
    if (!wasm || !appPtr) return;
    const ptr = wasm.fb_ptr(appPtr) >>> 0;
    const rgbaBytes = new Uint8ClampedArray(wasm.memory.buffer, ptr, CANVAS_W * CANVAS_H * 4);
    ctx2d.putImageData(new ImageData(rgbaBytes, CANVAS_W, CANVAS_H), 0, 0);

    const cur = wasm.get_frame(appPtr);
    const ff = wasm.get_fork_frame(appPtr);
    slider.value = String(cur);
    elFrame.textContent = `${cur} / ${maxFrames}`;
    if (ff >= 0) {
      elFork.textContent = `Frame ${ff}`;
      pin.style.display = "block";
      pin.style.left = `${(ff / maxFrames) * 100}%`;
    } else {
      elFork.textContent = "None";
      pin.style.display = "none";
    }
    elMdiv.textContent = `${wasm.get_mean_divergence(appPtr).toFixed(1)} px`;
    elXdiv.textContent = `${wasm.get_max_divergence(appPtr).toFixed(1)} px`;
  }

  async function boot(source) {
    const nextWasm = await instantiateWasm(source);
    const nextPtr = nextWasm.init(CANVAS_W, CANVAS_H);
    if (wasm && appPtr) {
      try { wasm.destroy(appPtr); } catch (_) {}
    }
    wasm = nextWasm;
    appPtr = nextPtr;
    maxFrames = wasm.get_max_frames ? wasm.get_max_frames() : 300;
    slider.max = String(maxFrames);
    present();
  }

  const initialSource = ctx.wasmBytes ?? ctx.wasmUrl ?? new URL("./app.wasm", import.meta.url);
  await boot(initialSource);

  function setPlaying(p) {
    playing = p;
    btnPlay.textContent = playing ? "Pause" : "Play";
    btnPlay.classList.toggle("active", playing);
  }

  btnPlay.addEventListener("click", () => setPlaying(!playing));
  btnPrev.addEventListener("click", () => {
    setPlaying(false);
    if (wasm && appPtr) {
      const f = Math.max(0, wasm.get_frame(appPtr) - 1);
      wasm.scrub(appPtr, f);
      present();
    }
  });
  btnNext.addEventListener("click", () => {
    setPlaying(false);
    if (wasm && appPtr) {
      wasm.step_forward(appPtr);
      present();
    }
  });
  btnReset.addEventListener("click", () => {
    if (wasm && appPtr) {
      wasm.scrub(appPtr, 0);
      present();
    }
  });
  slider.addEventListener("input", () => {
    setPlaying(false);
    if (wasm && appPtr) {
      wasm.scrub(appPtr, Number(slider.value));
      present();
    }
  });
  btnFork.addEventListener("click", () => {
    if (wasm && appPtr) {
      wasm.fork_here(appPtr, Number(modeSel.value));
      setPlaying(true);
      present();
    }
  });
  btnClearFork.addEventListener("click", () => {
    if (wasm && appPtr) {
      wasm.clear_fork(appPtr);
      present();
    }
  });

  let lastTs = performance.now();
  function frame(now) {
    if (destroyed) return;
    const dt = Math.min(0.05, Math.max(0.001, (now - lastTs) / 1000));
    lastTs = now;
    if (playing && wasm && appPtr) {
      stepAccum += dt;
      // 45 simulation frames per second feels dramatic and easy to follow visually
      if (stepAccum >= 1 / 45) {
        stepAccum = 0;
        wasm.step_forward(appPtr);
        present();
      }
    }
    rafId = requestAnimationFrame(frame);
  }
  rafId = requestAnimationFrame(frame);

  return {
    destroy() {
      destroyed = true;
      cancelAnimationFrame(rafId);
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
