// Glorious Flagship: Procedural fBm Terrain & Particle Hydraulic Erosion
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

async function instantiateWasm(bytesOrUrl) {
  let bytes;
  if (bytesOrUrl instanceof Uint8Array) {
    bytes = bytesOrUrl;
  } else if (bytesOrUrl instanceof ArrayBuffer) {
    bytes = new Uint8Array(bytesOrUrl);
  } else {
    const resp = await fetch(bytesOrUrl);
    if (!resp.ok) throw new Error(`Failed to fetch WASM (${resp.status})`);
    bytes = new Uint8Array(await resp.arrayBuffer());
  }
  const { instance } = await WebAssembly.instantiate(bytes, {});
  return instance.exports;
}

export async function mount(container, ctx = {}) {
  const wasmSource = ctx?.wasmBytes || ctx?.wasmUrl || new URL('./app.wasm', import.meta.url);
  let wasm = await instantiateWasm(wasmSource);

  const RENDER_W = 560;
  const RENDER_H = 400;

  const state = {
    seed: 42,
    octaves: 6,
    scale: 3.2,
    waterLevel: 0.28,
    yaw: 0.74,
    pitch: 0.72,
    mode: 0, // 0=Biome, 1=Contours, 2=Wireframe
    autoOrbit: false,
    pendingDroplets: 0,
    lastRenderMs: 0,
    dirty: true,
  };

  let rafId = 0;
  let destroyed = false;
  let dragging = false;
  let dragLastX = 0;
  let dragLastY = 0;

  wasm.generate(state.seed, state.octaves, state.scale);
  wasm.set_render_mode(state.mode);

  container.innerHTML = `
    <style>
      .gl-terr-root {
        font-family: 'Inter', system-ui, -apple-system, sans-serif;
        color: #e2e8f0;
        background: radial-gradient(circle at 30% 0%, #102636 0%, #070c16 68%);
        border: 1px solid rgba(52, 211, 153, 0.24);
        border-radius: 14px;
        padding: 18px;
        box-shadow: 0 18px 48px rgba(0, 0, 0, 0.5);
        user-select: none;
        box-sizing: border-box;
      }
      .gl-terr-root * { box-sizing: border-box; }
      .gl-terr-header {
        display: flex;
        flex-wrap: wrap;
        justify-content: space-between;
        align-items: center;
        gap: 12px;
        margin-bottom: 12px;
      }
      .gl-terr-header h2 {
        margin: 0;
        font-size: 1.15rem;
        font-weight: 700;
        color: #f0fdf4;
      }
      .gl-terr-header small {
        display: block;
        margin-top: 2px;
        font-size: 0.78rem;
        color: #6ee7b7;
      }
      .gl-terr-actions {
        display: flex;
        flex-wrap: wrap;
        gap: 8px;
      }
      .gl-terr-btn {
        background: rgba(30, 41, 59, 0.9);
        color: #e2e8f0;
        border: 1px solid rgba(148, 163, 184, 0.28);
        border-radius: 8px;
        padding: 7px 12px;
        font-size: 0.79rem;
        font-weight: 600;
        cursor: pointer;
        transition: all 0.14s ease;
      }
      .gl-terr-btn:hover { border-color: #34d399; color: #fff; }
      .gl-terr-btn.rain {
        background: linear-gradient(135deg, #0ea5e9, #10b981);
        border-color: #38bdf8;
        color: #031520;
        box-shadow: 0 0 16px rgba(14, 165, 233, 0.35);
      }
      .gl-terr-btn.rain:hover {
        filter: brightness(1.08);
        box-shadow: 0 0 22px rgba(52, 211, 153, 0.5);
      }
      .gl-terr-btn.active {
        background: rgba(52, 211, 153, 0.2);
        border-color: #34d399;
        color: #6ee7b7;
      }
      .gl-terr-telemetry {
        display: flex;
        flex-wrap: wrap;
        gap: 8px;
        margin-bottom: 12px;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        font-size: 0.73rem;
      }
      .gl-terr-pill {
        background: rgba(15, 23, 42, 0.85);
        border: 1px solid rgba(52, 211, 153, 0.2);
        border-radius: 999px;
        padding: 4px 10px;
        color: #94a3b8;
      }
      .gl-terr-pill b { color: #38bdf8; }
      .gl-terr-pill.emerald b { color: #34d399; }
      .gl-terr-stage {
        display: grid;
        grid-template-columns: 1.85fr 1fr;
        gap: 14px;
      }
      @media (max-width: 820px) {
        .gl-terr-stage { grid-template-columns: 1fr; }
      }
      .gl-terr-viewport {
        position: relative;
        background: #070d1a;
        border: 1px solid rgba(56, 189, 248, 0.26);
        border-radius: 12px;
        overflow: hidden;
        aspect-ratio: 560 / 400;
      }
      .gl-terr-viewport canvas {
        width: 100%;
        height: 100%;
        display: block;
        cursor: grab;
        touch-action: none;
        image-rendering: auto;
      }
      .gl-terr-viewport canvas:active { cursor: grabbing; }
      .gl-terr-hint {
        position: absolute;
        bottom: 8px;
        left: 10px;
        font-size: 0.7rem;
        color: rgba(148, 163, 184, 0.9);
        background: rgba(5, 10, 20, 0.76);
        padding: 3px 8px;
        border-radius: 6px;
        pointer-events: none;
      }
      .gl-terr-eroding {
        position: absolute;
        top: 10px;
        right: 10px;
        font-size: 0.72rem;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        color: #38bdf8;
        background: rgba(5, 10, 20, 0.82);
        border: 1px solid rgba(56, 189, 248, 0.4);
        padding: 4px 9px;
        border-radius: 999px;
        display: none;
      }
      .gl-terr-panel {
        display: flex;
        flex-direction: column;
        gap: 12px;
        background: rgba(15, 23, 42, 0.65);
        border: 1px solid rgba(148, 163, 184, 0.18);
        border-radius: 12px;
        padding: 13px;
      }
      .gl-terr-sec-title {
        font-size: 0.72rem;
        text-transform: uppercase;
        letter-spacing: 0.08em;
        color: #94a3b8;
        font-weight: 700;
        margin-bottom: 6px;
      }
      .gl-terr-modes {
        display: grid;
        grid-template-columns: repeat(3, 1fr);
        gap: 6px;
      }
      .gl-terr-mode {
        background: rgba(15, 23, 42, 0.9);
        border: 1px solid rgba(148, 163, 184, 0.22);
        border-radius: 7px;
        padding: 7px 6px;
        color: #cbd5e1;
        font-size: 0.74rem;
        font-weight: 600;
        cursor: pointer;
        text-align: center;
      }
      .gl-terr-mode:hover { border-color: #38bdf8; color: #fff; }
      .gl-terr-mode.active {
        background: rgba(14, 165, 233, 0.22);
        border-color: #38bdf8;
        color: #38bdf8;
      }
      .gl-terr-slider {
        display: flex;
        flex-direction: column;
        gap: 4px;
      }
      .gl-terr-slider-head {
        display: flex;
        justify-content: space-between;
        font-size: 0.75rem;
        color: #cbd5e1;
      }
      .gl-terr-slider-head output {
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        color: #34d399;
      }
      .gl-terr-slider input[type="range"] {
        width: 100%;
        accent-color: #34d399;
        cursor: pointer;
      }
      .gl-terr-row-btns {
        display: grid;
        grid-template-columns: 1fr 1fr;
        gap: 7px;
      }
    </style>

    <div class="gl-terr-root">
      <div class="gl-terr-header">
        <div>
          <h2>Procedural fBm Terrain &amp; Hydraulic Erosion</h2>
          <small>128×128 Ridged fBm + Particle Erosion + 3D Isometric WASM Software Rasterizer</small>
        </div>
        <div class="gl-terr-actions">
          <button class="gl-terr-btn rain" data-act="rain5k">Drop 5,000 Raindrops</button>
          <button class="gl-terr-btn" data-act="rain20k">+20k Heavy Storm</button>
          <button class="gl-terr-btn" data-act="seed">New Seed</button>
          <button class="gl-terr-btn" data-act="orbit">Auto-Orbit</button>
        </div>
      </div>

      <div class="gl-terr-telemetry">
        <div class="gl-terr-pill">Seed: <b data-stat="seed">42</b></div>
        <div class="gl-terr-pill emerald">Raindrops: <b data-stat="drops">0</b></div>
        <div class="gl-terr-pill">Sediment Carved: <b data-stat="eroded">0.00</b></div>
        <div class="gl-terr-pill">Mean Elev: <b data-stat="avg">0.000</b></div>
        <div class="gl-terr-pill">Iso Render: <b data-stat="ms">0.0 ms</b></div>
        <div class="gl-terr-pill emerald">WASM Imports: <b>0</b></div>
      </div>

      <div class="gl-terr-stage">
        <div class="gl-terr-viewport">
          <canvas data-canvas width="${RENDER_W}" height="${RENDER_H}"></canvas>
          <div class="gl-terr-eroding" data-eroding>Carving valleys...</div>
          <div class="gl-terr-hint">Drag to orbit 3D terrain · Watch river valleys carve live!</div>
        </div>

        <div class="gl-terr-panel">
          <div>
            <div class="gl-terr-sec-title">Shading Mode</div>
            <div class="gl-terr-modes">
              <button class="gl-terr-mode active" data-mode="0">Biome</button>
              <button class="gl-terr-mode" data-mode="1">Contours</button>
              <button class="gl-terr-mode" data-mode="2">Wireframe</button>
            </div>
          </div>

          <label class="gl-terr-slider">
            <div class="gl-terr-slider-head"><span>Water Level</span><output data-out="water">0.28</output></div>
            <input type="range" data-ctrl="water" min="0.00" max="0.72" step="0.01" value="0.28" />
          </label>

          <label class="gl-terr-slider">
            <div class="gl-terr-slider-head"><span>fBm Octaves</span><output data-out="octaves">6</output></div>
            <input type="range" data-ctrl="octaves" min="1" max="8" step="1" value="6" />
          </label>

          <label class="gl-terr-slider">
            <div class="gl-terr-slider-head"><span>Noise Scale</span><output data-out="scale">3.2</output></div>
            <input type="range" data-ctrl="scale" min="1.5" max="6.5" step="0.1" value="3.2" />
          </label>

          <div class="gl-terr-row-btns">
            <button class="gl-terr-btn" data-act="reset-cam">Reset View</button>
            <button class="gl-terr-btn" data-act="reset-erosion">Clear Erosion</button>
          </div>
        </div>
      </div>
    </div>
  `;

  const canvas = container.querySelector('[data-canvas]');
  const ctx2d = canvas.getContext('2d');
  const erodingBadge = container.querySelector('[data-eroding]');
  const statSeed = container.querySelector('[data-stat="seed"]');
  const statDrops = container.querySelector('[data-stat="drops"]');
  const statEroded = container.querySelector('[data-stat="eroded"]');
  const statAvg = container.querySelector('[data-stat="avg"]');
  const statMs = container.querySelector('[data-stat="ms"]');
  const btnOrbit = container.querySelector('[data-act="orbit"]');

  const outWater = container.querySelector('[data-out="water"]');
  const outOct = container.querySelector('[data-out="octaves"]');
  const outScale = container.querySelector('[data-out="scale"]');

  function updateTelemetry() {
    if (!wasm) return;
    statSeed.textContent = String(state.seed);
    statDrops.textContent = wasm.get_droplet_count().toLocaleString();
    statEroded.textContent = wasm.get_erosion_total().toFixed(1);
    statAvg.textContent = wasm.get_avg_height().toFixed(3);
    statMs.textContent = `${state.lastRenderMs.toFixed(1)} ms`;
  }

  function renderTerrain() {
    if (!wasm || destroyed) return;
    const t0 = performance.now();
    const fbPtr = wasm.render_iso(RENDER_W, RENDER_H, state.yaw, state.pitch, state.waterLevel) >>> 0;
    state.lastRenderMs = performance.now() - t0;

    // Copy WASM RGBA8 pixels into ImageData (creates view over current memory buffer safely)
    const pixels = new Uint8ClampedArray(wasm.memory.buffer, fbPtr, RENDER_W * RENDER_H * 4);
    const img = new ImageData(new Uint8ClampedArray(pixels), RENDER_W, RENDER_H);
    ctx2d.putImageData(img, 0, 0);
    state.dirty = false;
    updateTelemetry();
  }

  // Controls
  container.querySelector('[data-act="rain5k"]').addEventListener('click', () => {
    state.pendingDroplets += 5000;
  });

  container.querySelector('[data-act="rain20k"]').addEventListener('click', () => {
    state.pendingDroplets += 20000;
  });

  container.querySelector('[data-act="seed"]').addEventListener('click', () => {
    state.pendingDroplets = 0;
    state.seed = Math.floor(Math.random() * 99999) + 1;
    wasm.generate(state.seed, state.octaves, state.scale);
    state.dirty = true;
  });

  container.querySelector('[data-act="reset-erosion"]').addEventListener('click', () => {
    state.pendingDroplets = 0;
    wasm.generate(state.seed, state.octaves, state.scale);
    state.dirty = true;
  });

  container.querySelector('[data-act="reset-cam"]').addEventListener('click', () => {
    state.yaw = 0.74;
    state.pitch = 0.72;
    state.dirty = true;
  });

  btnOrbit.addEventListener('click', () => {
    state.autoOrbit = !state.autoOrbit;
    btnOrbit.classList.toggle('active', state.autoOrbit);
  });

  for (const b of container.querySelectorAll('[data-mode]')) {
    b.addEventListener('click', () => {
      state.mode = parseInt(b.dataset.mode, 10);
      wasm.set_render_mode(state.mode);
      for (const m of container.querySelectorAll('[data-mode]')) {
        m.classList.toggle('active', parseInt(m.dataset.mode, 10) === state.mode);
      }
      state.dirty = true;
    });
  }

  container.querySelector('[data-ctrl="water"]').addEventListener('input', (ev) => {
    state.waterLevel = parseFloat(ev.target.value);
    outWater.textContent = state.waterLevel.toFixed(2);
    state.dirty = true;
  });

  container.querySelector('[data-ctrl="octaves"]').addEventListener('input', (ev) => {
    state.octaves = parseInt(ev.target.value, 10);
    outOct.textContent = String(state.octaves);
    state.pendingDroplets = 0;
    wasm.generate(state.seed, state.octaves, state.scale);
    state.dirty = true;
  });

  container.querySelector('[data-ctrl="scale"]').addEventListener('input', (ev) => {
    state.scale = parseFloat(ev.target.value);
    outScale.textContent = state.scale.toFixed(1);
    state.pendingDroplets = 0;
    wasm.generate(state.seed, state.octaves, state.scale);
    state.dirty = true;
  });

  // Mouse / touch drag orbit rotation
  canvas.addEventListener('pointerdown', (ev) => {
    ev.preventDefault();
    dragging = true;
    dragLastX = ev.clientX;
    dragLastY = ev.clientY;
    canvas.setPointerCapture(ev.pointerId);
  });
  canvas.addEventListener('pointermove', (ev) => {
    if (!dragging) return;
    const dx = ev.clientX - dragLastX;
    const dy = ev.clientY - dragLastY;
    dragLastX = ev.clientX;
    dragLastY = ev.clientY;
    state.yaw += dx * 0.0085;
    state.pitch = Math.max(0.32, Math.min(1.26, state.pitch + dy * 0.0065));
    state.dirty = true;
  });
  const endDrag = () => { dragging = false; };
  canvas.addEventListener('pointerup', endDrag);
  canvas.addEventListener('pointercancel', endDrag);

  renderTerrain();

  function tick() {
    if (destroyed) return;
    rafId = requestAnimationFrame(tick);

    if (state.pendingDroplets > 0 && wasm) {
      const batch = Math.min(500, state.pendingDroplets);
      wasm.erode_droplets(batch);
      state.pendingDroplets -= batch;
      erodingBadge.style.display = state.pendingDroplets > 0 ? 'block' : 'none';
      erodingBadge.textContent = `Carving valleys... (${state.pendingDroplets.toLocaleString()} left)`;
      state.dirty = true;
    } else {
      erodingBadge.style.display = 'none';
    }

    if (state.autoOrbit && !dragging) {
      state.yaw += 0.012;
      state.dirty = true;
    }

    if (state.dirty) {
      renderTerrain();
    }
  }
  rafId = requestAnimationFrame(tick);

  return {
    async onRecompile(wasmBytes, _wgslText) {
      if (!wasmBytes) return;
      wasm = await instantiateWasm(wasmBytes);
      wasm.generate(state.seed, state.octaves, state.scale);
      wasm.set_render_mode(state.mode);
      state.dirty = true;
      renderTerrain();
    },
    destroy() {
      destroyed = true;
      if (rafId) cancelAnimationFrame(rafId);
      container.innerHTML = '';
    },
  };
}
