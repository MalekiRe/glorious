// Glorious Flagship: Feynman-100 Symbolic Regression Live Lab
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const PRESETS = [
  { id: 0, label: 'Chirp Wave', hint: 'sin(x²) + 0.3x' },
  { id: 1, label: 'Gaussian Bell', hint: 'exp(-x²)' },
  { id: 2, label: 'Damped Oscillator', hint: 'exp(-0.3x)·cos(2.5x)' },
  { id: 3, label: 'Lorentzian Peak', hint: '1 / (1 + x²)' },
  { id: 4, label: 'Double-Well Potential', hint: '0.15(x² - 3)² - 0.65' },
];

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

  const decoder = new TextDecoder('utf-8');
  const N_PTS = wasm.get_num_points();

  const state = {
    preset: 0,
    isCustom: false,
    running: true,
    gensPerFrame: 1,
    popSize: 1024,
    seed: 1,
    history: [], // { gen, mse }
    yMin: -2.4,
    yMax: 2.4,
    customBackup: null,
  };

  let rafId = 0;
  let destroyed = false;
  let drawing = false;
  let lastDrawIdx = -1;
  let lastDrawY = 0;

  wasm.set_target(state.preset);

  container.innerHTML = `
    <style>
      .gl-feyn-root {
        font-family: 'Inter', system-ui, -apple-system, sans-serif;
        color: #e2e8f0;
        background: radial-gradient(circle at 80% 0%, #1a1638 0%, #090d16 65%);
        border: 1px solid rgba(129, 140, 248, 0.25);
        border-radius: 14px;
        padding: 18px;
        box-shadow: 0 18px 48px rgba(0, 0, 0, 0.5);
        box-sizing: border-box;
      }
      .gl-feyn-root * { box-sizing: border-box; }
      .gl-feyn-header {
        display: flex;
        flex-wrap: wrap;
        justify-content: space-between;
        align-items: center;
        gap: 12px;
        margin-bottom: 12px;
      }
      .gl-feyn-header h2 {
        margin: 0;
        font-size: 1.15rem;
        font-weight: 700;
        color: #f8fafc;
      }
      .gl-feyn-header small {
        display: block;
        margin-top: 2px;
        font-size: 0.78rem;
        color: #a5b4fc;
      }
      .gl-feyn-controls {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        gap: 8px;
      }
      .gl-feyn-btn {
        background: rgba(30, 41, 59, 0.9);
        color: #e2e8f0;
        border: 1px solid rgba(148, 163, 184, 0.28);
        border-radius: 8px;
        padding: 7px 12px;
        font-size: 0.78rem;
        font-weight: 600;
        cursor: pointer;
        transition: all 0.14s ease;
      }
      .gl-feyn-btn:hover { border-color: #818cf8; color: #fff; }
      .gl-feyn-btn.primary {
        background: linear-gradient(135deg, #6366f1, #06b6d4);
        border-color: #818cf8;
        color: #030712;
      }
      .gl-feyn-presets {
        display: flex;
        flex-wrap: wrap;
        gap: 7px;
        margin-bottom: 12px;
      }
      .gl-feyn-preset {
        background: rgba(15, 23, 42, 0.85);
        border: 1px solid rgba(148, 163, 184, 0.22);
        border-radius: 8px;
        padding: 6px 11px;
        color: #cbd5e1;
        font-size: 0.76rem;
        cursor: pointer;
        transition: all 0.14s ease;
      }
      .gl-feyn-preset span {
        display: block;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        font-size: 0.67rem;
        color: #64748b;
      }
      .gl-feyn-preset:hover { border-color: #818cf8; color: #f8fafc; }
      .gl-feyn-preset.active {
        background: rgba(99, 102, 241, 0.22);
        border-color: #818cf8;
        color: #e0e7ff;
      }
      .gl-feyn-preset.active span { color: #a5b4fc; }
      .gl-feyn-formula-bar {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        justify-content: space-between;
        gap: 10px;
        background: rgba(5, 8, 20, 0.88);
        border: 1px solid rgba(56, 189, 248, 0.32);
        border-radius: 10px;
        padding: 11px 14px;
        margin-bottom: 12px;
      }
      .gl-feyn-formula-txt {
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        font-size: 1.02rem;
        font-weight: 600;
        color: #38bdf8;
        word-break: break-all;
      }
      .gl-feyn-formula-txt em {
        font-style: normal;
        color: #94a3b8;
        margin-right: 6px;
      }
      .gl-feyn-badges {
        display: flex;
        gap: 8px;
        align-items: center;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        font-size: 0.72rem;
      }
      .gl-feyn-badge {
        background: rgba(30, 41, 59, 0.85);
        border: 1px solid rgba(148, 163, 184, 0.25);
        border-radius: 999px;
        padding: 3px 9px;
        color: #cbd5e1;
      }
      .gl-feyn-badge.custom {
        background: rgba(245, 158, 11, 0.2);
        border-color: #f59e0b;
        color: #fcd34d;
      }
      .gl-feyn-grid {
        display: grid;
        grid-template-columns: 1.65fr 1fr;
        gap: 12px;
      }
      @media (max-width: 820px) {
        .gl-feyn-grid { grid-template-columns: 1fr; }
      }
      .gl-feyn-plot-card {
        position: relative;
        background: #050914;
        border: 1px solid rgba(129, 140, 248, 0.25);
        border-radius: 10px;
        overflow: hidden;
        height: 310px;
      }
      .gl-feyn-plot-card canvas {
        width: 100%;
        height: 100%;
        display: block;
        cursor: crosshair;
        touch-action: none;
      }
      .gl-feyn-draw-tip {
        position: absolute;
        bottom: 8px;
        left: 10px;
        font-size: 0.71rem;
        color: rgba(251, 191, 36, 0.9);
        background: rgba(5, 9, 20, 0.75);
        padding: 3px 8px;
        border-radius: 6px;
        pointer-events: none;
      }
      .gl-feyn-legend {
        position: absolute;
        top: 8px;
        right: 10px;
        display: flex;
        gap: 12px;
        font-size: 0.7rem;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        background: rgba(5, 9, 20, 0.78);
        padding: 4px 9px;
        border-radius: 6px;
        pointer-events: none;
      }
      .gl-feyn-side {
        display: flex;
        flex-direction: column;
        gap: 10px;
      }
      .gl-feyn-metrics {
        display: grid;
        grid-template-columns: 112px 1fr;
        gap: 10px;
        align-items: center;
        background: rgba(15, 23, 42, 0.72);
        border: 1px solid rgba(148, 163, 184, 0.2);
        border-radius: 10px;
        padding: 12px;
      }
      .gl-feyn-gauge {
        position: relative;
        width: 104px;
        height: 104px;
        margin: 0 auto;
      }
      .gl-feyn-gauge svg { width: 100%; height: 100%; transform: rotate(-90deg); }
      .gl-feyn-gauge-val {
        position: absolute;
        inset: 0;
        display: flex;
        flex-direction: column;
        align-items: center;
        justify-content: center;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
      }
      .gl-feyn-gauge-val b { font-size: 0.92rem; color: #f8fafc; }
      .gl-feyn-gauge-val span { font-size: 0.65rem; color: #94a3b8; }
      .gl-feyn-kv {
        display: flex;
        flex-direction: column;
        gap: 6px;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        font-size: 0.76rem;
      }
      .gl-feyn-kv div {
        display: flex;
        justify-content: space-between;
        border-bottom: 1px solid rgba(148, 163, 184, 0.12);
        padding-bottom: 4px;
      }
      .gl-feyn-kv span { color: #94a3b8; }
      .gl-feyn-kv b { color: #e0e7ff; }
      .gl-feyn-fit-card {
        position: relative;
        flex: 1;
        min-height: 145px;
        background: #050914;
        border: 1px solid rgba(129, 140, 248, 0.22);
        border-radius: 10px;
        overflow: hidden;
      }
      .gl-feyn-fit-card canvas { width: 100%; height: 100%; display: block; }
      .gl-feyn-fit-title {
        position: absolute;
        top: 6px;
        left: 9px;
        font-size: 0.67rem;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        text-transform: uppercase;
        letter-spacing: 0.06em;
        color: #94a3b8;
        pointer-events: none;
      }
      .gl-feyn-speed {
        display: flex;
        align-items: center;
        gap: 6px;
        font-size: 0.74rem;
        color: #94a3b8;
      }
      .gl-feyn-speed input { width: 82px; accent-color: #818cf8; }
    </style>

    <div class="gl-feyn-root">
      <div class="gl-feyn-header">
        <div>
          <h2>Feynman-100 Symbolic Regression Live Lab</h2>
          <small>Pure-Glorious Evolutionary Expression-Tree Optimizer + Algebraic Simplifier in WASM</small>
        </div>
        <div class="gl-feyn-controls">
          <button class="gl-feyn-btn primary" data-act="toggle">Pause</button>
          <button class="gl-feyn-btn" data-act="step">+25 Gens</button>
          <button class="gl-feyn-btn" data-act="reset">Reseed</button>
          <label class="gl-feyn-speed">
            Speed
            <input type="range" data-speed min="1" max="12" step="1" value="3" />
          </label>
        </div>
      </div>

      <div class="gl-feyn-presets" data-presets></div>

      <div class="gl-feyn-formula-bar">
        <div class="gl-feyn-formula-txt"><em>f(x) ≈</em><span data-formula>initializing...</span></div>
        <div class="gl-feyn-badges">
          <span class="gl-feyn-badge" data-nodes>0 nodes</span>
          <span class="gl-feyn-badge custom" data-custom-badge style="display:none">Custom Drawn</span>
        </div>
      </div>

      <div class="gl-feyn-grid">
        <div class="gl-feyn-plot-card">
          <div class="gl-feyn-legend">
            <span style="color:#fbbf24">● Target</span>
            <span style="color:#38bdf8">━ Glorious Fit</span>
          </div>
          <canvas data-canvas="plot"></canvas>
          <div class="gl-feyn-draw-tip">Click &amp; drag directly on the plot to draw your own target curve!</div>
        </div>

        <div class="gl-feyn-side">
          <div class="gl-feyn-metrics">
            <div class="gl-feyn-gauge">
              <svg viewBox="0 0 100 100">
                <circle cx="50" cy="50" r="40" fill="none" stroke="rgba(148,163,184,0.18)" stroke-width="9" />
                <circle data-gauge-arc cx="50" cy="50" r="40" fill="none" stroke="#34d399" stroke-width="9"
                        stroke-linecap="round" stroke-dasharray="251.33" stroke-dashoffset="251.33" />
              </svg>
              <div class="gl-feyn-gauge-val">
                <b data-r2>0.000</b>
                <span>R² Score</span>
              </div>
            </div>
            <div class="gl-feyn-kv">
              <div><span>Generation</span><b data-gen>0</b></div>
              <div><span>Best MSE</span><b data-mse>0.00e+0</b></div>
              <div><span>Population</span><b><select data-pop-select style="background:#18181b;color:#ececef;border:1px solid #3a3a40;border-radius:4px;padding:1px 4px;font-size:12px"><option value="512">512 trees</option><option value="1024" selected>1,024 trees</option><option value="2048">2,048 trees</option><option value="4096">4,096 trees</option></select></b></div>
              <div><span>Evaluations</span><b data-evals style="color:#34d399">0</b></div>
            </div>
          </div>

          <div class="gl-feyn-fit-card">
            <div class="gl-feyn-fit-title">Log₁₀(MSE) Convergence Curve</div>
            <canvas data-canvas="fitness"></canvas>
          </div>
        </div>
      </div>
    </div>
  `;

  const plotCanvas = container.querySelector('[data-canvas="plot"]');
  const fitCanvas = container.querySelector('[data-canvas="fitness"]');
  const plotCtx = plotCanvas.getContext('2d');
  const fitCtx = fitCanvas.getContext('2d');
  const presetsEl = container.querySelector('[data-presets]');
  const btnToggle = container.querySelector('[data-act="toggle"]');
  const btnStep = container.querySelector('[data-act="step"]');
  const btnReset = container.querySelector('[data-act="reset"]');
  const speedInp = container.querySelector('[data-speed]');
  const popSel = container.querySelector('[data-pop-select]');
  const evalsEl = container.querySelector('[data-evals]');
  const formulaEl = container.querySelector('[data-formula]');
  const nodesEl = container.querySelector('[data-nodes]');
  const customBadge = container.querySelector('[data-custom-badge]');
  const genEl = container.querySelector('[data-gen]');
  const mseEl = container.querySelector('[data-mse]');
  const r2El = container.querySelector('[data-r2]');
  const gaugeArc = container.querySelector('[data-gauge-arc]');

  for (const p of PRESETS) {
    const b = document.createElement('button');
    b.className = 'gl-feyn-preset' + (p.id === state.preset ? ' active' : '');
    b.dataset.preset = String(p.id);
    b.innerHTML = `${p.label}<span>${p.hint}</span>`;
    b.addEventListener('click', () => selectPreset(p.id));
    presetsEl.appendChild(b);
  }

  function updatePresetButtons() {
    for (const b of presetsEl.querySelectorAll('.gl-feyn-preset')) {
      b.classList.toggle('active', !state.isCustom && parseInt(b.dataset.preset, 10) === state.preset);
    }
    customBadge.style.display = state.isCustom ? 'inline-block' : 'none';
  }

  function selectPreset(id) {
    state.preset = id;
    state.isCustom = false;
    state.customBackup = null;
    state.history = [];
    wasm.set_target(id);
    updatePresetButtons();
    recordFitness();
    renderAll();
  }

  function recordFitness() {
    const gen = wasm.get_generation();
    const mse = wasm.best_mse();
    if (state.history.length === 0 || state.history[state.history.length - 1].gen !== gen) {
      state.history.push({ gen, mse: Math.max(1e-12, mse) });
      if (state.history.length > 260) state.history.shift();
    }
  }

  btnToggle.addEventListener('click', () => {
    state.running = !state.running;
    btnToggle.textContent = state.running ? 'Pause' : 'Resume';
    btnToggle.classList.toggle('primary', state.running);
  });

  btnStep.addEventListener('click', () => {
    wasm.evolve_step(25);
    recordFitness();
    renderAll();
  });

  btnReset.addEventListener('click', () => {
    state.seed += 1;
    state.history = [];
    wasm.reset_evolution(state.seed);
    recordFitness();
    renderAll();
  });

  speedInp.addEventListener('input', () => {
    state.gensPerFrame = parseInt(speedInp.value, 10);
  });

  if (popSel) {
    popSel.addEventListener('change', () => {
      state.popSize = parseInt(popSel.value, 10) || 1024;
      state.history = [];
      if (wasm.set_pop_size) wasm.set_pop_size(state.popSize);
      recordFitness();
      renderAll();
    });
  }

  // Interactive mouse/touch drawing on plot canvas
  function canvasToIdxY(ev) {
    const rect = plotCanvas.getBoundingClientRect();
    const padL = 38;
    const padR = 16;
    const padT = 18;
    const padB = 26;
    const nx = Math.max(0, Math.min(1, (ev.clientX - rect.left - padL) / Math.max(1, rect.width - padL - padR)));
    const ny = Math.max(0, Math.min(1, (ev.clientY - rect.top - padT) / Math.max(1, rect.height - padT - padB)));
    const idx = Math.round(nx * (N_PTS - 1));
    const y = state.yMax - ny * (state.yMax - state.yMin);
    return { idx, y };
  }

  function applyDrawPoint(idx, y) {
    if (!state.isCustom) {
      state.isCustom = true;
      updatePresetButtons();
    }
    if (lastDrawIdx >= 0 && Math.abs(idx - lastDrawIdx) > 1) {
      const lo = Math.min(lastDrawIdx, idx);
      const hi = Math.max(lastDrawIdx, idx);
      for (let k = lo; k <= hi; k++) {
        const t = (k - lastDrawIdx) / (idx - lastDrawIdx);
        wasm.set_custom_point(k, lastDrawY + t * (y - lastDrawY));
      }
    } else {
      wasm.set_custom_point(idx, y);
    }
    lastDrawIdx = idx;
    lastDrawY = y;
    const tPtr = wasm.get_target_buf() >>> 0;
    state.customBackup = new Float64Array(wasm.memory.buffer, tPtr, N_PTS).slice();
    recordFitness();
    renderAll();
  }

  plotCanvas.addEventListener('pointerdown', (ev) => {
    ev.preventDefault();
    drawing = true;
    lastDrawIdx = -1;
    plotCanvas.setPointerCapture(ev.pointerId);
    const { idx, y } = canvasToIdxY(ev);
    applyDrawPoint(idx, y);
  });
  plotCanvas.addEventListener('pointermove', (ev) => {
    if (!drawing) return;
    const { idx, y } = canvasToIdxY(ev);
    applyDrawPoint(idx, y);
  });
  const endDraw = () => {
    drawing = false;
    lastDrawIdx = -1;
  };
  plotCanvas.addEventListener('pointerup', endDraw);
  plotCanvas.addEventListener('pointercancel', endDraw);

  function resizeCanvas(canvas) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = Math.max(1, Math.floor(canvas.clientWidth * dpr));
    const h = Math.max(1, Math.floor(canvas.clientHeight * dpr));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }
    return { w, h, dpr };
  }

  function renderAll() {
    if (!wasm || destroyed) return;

    // Fetch telemetry & formula from WASM
    const gen = wasm.get_generation();
    const mse = wasm.best_mse();
    const r2 = wasm.best_r2();
    const nodes = wasm.best_complexity();
    const fptr = wasm.get_fmt_buf() >>> 0;
    const flen = wasm.format_best(fptr);
    const formula = decoder.decode(new Uint8Array(wasm.memory.buffer, fptr, flen));

    formulaEl.textContent = formula || '0';
    nodesEl.textContent = `${nodes} node${nodes === 1 ? '' : 's'}`;
    genEl.textContent = String(gen);
    mseEl.textContent = mse < 1e-12 ? '0.00e+0' : mse.toExponential(2);
    r2El.textContent = r2.toFixed(4);
    if (evalsEl && wasm.get_total_evals) {
      const ev = Number(wasm.get_total_evals());
      evalsEl.textContent = ev >= 1e6 ? `${(ev / 1e6).toFixed(2)}M` : ev >= 1e3 ? `${(ev / 1e3).toFixed(1)}k` : String(ev);
    }

    // Animate R² circular gauge
    const clampedR2 = Math.max(0, Math.min(1, r2));
    const circ = 251.327;
    gaugeArc.style.strokeDashoffset = String(circ * (1 - clampedR2));
    gaugeArc.style.stroke = clampedR2 > 0.97 ? '#34d399' : clampedR2 > 0.8 ? '#38bdf8' : clampedR2 > 0.5 ? '#fbbf24' : '#f43f5e';

    // Pull target & prediction arrays directly from WASM linear memory
    const tPtr = wasm.get_target_buf() >>> 0;
    const pPtr = wasm.get_pred_buf() >>> 0;
    wasm.eval_best(pPtr);
    const target = new Float64Array(wasm.memory.buffer, tPtr, N_PTS);
    const pred = new Float64Array(wasm.memory.buffer, pPtr, N_PTS);

    // Dynamic y-range for presets; keep fixed comfortable range while drawing custom curve
    if (!state.isCustom) {
      let lo = Infinity;
      let hi = -Infinity;
      for (let i = 0; i < N_PTS; i++) {
        if (target[i] < lo) lo = target[i];
        if (target[i] > hi) hi = target[i];
      }
      const span = Math.max(0.8, hi - lo);
      state.yMin = lo - span * 0.25;
      state.yMax = hi + span * 0.25;
    }

    // --- Draw Main Plot ---
    const { w, h, dpr } = resizeCanvas(plotCanvas);
    const padL = 38 * dpr;
    const padR = 16 * dpr;
    const padT = 18 * dpr;
    const padB = 26 * dpr;
    const pw = w - padL - padR;
    const ph = h - padT - padB;

    const toX = (i) => padL + (i / (N_PTS - 1)) * pw;
    const toY = (v) => padT + ((state.yMax - v) / (state.yMax - state.yMin)) * ph;

    plotCtx.fillStyle = '#050914';
    plotCtx.fillRect(0, 0, w, h);

    // Grid
    plotCtx.strokeStyle = 'rgba(148, 163, 184, 0.12)';
    plotCtx.lineWidth = 1;
    plotCtx.beginPath();
    for (let gx = 0; gx <= 6; gx++) {
      const x = padL + (gx / 6) * pw;
      plotCtx.moveTo(x, padT);
      plotCtx.lineTo(x, padT + ph);
    }
    for (let gy = 0; gy <= 4; gy++) {
      const y = padT + (gy / 4) * ph;
      plotCtx.moveTo(padL, y);
      plotCtx.lineTo(padL + pw, y);
    }
    plotCtx.stroke();

    // Axes x=0 and y=0
    plotCtx.strokeStyle = 'rgba(148, 163, 184, 0.32)';
    plotCtx.beginPath();
    const x0 = padL + 0.5 * pw;
    plotCtx.moveTo(x0, padT);
    plotCtx.lineTo(x0, padT + ph);
    if (state.yMin < 0 && state.yMax > 0) {
      const y0 = toY(0);
      plotCtx.moveTo(padL, y0);
      plotCtx.lineTo(padL + pw, y0);
    }
    plotCtx.stroke();

    // Axis labels
    plotCtx.fillStyle = '#64748b';
    plotCtx.font = `${10 * dpr}px JetBrains Mono, ui-monospace, monospace`;
    plotCtx.textAlign = 'center';
    for (let xv = -3; xv <= 3; xv++) {
      const x = padL + ((xv + 3) / 6) * pw;
      plotCtx.fillText(String(xv), x, h - 8 * dpr);
    }
    plotCtx.textAlign = 'right';
    for (let gy = 0; gy <= 4; gy++) {
      const val = state.yMax - (gy / 4) * (state.yMax - state.yMin);
      const y = padT + (gy / 4) * ph + 3 * dpr;
      plotCtx.fillText(val.toFixed(1), padL - 6 * dpr, y);
    }

    // Residual ribbon between target and prediction
    plotCtx.fillStyle = 'rgba(56, 189, 248, 0.11)';
    plotCtx.beginPath();
    for (let i = 0; i < N_PTS; i++) {
      const x = toX(i);
      const y = Math.max(padT, Math.min(padT + ph, toY(target[i])));
      if (i === 0) plotCtx.moveTo(x, y);
      else plotCtx.lineTo(x, y);
    }
    for (let i = N_PTS - 1; i >= 0; i--) {
      const x = toX(i);
      const y = Math.max(padT, Math.min(padT + ph, toY(pred[i])));
      plotCtx.lineTo(x, y);
    }
    plotCtx.closePath();
    plotCtx.fill();

    // Target curve + scatter points (amber/gold)
    plotCtx.strokeStyle = 'rgba(251, 191, 36, 0.55)';
    plotCtx.lineWidth = 1.6 * dpr;
    plotCtx.beginPath();
    for (let i = 0; i < N_PTS; i++) {
      const x = toX(i);
      const y = Math.max(padT, Math.min(padT + ph, toY(target[i])));
      if (i === 0) plotCtx.moveTo(x, y);
      else plotCtx.lineTo(x, y);
    }
    plotCtx.stroke();

    plotCtx.fillStyle = '#fbbf24';
    for (let i = 0; i < N_PTS; i += 2) {
      const x = toX(i);
      const y = Math.max(padT, Math.min(padT + ph, toY(target[i])));
      plotCtx.beginPath();
      plotCtx.arc(x, y, 2.4 * dpr, 0, Math.PI * 2);
      plotCtx.fill();
    }

    // Evolved Glorious Symbolic Regression curve (glowing cyan)
    plotCtx.save();
    plotCtx.shadowColor = '#38bdf8';
    plotCtx.shadowBlur = 10 * dpr;
    plotCtx.strokeStyle = '#38bdf8';
    plotCtx.lineWidth = 2.6 * dpr;
    plotCtx.beginPath();
    for (let i = 0; i < N_PTS; i++) {
      const x = toX(i);
      const y = Math.max(padT - 10 * dpr, Math.min(padT + ph + 10 * dpr, toY(pred[i])));
      if (i === 0) plotCtx.moveTo(x, y);
      else plotCtx.lineTo(x, y);
    }
    plotCtx.stroke();
    plotCtx.restore();

    // --- Draw Fitness Convergence Curve ---
    const { w: fw, h: fh, dpr: fdpr } = resizeCanvas(fitCanvas);
    fitCtx.fillStyle = '#050914';
    fitCtx.fillRect(0, 0, fw, fh);

    if (state.history.length > 1) {
      const logs = state.history.map((h0) => Math.log10(Math.max(1e-10, h0.mse)));
      const maxL = Math.max(...logs, 0);
      const minL = Math.min(...logs, maxL - 2);
      const spanL = Math.max(1, maxL - minL);
      const fPadT = 22 * fdpr;
      const fPadB = 10 * fdpr;
      const fPadX = 10 * fdpr;

      fitCtx.strokeStyle = '#34d399';
      fitCtx.lineWidth = 2 * fdpr;
      fitCtx.beginPath();
      for (let i = 0; i < logs.length; i++) {
        const x = fPadX + (i / (logs.length - 1)) * (fw - 2 * fPadX);
        const y = fPadT + ((maxL - logs[i]) / spanL) * (fh - fPadT - fPadB);
        if (i === 0) fitCtx.moveTo(x, y);
        else fitCtx.lineTo(x, y);
      }
      fitCtx.stroke();

      // Subtle fill under curve
      fitCtx.lineTo(fw - fPadX, fh - fPadB);
      fitCtx.lineTo(fPadX, fh - fPadB);
      fitCtx.closePath();
      const grad = fitCtx.createLinearGradient(0, fPadT, 0, fh);
      grad.addColorStop(0, 'rgba(52, 211, 153, 0.25)');
      grad.addColorStop(1, 'rgba(52, 211, 153, 0.0)');
      fitCtx.fillStyle = grad;
      fitCtx.fill();
    }
  }

  recordFitness();
  renderAll();

  function tick() {
    if (destroyed) return;
    rafId = requestAnimationFrame(tick);
    if (state.running && !drawing && wasm) {
      wasm.evolve_step(state.gensPerFrame);
      recordFitness();
      renderAll();
    }
  }
  rafId = requestAnimationFrame(tick);

  return {
    async onRecompile(wasmBytes, _wgslText) {
      if (!wasmBytes) return;
      wasm = await instantiateWasm(wasmBytes);
      state.history = [];
      if (state.isCustom && state.customBackup) {
        for (let i = 0; i < N_PTS; i++) {
          wasm.set_custom_point(i, state.customBackup[i]);
        }
      } else {
        wasm.set_target(state.preset);
      }
      recordFitness();
      renderAll();
    },
    destroy() {
      destroyed = true;
      if (rafId) cancelAnimationFrame(rafId);
      container.innerHTML = '';
    },
  };
}
