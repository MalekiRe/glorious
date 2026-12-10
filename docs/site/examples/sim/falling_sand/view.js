// Interactive 60 FPS View for `falling_sand` (Falling Sand Cellular Automata & Gray-Scott Reaction-Diffusion)
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const GRID_W = 240;
const GRID_H = 168;

const MATERIALS = [
  { id: 1, name: "Sand",   color: "#eab308", swatch: "#e2b24e" },
  { id: 2, name: "Water",  color: "#38bdf8", swatch: "#2693ec" },
  { id: 3, name: "Stone",  color: "#94a3b8", swatch: "#6b7382" },
  { id: 4, name: "Fire",   color: "#fb923c", swatch: "#ff6b22" },
  { id: 5, name: "Wood",   color: "#b45309", swatch: "#8a522c" },
  { id: 6, name: "Acid",   color: "#a3e635", swatch: "#84e826" },
  { id: 7, name: "Steam",  color: "#cbd5e1", swatch: "#a5b8cc" },
  { id: 0, name: "Eraser", color: "#f43f5e", swatch: "#1e293b" },
];

const SAND_PRESETS = ["Crucible", "Acid Falls", "Wildfire"];
const RD_PRESETS = ["Coral", "Mitosis", "Labyrinth"];

async function instantiateWasm(wasmSource) {
  let bytes;
  if (wasmSource instanceof Uint8Array) {
    bytes = wasmSource;
  } else if (wasmSource instanceof ArrayBuffer) {
    bytes = new Uint8Array(wasmSource);
  } else {
    const url = typeof wasmSource === "string"
      ? wasmSource
      : new URL("./app.wasm", import.meta.url);
    const resp = await fetch(url);
    if (!resp.ok) throw new Error(`Failed to fetch ${url}: ${resp.status}`);
    bytes = new Uint8Array(await resp.arrayBuffer());
  }
  const { instance } = await WebAssembly.instantiate(bytes, {});
  return instance.exports;
}

export async function mount(container, ctx = {}) {
  let destroyed = false;
  let rafId = 0;

  const state = {
    mode: 0, // 0 = Falling Sand, 1 = Gray-Scott RD
    mat: 1,  // Sand
    brush: 5,
    preset: 0,
    painting: false,
    erasing: false,
    lastX: -1,
    lastY: -1,
    wgslLines: typeof ctx.wgslText === "string" ? ctx.wgslText.split("\n").length : 0,
  };

  container.innerHTML = "";
  const root = document.createElement("div");
  root.className = "glo-sim-root";
  root.style.cssText = [
    "display:flex;flex-direction:column;gap:10px;width:100%;height:100%;",
    "background:#060a14;color:#e6edf7;font-family:ui-sans-serif,system-ui,-apple-system,sans-serif;",
    "padding:12px;box-sizing:border-box;border-radius:12px;user-select:none;",
  ].join("");

  const stage = document.createElement("div");
  stage.style.cssText = [
    "position:relative;flex:1 1 auto;min-height:280px;display:flex;align-items:center;justify-content:center;",
    "background:#080d18;border:1px solid rgba(110,165,255,0.18);border-radius:10px;overflow:hidden;",
  ].join("");

  const canvas = document.createElement("canvas");
  canvas.width = GRID_W;
  canvas.height = GRID_H;
  canvas.style.cssText = [
    "width:100%;height:100%;object-fit:contain;display:block;cursor:crosshair;",
    "touch-action:none;image-rendering:pixelated;",
  ].join("");
  stage.appendChild(canvas);

  const hud = document.createElement("div");
  hud.style.cssText = [
    "position:absolute;top:10px;left:10px;pointer-events:none;display:flex;flex-wrap:wrap;gap:6px;",
    "font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px;line-height:1.2;",
  ].join("");
  stage.appendChild(hud);

  const badgeStyle = "background:rgba(6,11,24,0.8);backdrop-filter:blur(6px);border:1px solid rgba(120,175,255,0.22);border-radius:6px;padding:4px 8px;color:#cde0ff;";
  const makeBadge = (text) => {
    const el = document.createElement("span");
    el.style.cssText = badgeStyle;
    el.textContent = text;
    hud.appendChild(el);
    return el;
  };
  const bFps = makeBadge("FPS --");
  const bStep = makeBadge("WASM -- µs");
  const bCells = makeBadge("0 cells");
  const bMode = makeBadge("Cellular Automata");
  const bGpu = makeBadge("WGSL + PTX");

  const hint = document.createElement("div");
  hint.style.cssText = [
    "position:absolute;bottom:10px;right:12px;pointer-events:none;",
    "font-size:11px;color:rgba(205,224,255,0.7);background:rgba(5,9,20,0.68);",
    "padding:3px 8px;border-radius:6px;border:1px solid rgba(120,175,255,0.14);",
  ].join("");
  hint.textContent = "Left-drag: paint material · Right-drag: erase";
  stage.appendChild(hint);

  // Controls
  const controls = document.createElement("div");
  controls.style.cssText = [
    "display:flex;flex-direction:column;gap:8px;padding:10px 12px;",
    "background:rgba(13,20,38,0.9);border:1px solid rgba(120,175,255,0.16);border-radius:10px;font-size:12px;",
  ].join("");

  const rowTop = document.createElement("div");
  rowTop.style.cssText = "display:flex;flex-wrap:wrap;align-items:center;gap:8px;";
  const rowPal = document.createElement("div");
  rowPal.style.cssText = "display:flex;flex-wrap:wrap;align-items:center;gap:6px;";
  controls.append(rowTop, rowPal);

  const btnCss = (active, accent = "#2563eb") => [
    "cursor:pointer;border-radius:7px;padding:5px 10px;font-size:12px;font-weight:600;display:inline-flex;align-items:center;gap:6px;transition:all 120ms;",
    active
      ? `background:${accent};color:#fff;border:1px solid rgba(255,255,255,0.45);box-shadow:0 0 12px ${accent}55;`
      : "background:rgba(255,255,255,0.05);color:#c2d3ec;border:1px solid rgba(148,163,184,0.22);",
  ].join("");

  const btnSandMode = document.createElement("button");
  btnSandMode.textContent = "Falling Sand";
  const btnRdMode = document.createElement("button");
  btnRdMode.textContent = "Gray-Scott RD";

  // Brush slider
  const brushWrap = document.createElement("label");
  brushWrap.style.cssText = "display:flex;align-items:center;gap:6px;color:#9bb1d4;margin-left:6px;";
  const brushLbl = document.createElement("span");
  brushLbl.textContent = "Brush";
  const brushInp = document.createElement("input");
  brushInp.type = "range";
  brushInp.min = "1";
  brushInp.max = "18";
  brushInp.step = "1";
  brushInp.value = String(state.brush);
  brushInp.style.cssText = "width:86px;accent-color:#38bdf8;cursor:pointer;";
  const brushVal = document.createElement("span");
  brushVal.style.cssText = "font-family:ui-monospace,monospace;font-size:11px;color:#e2e8f0;min-width:22px;";
  brushVal.textContent = `${state.brush}px`;
  brushInp.addEventListener("input", () => {
    state.brush = parseInt(brushInp.value, 10);
    brushVal.textContent = `${state.brush}px`;
  });
  brushWrap.append(brushLbl, brushInp, brushVal);

  // Preset & Clear buttons
  const presetWrap = document.createElement("div");
  presetWrap.style.cssText = "display:flex;align-items:center;gap:6px;margin-left:auto;";
  const btnSeed = document.createElement("button");
  btnSeed.textContent = "Seed Preset";
  const btnClear = document.createElement("button");
  btnClear.textContent = "Clear";
  presetWrap.append(btnSeed, btnClear);

  rowTop.append(btnSandMode, btnRdMode, brushWrap, presetWrap);

  // Material palette buttons
  const matButtons = MATERIALS.map((m) => {
    const b = document.createElement("button");
    const dot = document.createElement("span");
    dot.style.cssText = `width:10px;height:10px;border-radius:50%;background:${m.swatch};border:1px solid rgba(255,255,255,0.45);display:inline-block;`;
    const tx = document.createElement("span");
    tx.textContent = m.name;
    b.append(dot, tx);
    b.dataset.mat = String(m.id);
    rowPal.appendChild(b);
    return { el: b, mat: m };
  });

  // Gray-Scott preset buttons (shown in RD mode)
  const rdButtons = RD_PRESETS.map((label, idx) => {
    const b = document.createElement("button");
    b.textContent = label;
    b.dataset.preset = String(idx);
    rowPal.appendChild(b);
    return { el: b, idx };
  });

  root.append(stage, controls);
  container.appendChild(root);

  const ctx2d = canvas.getContext("2d", { alpha: false });
  let wasm = await instantiateWasm(ctx.wasmBytes ?? ctx.wasmUrl);
  wasm.init(GRID_W, GRID_H);

  const syncUi = () => {
    btnSandMode.style.cssText = btnCss(state.mode === 0, "#d97706");
    btnRdMode.style.cssText = btnCss(state.mode === 1, "#0891b2");
    btnSeed.style.cssText = btnCss(false);
    btnClear.style.cssText = btnCss(false);

    const presetNames = state.mode === 0 ? SAND_PRESETS : RD_PRESETS;
    btnSeed.textContent = `Seed: ${presetNames[state.preset % presetNames.length]}`;

    matButtons.forEach(({ el, mat }) => {
      el.style.display = state.mode === 0 ? "inline-flex" : "none";
      el.style.cssText = (state.mode === 0 ? "" : "display:none;") + btnCss(state.mat === mat.id, "#2563eb");
      if (state.mode !== 0) el.style.display = "none";
    });

    rdButtons.forEach(({ el, idx }) => {
      el.style.cssText = btnCss(state.preset === idx, "#0891b2");
      el.style.display = state.mode === 1 ? "inline-flex" : "none";
    });

    canvas.style.imageRendering = state.mode === 0 ? "pixelated" : "auto";
    bMode.textContent = state.mode === 0 ? "Falling Sand CA" : `Gray-Scott (${RD_PRESETS[state.preset % 3]})`;
    hint.textContent = state.mode === 0
      ? "Left-drag: paint material · Right-drag: erase"
      : "Left-drag: inject chemical V · Right-drag: clear";
    bGpu.textContent = state.wgslLines > 0 ? `WGSL (${state.wgslLines}L) + PTX` : "WGSL + PTX";
  };
  syncUi();

  btnSandMode.addEventListener("click", () => {
    state.mode = 0;
    state.preset = 0;
    wasm.set_mode(0);
    syncUi();
  });
  btnRdMode.addEventListener("click", () => {
    state.mode = 1;
    state.preset = 0;
    wasm.set_mode(1);
    syncUi();
  });
  matButtons.forEach(({ el, mat }) => {
    el.addEventListener("click", () => {
      state.mat = mat.id;
      syncUi();
    });
  });
  rdButtons.forEach(({ el, idx }) => {
    el.addEventListener("click", () => {
      state.preset = idx;
      wasm.seed_preset(idx);
      syncUi();
    });
  });
  btnSeed.addEventListener("click", () => {
    state.preset = (state.preset + 1) % 3;
    wasm.seed_preset(state.preset);
    syncUi();
  });
  btnClear.addEventListener("click", () => {
    wasm.clear();
  });

  // Coordinate mapping for object-fit: contain
  const toGrid = (ev) => {
    const rect = canvas.getBoundingClientRect();
    const aspect = GRID_W / GRID_H;
    const boxAspect = rect.width / rect.height;
    let drawW = rect.width;
    let drawH = rect.height;
    let offX = 0;
    let offY = 0;
    if (boxAspect > aspect) {
      drawW = rect.height * aspect;
      offX = (rect.width - drawW) * 0.5;
    } else {
      drawH = rect.width / aspect;
      offY = (rect.height - drawH) * 0.5;
    }
    const gx = Math.floor(((ev.clientX - rect.left - offX) / drawW) * GRID_W);
    const gy = Math.floor(((ev.clientY - rect.top - offY) / drawH) * GRID_H);
    return [Math.max(0, Math.min(GRID_W - 1, gx)), Math.max(0, Math.min(GRID_H - 1, gy))];
  };

  const paintStroke = (x0, y0, x1, y1, matId) => {
    const steps = Math.max(1, Math.ceil(Math.hypot(x1 - x0, y1 - y0)));
    for (let s = 0; s <= steps; s++) {
      const t = s / steps;
      const px = Math.round(x0 + (x1 - x0) * t);
      const py = Math.round(y0 + (y1 - y0) * t);
      wasm.paint(px, py, matId, state.brush);
    }
  };

  const onPointerDown = (ev) => {
    ev.preventDefault();
    canvas.setPointerCapture?.(ev.pointerId);
    state.painting = true;
    state.erasing = ev.button === 2;
    const [gx, gy] = toGrid(ev);
    state.lastX = gx;
    state.lastY = gy;
    const m = state.erasing ? 0 : (state.mode === 1 ? 1 : state.mat);
    wasm.paint(gx, gy, m, state.brush);
  };
  const onPointerMove = (ev) => {
    if (!state.painting) return;
    const [gx, gy] = toGrid(ev);
    const m = state.erasing ? 0 : (state.mode === 1 ? 1 : state.mat);
    paintStroke(state.lastX, state.lastY, gx, gy, m);
    state.lastX = gx;
    state.lastY = gy;
  };
  const onPointerUp = () => {
    state.painting = false;
  };
  const onContextMenu = (ev) => ev.preventDefault();

  canvas.addEventListener("pointerdown", onPointerDown);
  canvas.addEventListener("pointermove", onPointerMove);
  window.addEventListener("pointerup", onPointerUp);
  canvas.addEventListener("contextmenu", onContextMenu);

  let lastTs = performance.now();
  let fpsAccum = 0;
  let fpsFrames = 0;
  let stepUsEma = 0;
  let cachedBuf = null;
  let cachedPtr = -1;
  let imgData = null;

  const tick = (now) => {
    if (destroyed) return;
    const dt = Math.min(0.05, Math.max(0.004, (now - lastTs) * 0.001));
    lastTs = now;

    // Continuously paint while holding pointer down on sand/water/fire/acid
    if (state.painting && state.lastX >= 0) {
      const m = state.erasing ? 0 : (state.mode === 1 ? 1 : state.mat);
      wasm.paint(state.lastX, state.lastY, m, state.brush);
    }

    const t0 = performance.now();
    wasm.step();
    const ptr = wasm.render_rgba() >>> 0;
    const stepUs = (performance.now() - t0) * 1000;
    stepUsEma = stepUsEma === 0 ? stepUs : stepUsEma * 0.88 + stepUs * 0.12;

    if (cachedBuf !== wasm.memory.buffer || cachedPtr !== ptr) {
      cachedBuf = wasm.memory.buffer;
      cachedPtr = ptr;
      imgData = new ImageData(new Uint8ClampedArray(cachedBuf, ptr, GRID_W * GRID_H * 4), GRID_W, GRID_H);
    }
    ctx2d.putImageData(imgData, 0, 0);

    fpsAccum += dt;
    fpsFrames += 1;
    if (fpsAccum >= 0.35) {
      const fps = Math.round(fpsFrames / fpsAccum);
      bFps.textContent = `FPS ${fps}`;
      bStep.textContent = `WASM ${Math.round(stepUsEma).toLocaleString()} µs`;
      const active = wasm.get_active_count();
      bCells.textContent = `${active.toLocaleString()} cells`;
      fpsAccum = 0;
      fpsFrames = 0;
    }

    rafId = requestAnimationFrame(tick);
  };
  rafId = requestAnimationFrame(tick);

  return {
    destroy() {
      destroyed = true;
      cancelAnimationFrame(rafId);
      canvas.removeEventListener("pointerdown", onPointerDown);
      canvas.removeEventListener("pointermove", onPointerMove);
      window.removeEventListener("pointerup", onPointerUp);
      canvas.removeEventListener("contextmenu", onContextMenu);
      container.innerHTML = "";
    },
    async onRecompile(wasmBytes, wgslText) {
      if (typeof wgslText === "string") {
        state.wgslLines = wgslText.split("\n").length;
      }
      if (wasmBytes) {
        const nextWasm = await instantiateWasm(wasmBytes);
        nextWasm.init(GRID_W, GRID_H);
        nextWasm.set_mode(state.mode);
        nextWasm.seed_preset(state.preset);
        wasm = nextWasm;
        cachedBuf = null;
        cachedPtr = -1;
      }
      syncUi();
    },
  };
}
