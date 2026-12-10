// Interactive 60 FPS View for `boids_galaxy` (Particle Boids & Twin-Galaxy Gravity Collision)
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const SIM_W = 640;
const SIM_H = 440;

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
    mode: 0, // 0 = Twin-Galaxy, 1 = Boids
    count: 8000,
    pointerTool: 1, // +1 attract, -1 repulse
    pointerDown: false,
    pointerX: SIM_W * 0.5,
    pointerY: SIM_H * 0.5,
    gravity: 1.0,
    cohesion: 1.0,
    alignment: 1.1,
    separation: 1.0,
    wgslLines: typeof ctx.wgslText === "string" ? ctx.wgslText.split("\n").length : 0,
  };

  container.innerHTML = "";
  const root = document.createElement("div");
  root.className = "glo-sim-root";
  root.style.cssText = [
    "display:flex;flex-direction:column;gap:10px;width:100%;height:100%;",
    "background:#050812;color:#e6edf7;font-family:ui-sans-serif,system-ui,-apple-system,sans-serif;",
    "padding:12px;box-sizing:border-box;border-radius:12px;user-select:none;",
  ].join("");

  // Stage wrapper
  const stage = document.createElement("div");
  stage.style.cssText = [
    "position:relative;flex:1 1 auto;min-height:280px;display:flex;align-items:center;justify-content:center;",
    "background:#04070f;border:1px solid rgba(110,165,255,0.18);border-radius:10px;overflow:hidden;",
  ].join("");

  const canvas = document.createElement("canvas");
  canvas.width = SIM_W;
  canvas.height = SIM_H;
  canvas.style.cssText = "width:100%;height:100%;object-fit:contain;display:block;cursor:crosshair;touch-action:none;";
  stage.appendChild(canvas);

  const hud = document.createElement("div");
  hud.style.cssText = [
    "position:absolute;top:10px;left:10px;pointer-events:none;display:flex;flex-wrap:wrap;gap:6px;",
    "font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px;line-height:1.2;",
  ].join("");
  stage.appendChild(hud);

  const badgeStyle = "background:rgba(6,11,24,0.78);backdrop-filter:blur(6px);border:1px solid rgba(120,175,255,0.22);border-radius:6px;padding:4px 8px;color:#cde0ff;";
  const makeBadge = (text) => {
    const el = document.createElement("span");
    el.style.cssText = badgeStyle;
    el.textContent = text;
    hud.appendChild(el);
    return el;
  };
  const bFps = makeBadge("FPS --");
  const bStep = makeBadge("WASM -- µs");
  const bCount = makeBadge("8,000 stars");
  const bMode = makeBadge("Twin-Galaxy SoA");
  const bGpu = makeBadge("WGSL + PTX");

  const hint = document.createElement("div");
  hint.style.cssText = [
    "position:absolute;bottom:10px;right:12px;pointer-events:none;",
    "font-size:11px;color:rgba(205,224,255,0.68);background:rgba(5,9,20,0.65);",
    "padding:3px 8px;border-radius:6px;border:1px solid rgba(120,175,255,0.14);",
  ].join("");
  hint.textContent = "Drag: gravity well / flock attractor · Right-drag: repulsor";
  stage.appendChild(hint);

  // Controls panel
  const controls = document.createElement("div");
  controls.style.cssText = [
    "display:flex;flex-wrap:wrap;align-items:center;gap:10px;",
    "padding:10px 12px;background:rgba(13,20,38,0.88);border:1px solid rgba(120,175,255,0.16);border-radius:10px;",
    "font-size:12px;",
  ].join("");

  const btnCss = (active) => [
    "cursor:pointer;border-radius:7px;padding:5px 10px;font-size:12px;font-weight:600;transition:all 120ms;",
    active
      ? "background:linear-gradient(135deg,#2563eb,#06b6d4);color:#fff;border:1px solid rgba(165,243,252,0.5);"
      : "background:rgba(255,255,255,0.05);color:#b7c8e4;border:1px solid rgba(148,163,184,0.22);",
  ].join("");

  const mkGroup = (labelText) => {
    const wrap = document.createElement("div");
    wrap.style.cssText = "display:flex;align-items:center;gap:5px;";
    if (labelText) {
      const lb = document.createElement("span");
      lb.textContent = labelText;
      lb.style.cssText = "color:#8da4c8;font-size:11px;font-weight:600;text-transform:uppercase;letter-spacing:0.04em;margin-right:2px;";
      wrap.appendChild(lb);
    }
    controls.appendChild(wrap);
    return wrap;
  };

  // Mode buttons
  const gMode = mkGroup("Mode");
  const btnGalaxy = document.createElement("button");
  btnGalaxy.textContent = "Twin-Galaxy";
  const btnBoids = document.createElement("button");
  btnBoids.textContent = "Boids Flock";
  gMode.append(btnGalaxy, btnBoids);

  // Particle count buttons
  const gCount = mkGroup("Particles");
  const countButtons = [2000, 8000, 20000].map((n) => {
    const b = document.createElement("button");
    b.textContent = `${n / 1000}k`;
    b.dataset.n = String(n);
    gCount.appendChild(b);
    return b;
  });

  // Pointer mode buttons
  const gTool = mkGroup("Mouse");
  const btnAttract = document.createElement("button");
  btnAttract.textContent = "Attract";
  const btnRepulse = document.createElement("button");
  btnRepulse.textContent = "Repulse";
  gTool.append(btnAttract, btnRepulse);

  // Sliders container
  const gSliders = mkGroup("");
  gSliders.style.cssText = "display:flex;flex-wrap:wrap;align-items:center;gap:12px;flex:1 1 auto;";

  const makeSlider = (label, min, max, step, initial, onInput) => {
    const w = document.createElement("label");
    w.style.cssText = "display:flex;align-items:center;gap:6px;color:#cbd5e1;font-size:12px;";
    const sp = document.createElement("span");
    sp.textContent = label;
    sp.style.color = "#9bb1d4";
    const inp = document.createElement("input");
    inp.type = "range";
    inp.min = String(min);
    inp.max = String(max);
    inp.step = String(step);
    inp.value = String(initial);
    inp.style.cssText = "width:84px;accent-color:#38bdf8;cursor:pointer;";
    const val = document.createElement("span");
    val.style.cssText = "font-family:ui-monospace,monospace;font-size:11px;color:#e2e8f0;min-width:28px;";
    val.textContent = Number(initial).toFixed(1);
    inp.addEventListener("input", () => {
      const v = parseFloat(inp.value);
      val.textContent = v.toFixed(1);
      onInput(v);
    });
    w.append(sp, inp, val);
    gSliders.appendChild(w);
    return w;
  };

  const slGravity = makeSlider("Gravity", 0.2, 2.5, 0.1, state.gravity, (v) => { state.gravity = v; });
  const slCohesion = makeSlider("Cohesion", 0.0, 2.5, 0.1, state.cohesion, (v) => { state.cohesion = v; });
  const slAlignment = makeSlider("Alignment", 0.0, 2.5, 0.1, state.alignment, (v) => { state.alignment = v; });
  const slSeparation = makeSlider("Separation", 0.0, 2.5, 0.1, state.separation, (v) => { state.separation = v; });

  const btnReset = document.createElement("button");
  btnReset.textContent = "Reset";
  btnReset.style.cssText = btnCss(false) + "margin-left:auto;";
  controls.appendChild(btnReset);

  root.append(stage, controls);
  container.appendChild(root);

  const ctx2d = canvas.getContext("2d", { alpha: false });
  let wasm = await instantiateWasm(ctx.wasmBytes ?? ctx.wasmUrl);
  wasm.init(SIM_W, SIM_H, state.count, state.mode);

  const syncButtons = () => {
    btnGalaxy.style.cssText = btnCss(state.mode === 0);
    btnBoids.style.cssText = btnCss(state.mode === 1);
    countButtons.forEach((b) => {
      b.style.cssText = btnCss(Number(b.dataset.n) === state.count);
    });
    btnAttract.style.cssText = btnCss(state.pointerTool > 0);
    btnRepulse.style.cssText = btnCss(state.pointerTool < 0);
    slGravity.style.display = state.mode === 0 ? "flex" : "none";
    slCohesion.style.display = state.mode === 1 ? "flex" : "none";
    slAlignment.style.display = state.mode === 1 ? "flex" : "none";
    slSeparation.style.display = state.mode === 1 ? "flex" : "none";
    bMode.textContent = state.mode === 0 ? "Twin-Galaxy SoA" : "Spatial-Hash Boids";
    bCount.textContent = `${state.count.toLocaleString()} ${state.mode === 0 ? "stars" : "boids"}`;
    bGpu.textContent = state.wgslLines > 0 ? `WGSL (${state.wgslLines}L) + PTX` : "WGSL + PTX";
  };
  syncButtons();

  btnGalaxy.addEventListener("click", () => {
    state.mode = 0;
    wasm.set_mode(0);
    syncButtons();
  });
  btnBoids.addEventListener("click", () => {
    state.mode = 1;
    wasm.set_mode(1);
    syncButtons();
  });
  countButtons.forEach((b) => {
    b.addEventListener("click", () => {
      state.count = Number(b.dataset.n);
      wasm.set_count(state.count);
      syncButtons();
    });
  });
  btnAttract.addEventListener("click", () => {
    state.pointerTool = 1;
    syncButtons();
  });
  btnRepulse.addEventListener("click", () => {
    state.pointerTool = -1;
    syncButtons();
  });
  btnReset.addEventListener("click", () => {
    wasm.reset();
  });

  // Pointer coordinate mapping (accounts for object-fit: contain letterboxing)
  const canvasCoords = (ev) => {
    const rect = canvas.getBoundingClientRect();
    const canvasAspect = SIM_W / SIM_H;
    const boxAspect = rect.width / rect.height;
    let drawW = rect.width;
    let drawH = rect.height;
    let offX = 0;
    let offY = 0;
    if (boxAspect > canvasAspect) {
      drawW = rect.height * canvasAspect;
      offX = (rect.width - drawW) * 0.5;
    } else {
      drawH = rect.width / canvasAspect;
      offY = (rect.height - drawH) * 0.5;
    }
    const x = ((ev.clientX - rect.left - offX) / drawW) * SIM_W;
    const y = ((ev.clientY - rect.top - offY) / drawH) * SIM_H;
    return [Math.max(0, Math.min(SIM_W, x)), Math.max(0, Math.min(SIM_H, y))];
  };

  let activeSign = 1;
  const onPointerDown = (ev) => {
    ev.preventDefault();
    canvas.setPointerCapture?.(ev.pointerId);
    state.pointerDown = true;
    activeSign = ev.button === 2 ? -state.pointerTool : state.pointerTool;
    const [x, y] = canvasCoords(ev);
    state.pointerX = x;
    state.pointerY = y;
    wasm.set_pointer(x, y, activeSign * 1.6);
  };
  const onPointerMove = (ev) => {
    if (!state.pointerDown) return;
    const [x, y] = canvasCoords(ev);
    state.pointerX = x;
    state.pointerY = y;
    wasm.set_pointer(x, y, activeSign * 1.6);
  };
  const onPointerUp = () => {
    state.pointerDown = false;
    wasm.set_pointer(state.pointerX, state.pointerY, 0.0);
  };
  const onContextMenu = (ev) => ev.preventDefault();

  canvas.addEventListener("pointerdown", onPointerDown);
  canvas.addEventListener("pointermove", onPointerMove);
  window.addEventListener("pointerup", onPointerUp);
  canvas.addEventListener("contextmenu", onContextMenu);

  // Render loop with live FPS & WASM step µs telemetry
  let lastTs = performance.now();
  let fpsAccum = 0;
  let fpsFrames = 0;
  let stepUsEma = 0;
  let cachedBuf = null;
  let cachedPtr = -1;
  let imgData = null;

  const tick = (now) => {
    if (destroyed) return;
    const dt = Math.min(0.033, Math.max(0.004, (now - lastTs) * 0.001));
    lastTs = now;

    const t0 = performance.now();
    if (state.mode === 0) {
      wasm.step_galaxy(dt, state.gravity);
    } else {
      wasm.step_boids(dt, state.cohesion, state.alignment, state.separation);
    }
    const ptr = wasm.render_rgba() >>> 0;
    const stepUs = (performance.now() - t0) * 1000;
    stepUsEma = stepUsEma === 0 ? stepUs : stepUsEma * 0.88 + stepUs * 0.12;

    if (cachedBuf !== wasm.memory.buffer || cachedPtr !== ptr) {
      cachedBuf = wasm.memory.buffer;
      cachedPtr = ptr;
      imgData = new ImageData(new Uint8ClampedArray(cachedBuf, ptr, SIM_W * SIM_H * 4), SIM_W, SIM_H);
    }
    ctx2d.putImageData(imgData, 0, 0);

    fpsAccum += dt;
    fpsFrames += 1;
    if (fpsAccum >= 0.35) {
      const fps = Math.round(fpsFrames / fpsAccum);
      bFps.textContent = `FPS ${fps}`;
      bStep.textContent = `WASM ${Math.round(stepUsEma).toLocaleString()} µs`;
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
        nextWasm.init(SIM_W, SIM_H, state.count, state.mode);
        wasm = nextWasm;
        cachedBuf = null;
        cachedPtr = -1;
      }
      syncButtons();
    },
  };
}
