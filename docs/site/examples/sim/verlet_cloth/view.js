// Interactive 60 FPS View for `verlet_cloth` (Tearable Cloth & Soft-Body Verlet Physics)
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
    cutMode: false,
    wind: 0.45,
    gravity: 1.0,
    stiffness: 7,
    dragging: false,
    slicingNow: false,
    prevX: 0,
    prevY: 0,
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
    "background:#070b16;border:1px solid rgba(110,165,255,0.18);border-radius:10px;overflow:hidden;",
  ].join("");

  const canvas = document.createElement("canvas");
  canvas.width = SIM_W;
  canvas.height = SIM_H;
  canvas.style.cssText = "width:100%;height:100%;object-fit:contain;display:block;cursor:grab;touch-action:none;";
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
  const bLinks = makeBadge("2,536 links");
  const bTorn = makeBadge("0 torn");
  const bGpu = makeBadge("WGSL + PTX");

  const hint = document.createElement("div");
  hint.style.cssText = [
    "position:absolute;bottom:10px;right:12px;pointer-events:none;",
    "font-size:11px;color:rgba(205,224,255,0.7);background:rgba(5,9,20,0.68);",
    "padding:3px 8px;border-radius:6px;border:1px solid rgba(120,175,255,0.14);",
  ].join("");
  hint.textContent = "Left-drag: grab & stretch cloth · Shift-drag / Right-drag: knife cut";
  stage.appendChild(hint);

  // Controls panel
  const controls = document.createElement("div");
  controls.style.cssText = [
    "display:flex;flex-wrap:wrap;align-items:center;gap:10px;padding:10px 12px;",
    "background:rgba(13,20,38,0.9);border:1px solid rgba(120,175,255,0.16);border-radius:10px;font-size:12px;",
  ].join("");

  const btnCss = (active, accent = "#2563eb") => [
    "cursor:pointer;border-radius:7px;padding:5px 11px;font-size:12px;font-weight:600;transition:all 120ms;",
    active
      ? `background:${accent};color:#fff;border:1px solid rgba(255,255,255,0.45);box-shadow:0 0 12px ${accent}66;`
      : "background:rgba(255,255,255,0.05);color:#c2d3ec;border:1px solid rgba(148,163,184,0.22);",
  ].join("");

  const btnGrab = document.createElement("button");
  btnGrab.textContent = "Grab Mode";
  const btnCut = document.createElement("button");
  btnCut.textContent = "Cut Mode";

  const makeSlider = (label, min, max, step, initial, fmt, onInput) => {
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
    val.style.cssText = "font-family:ui-monospace,monospace;font-size:11px;color:#e2e8f0;min-width:34px;";
    val.textContent = fmt(initial);
    inp.addEventListener("input", () => {
      const v = parseFloat(inp.value);
      val.textContent = fmt(v);
      onInput(v);
    });
    w.append(sp, inp, val);
    return w;
  };

  let wasm = await instantiateWasm(ctx.wasmBytes ?? ctx.wasmUrl);
  wasm.init(SIM_W, SIM_H);
  wasm.set_stiffness(state.stiffness);

  const slWind = makeSlider("Wind", -2.0, 2.0, 0.05, state.wind, (v) => v.toFixed(2), (v) => { state.wind = v; });
  const slGravity = makeSlider("Gravity", 0.0, 2.5, 0.05, state.gravity, (v) => v.toFixed(2), (v) => { state.gravity = v; });
  const slStiff = makeSlider("Stiffness", 2, 14, 1, state.stiffness, (v) => `${Math.round(v)}x`, (v) => {
    state.stiffness = Math.round(v);
    wasm.set_stiffness(state.stiffness);
  });

  const btnReset = document.createElement("button");
  btnReset.textContent = "Reset Curtain";
  btnReset.style.cssText = btnCss(false) + "margin-left:auto;";

  controls.append(btnGrab, btnCut, slWind, slGravity, slStiff, btnReset);
  root.append(stage, controls);
  container.appendChild(root);

  const ctx2d = canvas.getContext("2d", { alpha: false });

  const syncUi = () => {
    btnGrab.style.cssText = btnCss(!state.cutMode, "#2563eb");
    btnCut.style.cssText = btnCss(state.cutMode, "#e11d48");
    canvas.style.cursor = state.cutMode ? "crosshair" : (state.dragging ? "grabbing" : "grab");
    bGpu.textContent = state.wgslLines > 0 ? `WGSL (${state.wgslLines}L) + PTX` : "WGSL + PTX";
  };
  syncUi();

  btnGrab.addEventListener("click", () => {
    state.cutMode = false;
    syncUi();
  });
  btnCut.addEventListener("click", () => {
    state.cutMode = true;
    wasm.release();
    syncUi();
  });
  btnReset.addEventListener("click", () => {
    wasm.reset();
    wasm.set_stiffness(state.stiffness);
  });

  const toCanvas = (ev) => {
    const rect = canvas.getBoundingClientRect();
    const aspect = SIM_W / SIM_H;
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
    const x = ((ev.clientX - rect.left - offX) / drawW) * SIM_W;
    const y = ((ev.clientY - rect.top - offY) / drawH) * SIM_H;
    return [Math.max(0, Math.min(SIM_W, x)), Math.max(0, Math.min(SIM_H, y))];
  };

  const onPointerDown = (ev) => {
    ev.preventDefault();
    canvas.setPointerCapture?.(ev.pointerId);
    const [x, y] = toCanvas(ev);
    state.dragging = true;
    state.slicingNow = state.cutMode || ev.shiftKey || ev.button === 2;
    state.prevX = x;
    state.prevY = y;
    if (state.slicingNow) {
      wasm.cut(x, y, x + 0.5, y + 0.5);
    } else {
      wasm.grab(x, y);
    }
    syncUi();
  };
  const onPointerMove = (ev) => {
    if (!state.dragging) return;
    const [x, y] = toCanvas(ev);
    if (state.slicingNow || ev.shiftKey) {
      wasm.cut(state.prevX, state.prevY, x, y);
    } else {
      wasm.grab(x, y);
    }
    state.prevX = x;
    state.prevY = y;
  };
  const onPointerUp = () => {
    state.dragging = false;
    state.slicingNow = false;
    wasm.release();
    syncUi();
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
    const dt = Math.min(0.02, Math.max(0.004, (now - lastTs) * 0.001));
    lastTs = now;

    const t0 = performance.now();
    wasm.step(dt, state.wind, state.gravity);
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
      bLinks.textContent = `${wasm.get_active_links().toLocaleString()} links`;
      bTorn.textContent = `${wasm.get_torn_links().toLocaleString()} torn`;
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
        nextWasm.init(SIM_W, SIM_H);
        nextWasm.set_stiffness(state.stiffness);
        wasm = nextWasm;
        cachedBuf = null;
        cachedPtr = -1;
      }
      syncUi();
    },
  };
}
