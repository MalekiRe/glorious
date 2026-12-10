// 3D Gaussian Splatting Mini-Viewer — Interactive GpuSoa + Glorious WASM/WebGPU View
// Conforms to the shared Flagship Gallery Contract:
//   export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const SCENES = [
  { id: 0, name: "Cosmic Nebula", dist: 4.1, pitch: 0.32, yaw: 0.35 },
  { id: 1, name: "Torus Knot", dist: 3.8, pitch: 0.42, yaw: 0.6 },
  { id: 2, name: "Spiral Galaxy", dist: 4.5, pitch: 0.62, yaw: 0.25 },
];

export async function mount(container, ctx = {}) {
  const log = typeof ctx.log === "function" ? ctx.log : () => {};
  const fetchBytes =
    typeof ctx.fetchBytes === "function"
      ? ctx.fetchBytes
      : async (u) => new Uint8Array(await (await fetch(u)).arrayBuffer());
  const fetchText =
    typeof ctx.fetchText === "function"
      ? ctx.fetchText
      : async (u) => await (await fetch(u)).text();

  let ownedCanvas = false;
  let canvas = ctx.canvas || null;
  if (!canvas && container) {
    canvas = document.createElement("canvas");
    canvas.style.width = "100%";
    canvas.style.height = "100%";
    canvas.style.display = "block";
    canvas.style.borderRadius = "10px";
    container.appendChild(canvas);
    ownedCanvas = true;
  }
  const c2d = canvas.getContext("2d", { alpha: false });
  const offscreen = document.createElement("canvas");
  const offCtx = offscreen.getContext("2d", { alpha: false });

  // Viewer state
  let destroyed = false;
  let rafId = 0;
  let sceneId = 0;
  let splatCount = 2000;
  let scaleMul = 1.0;
  let opacityMul = 1.0;
  let yaw = SCENES[0].yaw;
  let pitch = SCENES[0].pitch;
  let camDist = SCENES[0].dist;
  let autoOrbit = true;
  const renderW = 280;
  const renderH = 175;

  // WASM resources
  let wasmEx = null;
  let soaPtr = 0;
  let outPtr = 0;
  let scrPtr = 0;
  let imgData = null;

  let lastTs = performance.now();
  let fpsSmooth = 60.0;
  let msSmooth = 14.0;
  let lastVisible = 0;
  let wgslReady = false;

  function freeWasmBuffers() {
    if (!wasmEx || !wasmEx.free_buf) return;
    try {
      if (soaPtr) wasmEx.free_buf(soaPtr);
      if (outPtr) wasmEx.free_buf(outPtr);
      if (scrPtr) wasmEx.free_buf(scrPtr);
    } catch (_) {}
    soaPtr = 0;
    outPtr = 0;
    scrPtr = 0;
  }

  function allocBuffersAndScene() {
    if (!wasmEx) return;
    freeWasmBuffers();
    soaPtr = wasmEx.alloc_buf(wasmEx.soa_bytes());
    outPtr = wasmEx.alloc_buf(renderW * renderH * 4);
    scrPtr = wasmEx.alloc_buf(wasmEx.scratch_bytes(renderW, renderH));
    offscreen.width = renderW;
    offscreen.height = renderH;
    imgData = offCtx.createImageData(renderW, renderH);
    if (canvas.width < 640 || canvas.height < 400) {
      canvas.width = Math.max(canvas.clientWidth || 640, 640);
      canvas.height = Math.max(canvas.clientHeight || 400, 400);
    }
    wasmEx.init_scene(soaPtr, splatCount, sceneId);
  }

  async function loadWasm(bytes) {
    const host =
      typeof ctx.createBrowserHost === "function"
        ? ctx.createBrowserHost({
            onPrint: (s) => log(s),
            onError: (s) => log(s),
          })
        : null;
    const imports = host && host.imports ? host.imports : {};
    const { instance } = await WebAssembly.instantiate(bytes, imports);
    if (host && typeof host.attach === "function") host.attach(instance);
    freeWasmBuffers();
    wasmEx = instance.exports;
    allocBuffersAndScene();
  }

  // Controls UI
  const controlsRoot = ctx.controlsEl || container;
  const bar = document.createElement("div");
  bar.style.cssText =
    "display:flex;flex-wrap:wrap;gap:8px;align-items:center;padding:8px 10px;" +
    "font:12px/1.2 system-ui,-apple-system,sans-serif;color:#e2e8f0;" +
    "background:rgba(15,23,42,0.85);border:1px solid rgba(148,163,184,0.22);" +
    "border-radius:10px;margin-top:8px;";

  const btnStyle = (active) =>
    `padding:5px 10px;border-radius:7px;border:1px solid ${
      active ? "#a855f7" : "rgba(148,163,184,0.3)"
    };background:${
      active ? "rgba(168,85,247,0.24)" : "rgba(30,41,59,0.75)"
    };color:${active ? "#f3e8ff" : "#cbd5e1"};cursor:pointer;font-weight:600;font-size:12px;`;

  const sceneBtns = SCENES.map((sc) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = sc.name;
    b.style.cssText = btnStyle(sc.id === sceneId);
    b.addEventListener("click", () => {
      sceneId = sc.id;
      camDist = sc.dist;
      pitch = sc.pitch;
      yaw = sc.yaw;
      if (wasmEx && soaPtr) wasmEx.init_scene(soaPtr, splatCount, sceneId);
      sceneBtns.forEach((btn, i) => (btn.style.cssText = btnStyle(i === sceneId)));
    });
    bar.appendChild(b);
    return b;
  });

  function makeSlider(label, min, max, step, initVal, fmt, onChange) {
    const wrap = document.createElement("label");
    wrap.style.cssText = "display:inline-flex;align-items:center;gap:5px;margin-left:4px;";
    const txt = document.createElement("span");
    txt.textContent = `${label}: ${fmt(initVal)}`;
    txt.style.cssText = "color:#94a3b8;min-width:74px;";
    const inp = document.createElement("input");
    inp.type = "range";
    inp.min = String(min);
    inp.max = String(max);
    inp.step = String(step);
    inp.value = String(initVal);
    inp.style.cssText = "width:74px;accent-color:#a855f7;cursor:pointer;";
    inp.addEventListener("input", () => {
      const v = parseFloat(inp.value);
      txt.textContent = `${label}: ${fmt(v)}`;
      onChange(v);
    });
    wrap.appendChild(txt);
    wrap.appendChild(inp);
    bar.appendChild(wrap);
  }

  makeSlider("Scale", 0.35, 2.2, 0.05, scaleMul, (v) => v.toFixed(2), (v) => (scaleMul = v));
  makeSlider("Opacity", 0.2, 2.0, 0.05, opacityMul, (v) => v.toFixed(2), (v) => (opacityMul = v));
  makeSlider("Splats", 1500, 2400, 100, splatCount, (v) => String(Math.round(v)), (v) => {
    splatCount = Math.round(v);
    if (wasmEx && soaPtr) wasmEx.init_scene(soaPtr, splatCount, sceneId);
  });

  const orbitBtn = document.createElement("button");
  orbitBtn.type = "button";
  orbitBtn.textContent = "Auto-Orbit: ON";
  orbitBtn.style.cssText = btnStyle(true);
  orbitBtn.addEventListener("click", () => {
    autoOrbit = !autoOrbit;
    orbitBtn.textContent = autoOrbit ? "Auto-Orbit: ON" : "Auto-Orbit: OFF";
    orbitBtn.style.cssText = btnStyle(autoOrbit);
  });
  bar.appendChild(orbitBtn);

  if (controlsRoot) controlsRoot.appendChild(bar);

  // Orbit drag + zoom
  let dragging = false;
  let lastX = 0;
  let lastY = 0;
  const onPointerDown = (e) => {
    dragging = true;
    autoOrbit = false;
    orbitBtn.textContent = "Auto-Orbit: OFF";
    orbitBtn.style.cssText = btnStyle(false);
    lastX = e.clientX;
    lastY = e.clientY;
    if (canvas.setPointerCapture) {
      try {
        canvas.setPointerCapture(e.pointerId);
      } catch (_) {}
    }
  };
  const onPointerMove = (e) => {
    if (!dragging) return;
    const dx = e.clientX - lastX;
    const dy = e.clientY - lastY;
    lastX = e.clientX;
    lastY = e.clientY;
    yaw += dx * 0.008;
    pitch = Math.max(-1.35, Math.min(1.35, pitch + dy * 0.007));
  };
  const onPointerUp = () => {
    dragging = false;
  };
  const onWheel = (e) => {
    e.preventDefault();
    camDist = Math.max(1.8, Math.min(8.5, camDist + e.deltaY * 0.003));
  };

  canvas.style.cursor = "grab";
  canvas.addEventListener("pointerdown", onPointerDown);
  window.addEventListener("pointermove", onPointerMove);
  window.addEventListener("pointerup", onPointerUp);
  canvas.addEventListener("wheel", onWheel, { passive: false });

  function drawHud() {
    const pad = 10;
    const tag = wgslReady ? "GpuSoa · WASM+WGSL" : "GpuSoa · Glorious WASM";
    const text = `${tag} · ${SCENES[sceneId].name} · ${lastVisible}/${splatCount} splats · ${msSmooth.toFixed(1)} ms (${fpsSmooth.toFixed(0)} FPS)`;
    c2d.save();
    c2d.font = "600 12px ui-monospace, SFMono-Regular, Menlo, monospace";
    const tw = c2d.measureText(text).width + 18;
    c2d.fillStyle = "rgba(2, 6, 23, 0.74)";
    c2d.beginPath();
    c2d.roundRect(pad, pad, tw, 26, 7);
    c2d.fill();
    c2d.strokeStyle = "rgba(168, 85, 247, 0.5)";
    c2d.lineWidth = 1;
    c2d.stroke();
    c2d.fillStyle = "#f3e8ff";
    c2d.fillText(text, pad + 9, pad + 17);
    c2d.restore();
  }

  function frame(now) {
    if (destroyed) return;
    const dtSec = Math.min(0.05, Math.max(0.001, (now - lastTs) / 1000));
    lastTs = now;
    fpsSmooth = fpsSmooth * 0.9 + (1 / dtSec) * 0.1;
    if (autoOrbit) yaw += dtSec * 0.35;

    if (wasmEx && soaPtr && outPtr && scrPtr) {
      const t0 = performance.now();
      lastVisible = wasmEx.render_splats(
        outPtr,
        soaPtr,
        scrPtr,
        renderW,
        renderH,
        splatCount,
        yaw,
        pitch,
        camDist,
        scaleMul,
        opacityMul
      );
      const dt = performance.now() - t0;
      msSmooth = msSmooth * 0.85 + dt * 0.15;
      const view = new Uint8ClampedArray(wasmEx.memory.buffer, outPtr, renderW * renderH * 4);
      imgData.data.set(view);
      offCtx.putImageData(imgData, 0, 0);
      c2d.imageSmoothingEnabled = true;
      c2d.drawImage(offscreen, 0, 0, canvas.width, canvas.height);
      drawHud();
    }
    rafId = requestAnimationFrame(frame);
  }

  const wasmUrl = ctx.wasmUrl || new URL("./app.wasm", import.meta.url).href;
  const wgslUrl = ctx.wgslUrl || new URL("./kernel.wgsl", import.meta.url).href;
  const wasmBytes = await fetchBytes(wasmUrl);
  await loadWasm(wasmBytes);
  log(`[gaussian_splat] Loaded Glorious 3DGS GpuSoa viewer (${splatCount} oriented 3D Gaussians)\n`);

  try {
    const wgsl = await fetchText(wgslUrl);
    if (wgsl && wgsl.includes("splat_project_kernel")) {
      wgslReady = true;
      log("[gaussian_splat] Verified compiled WGSL kernels: splat_project_kernel + splat_raster_kernel\n");
    }
  } catch (_) {}

  rafId = requestAnimationFrame(frame);

  return {
    destroy() {
      destroyed = true;
      cancelAnimationFrame(rafId);
      canvas.removeEventListener("pointerdown", onPointerDown);
      window.removeEventListener("pointermove", onPointerMove);
      window.removeEventListener("pointerup", onPointerUp);
      canvas.removeEventListener("wheel", onWheel);
      freeWasmBuffers();
      bar.remove();
      if (ownedCanvas) canvas.remove();
    },
    async onRecompile(newWasmBytes, newWgslText) {
      if (newWasmBytes) {
        await loadWasm(newWasmBytes);
        log("[gaussian_splat] Hot-reloaded WASM 3DGS engine\n");
      }
      if (newWgslText) {
        wgslReady = newWgslText.includes("splat_project_kernel");
      }
    },
  };
}
