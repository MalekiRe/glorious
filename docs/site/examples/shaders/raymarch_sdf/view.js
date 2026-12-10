// Raymarched SDF Fractal Cathedral — Interactive WebGPU + Glorious WASM View
// Conforms to the shared Flagship Gallery Contract:
//   export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const PRESETS = [
  { id: 0, name: "Cathedral", dist: 3.6, pitch: 0.16, yaw: 0.45 },
  { id: 1, name: "Mandelbulb", dist: 2.85, pitch: 0.25, yaw: 0.7 },
  { id: 2, name: "Crystal", dist: 3.2, pitch: 0.22, yaw: 0.55 },
];

const RESOLUTIONS = [
  { label: "160×100 (Turbo)", w: 160, h: 100 },
  { label: "220×138 (60 FPS)", w: 220, h: 138 },
  { label: "320×200 (Crisp)", w: 320, h: 200 },
];

function patchWgslForDevice(wgslText, hasSubgroups) {
  if (!wgslText) return null;
  if (hasSubgroups) return `enable subgroups;\n${wgslText}`;
  // Glorious WGSL emitter includes subgroup builtins in the entry signature;
  // when unused and the adapter lacks `subgroups`, strip those two params.
  if (/\bsub_lid\b/.test(wgslText.split("fn raymarch_sdf_kernel")[1]?.split("{")[1] || "")) {
    return null;
  }
  return wgslText
    .replace(/,\s*@builtin\(subgroup_invocation_id\)\s+sub_lid:\s*u32/g, "")
    .replace(/,\s*@builtin\(subgroup_size\)\s+sub_sz:\s*u32/g, "");
}

async function initWebGPU(wgslText, w, h) {
  if (typeof navigator === "undefined" || !navigator.gpu || !wgslText) return null;
  try {
    const adapter = await navigator.gpu.requestAdapter();
    if (!adapter) return null;
    const hasSubgroups = adapter.features && adapter.features.has("subgroups");
    const patched = patchWgslForDevice(wgslText, hasSubgroups);
    if (!patched) return null;
    const device = await adapter.requestDevice(
      hasSubgroups ? { requiredFeatures: ["subgroups"] } : {}
    );
    const shaderModule = device.createShaderModule({ code: patched });
    if (shaderModule.getCompilationInfo) {
      const info = await shaderModule.getCompilationInfo();
      if (info.messages.some((m) => m.type === "error")) {
        device.destroy();
        return null;
      }
    }
    const pipeline = await device.createComputePipelineAsync({
      layout: "auto",
      compute: { module: shaderModule, entryPoint: "raymarch_sdf_kernel" },
    });
    const outBytes = w * h * 4;
    const outBuf = device.createBuffer({
      size: outBytes,
      usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC,
    });
    const readBuf = device.createBuffer({
      size: outBytes,
      usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST,
    });
    const paramStorage = device.createBuffer({
      size: 64,
      usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST,
    });
    const uniformBuf = device.createBuffer({
      size: 16,
      usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
    });
    const bindGroup = device.createBindGroup({
      layout: pipeline.getBindGroupLayout(0),
      entries: [
        { binding: 0, resource: { buffer: outBuf } },
        { binding: 1, resource: { buffer: paramStorage } },
        { binding: 2, resource: { buffer: uniformBuf } },
      ],
    });
    return {
      device,
      pipeline,
      bindGroup,
      outBuf,
      readBuf,
      paramStorage,
      uniformBuf,
      w,
      h,
      busy: false,
      destroy() {
        try {
          outBuf.destroy();
          readBuf.destroy();
          paramStorage.destroy();
          uniformBuf.destroy();
          device.destroy();
        } catch (_) {}
      },
    };
  } catch (_) {
    return null;
  }
}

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

  // Canvas setup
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

  // Offscreen blit canvas for smooth scaling
  const offscreen = document.createElement("canvas");
  const offCtx = offscreen.getContext("2d", { alpha: false });

  // State
  let destroyed = false;
  let rafId = 0;
  let preset = 0;
  let resIdx = 1;
  let renderW = RESOLUTIONS[resIdx].w;
  let renderH = RESOLUTIONS[resIdx].h;
  let yaw = PRESETS[0].yaw;
  let pitch = PRESETS[0].pitch;
  let camDist = PRESETS[0].dist;
  let glowAmt = 1.0;
  let speed = 1.0;
  let autoOrbit = true;
  let simTime = 0.0;
  let useWebGPU = false;

  // WASM state
  let wasmInst = null;
  let wasmEx = null;
  let wasmBufPtr = 0;
  let wasmBufBytes = 0;
  let imgData = null;

  // WebGPU state
  let wgslSource = "";
  let gpu = null;

  // FPS tracking
  let lastFrameTs = performance.now();
  let fpsSmooth = 60.0;
  let msSmooth = 16.0;

  function ensureWasmBuffer(w, h) {
    renderW = w;
    renderH = h;
    offscreen.width = w;
    offscreen.height = h;
    imgData = offCtx.createImageData(w, h);
    if (canvas.width < w * 2 || canvas.height < h * 2) {
      canvas.width = Math.max(canvas.clientWidth || 640, 640);
      canvas.height = Math.max(canvas.clientHeight || 400, 400);
    }
    if (!wasmEx) return;
    const need = w * h * 4;
    if (wasmBufPtr && wasmBufBytes === need) return;
    if (wasmBufPtr && wasmEx.free_buf) wasmEx.free_buf(wasmBufPtr);
    wasmBufPtr = wasmEx.alloc_buf(need);
    wasmBufBytes = need;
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
    if (wasmBufPtr && wasmEx && wasmEx.free_buf) {
      try {
        wasmEx.free_buf(wasmBufPtr);
      } catch (_) {}
    }
    wasmInst = instance;
    wasmEx = instance.exports;
    wasmBufPtr = 0;
    wasmBufBytes = 0;
    ensureWasmBuffer(renderW, renderH);
  }

  async function tryAttachWebGPU(text) {
    if (gpu) {
      gpu.destroy();
      gpu = null;
    }
    wgslSource = text || "";
    const g = await initWebGPU(wgslSource, 480, 300);
    if (g && !destroyed) {
      gpu = g;
      useWebGPU = true;
      updateBackendBadge();
      log("[raymarch_sdf] WebGPU compute pipeline ready (Glorious kernel.wgsl @ 480×300)\n");
    } else {
      useWebGPU = false;
      updateBackendBadge();
    }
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
      active ? "#38bdf8" : "rgba(148,163,184,0.3)"
    };background:${
      active ? "rgba(56,189,248,0.22)" : "rgba(30,41,59,0.75)"
    };color:${active ? "#e0f2fe" : "#cbd5e1"};cursor:pointer;font-weight:600;font-size:12px;`;

  const presetBtns = PRESETS.map((p) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = p.name;
    b.style.cssText = btnStyle(p.id === preset);
    b.addEventListener("click", () => {
      preset = p.id;
      camDist = p.dist;
      pitch = p.pitch;
      yaw = p.yaw;
      presetBtns.forEach((btn, i) => (btn.style.cssText = btnStyle(i === preset)));
    });
    bar.appendChild(b);
    return b;
  });

  function makeSlider(label, min, max, step, initVal, onChange) {
    const wrap = document.createElement("label");
    wrap.style.cssText = "display:inline-flex;align-items:center;gap:5px;margin-left:4px;";
    const txt = document.createElement("span");
    txt.textContent = `${label}: ${initVal.toFixed(2)}`;
    txt.style.cssText = "color:#94a3b8;min-width:68px;";
    const inp = document.createElement("input");
    inp.type = "range";
    inp.min = String(min);
    inp.max = String(max);
    inp.step = String(step);
    inp.value = String(initVal);
    inp.style.cssText = "width:74px;accent-color:#38bdf8;cursor:pointer;";
    inp.addEventListener("input", () => {
      const v = parseFloat(inp.value);
      txt.textContent = `${label}: ${v.toFixed(2)}`;
      onChange(v);
    });
    wrap.appendChild(txt);
    wrap.appendChild(inp);
    bar.appendChild(wrap);
  }

  makeSlider("Glow", 0.0, 2.5, 0.05, glowAmt, (v) => (glowAmt = v));
  makeSlider("Speed", 0.0, 2.5, 0.05, speed, (v) => (speed = v));

  const resSel = document.createElement("select");
  resSel.style.cssText =
    "padding:4px 8px;border-radius:7px;background:#1e293b;color:#e2e8f0;" +
    "border:1px solid rgba(148,163,184,0.3);font-size:12px;cursor:pointer;";
  RESOLUTIONS.forEach((r, i) => {
    const opt = document.createElement("option");
    opt.value = String(i);
    opt.textContent = r.label;
    if (i === resIdx) opt.selected = true;
    resSel.appendChild(opt);
  });
  resSel.addEventListener("change", () => {
    resIdx = parseInt(resSel.value, 10) || 0;
    ensureWasmBuffer(RESOLUTIONS[resIdx].w, RESOLUTIONS[resIdx].h);
  });
  bar.appendChild(resSel);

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

  const backendBtn = document.createElement("button");
  backendBtn.type = "button";
  backendBtn.style.cssText = btnStyle(false);
  function updateBackendBadge() {
    backendBtn.textContent = useWebGPU && gpu ? "Backend: WebGPU" : "Backend: WASM";
    backendBtn.style.cssText = btnStyle(useWebGPU && !!gpu);
    backendBtn.title = gpu
      ? "Click to toggle between Glorious WebGPU (WGSL) and Glorious WASM"
      : "Running Glorious WASM (WebGPU unavailable in this browser)";
  }
  backendBtn.addEventListener("click", () => {
    if (gpu) {
      useWebGPU = !useWebGPU;
      updateBackendBadge();
    }
  });
  updateBackendBadge();
  bar.appendChild(backendBtn);

  if (controlsRoot) controlsRoot.appendChild(bar);

  // Orbit drag & zoom interactions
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
    pitch = Math.max(-1.05, Math.min(1.15, pitch + dy * 0.007));
  };
  const onPointerUp = () => {
    dragging = false;
  };
  const onWheel = (e) => {
    e.preventDefault();
    camDist = Math.max(1.6, Math.min(7.5, camDist + e.deltaY * 0.003));
  };

  canvas.style.cursor = "grab";
  canvas.addEventListener("pointerdown", onPointerDown);
  window.addEventListener("pointermove", onPointerMove);
  window.addEventListener("pointerup", onPointerUp);
  canvas.addEventListener("wheel", onWheel, { passive: false });

  function drawHud(modeLabel, w, h, ms) {
    const pad = 10;
    const text = `${modeLabel} · ${PRESETS[preset].name} · ${w}×${h} · ${fpsSmooth.toFixed(0)} FPS (${ms.toFixed(1)} ms)`;
    c2d.save();
    c2d.font = "600 12px ui-monospace, SFMono-Regular, Menlo, monospace";
    const tw = c2d.measureText(text).width + 18;
    c2d.fillStyle = "rgba(2, 6, 23, 0.72)";
    c2d.beginPath();
    c2d.roundRect(pad, pad, tw, 26, 7);
    c2d.fill();
    c2d.strokeStyle = "rgba(56, 189, 248, 0.45)";
    c2d.lineWidth = 1;
    c2d.stroke();
    c2d.fillStyle = "#e0f2fe";
    c2d.fillText(text, pad + 9, pad + 17);
    c2d.restore();
  }

  async function renderWebGPUFrame() {
    if (!gpu || gpu.busy) return false;
    gpu.busy = true;
    try {
      const t0 = performance.now();
      const paramsF32 = new Float32Array([simTime, yaw, pitch, camDist, glowAmt, preset, speed, 0]);
      const uniformU32 = new Uint32Array([gpu.w, gpu.h, 0, 0]);
      gpu.device.queue.writeBuffer(gpu.paramStorage, 0, paramsF32);
      gpu.device.queue.writeBuffer(gpu.uniformBuf, 0, uniformU32);
      const enc = gpu.device.createCommandEncoder();
      const pass = enc.beginComputePass();
      pass.setPipeline(gpu.pipeline);
      pass.setBindGroup(0, gpu.bindGroup);
      pass.dispatchWorkgroups(Math.ceil((gpu.w * gpu.h) / 64));
      pass.end();
      enc.copyBufferToBuffer(gpu.outBuf, 0, gpu.readBuf, 0, gpu.w * gpu.h * 4);
      gpu.device.queue.submit([enc.finish()]);
      await gpu.readBuf.mapAsync(GPUMapMode.READ);
      const copy = new Uint8ClampedArray(gpu.readBuf.getMappedRange().slice(0));
      gpu.readBuf.unmap();
      if (offscreen.width !== gpu.w || offscreen.height !== gpu.h) {
        offscreen.width = gpu.w;
        offscreen.height = gpu.h;
        imgData = offCtx.createImageData(gpu.w, gpu.h);
      }
      imgData.data.set(copy);
      offCtx.putImageData(imgData, 0, 0);
      c2d.imageSmoothingEnabled = true;
      c2d.drawImage(offscreen, 0, 0, canvas.width, canvas.height);
      const dt = performance.now() - t0;
      msSmooth = msSmooth * 0.85 + dt * 0.15;
      drawHud("WebGPU WGSL", gpu.w, gpu.h, msSmooth);
      return true;
    } catch (_) {
      useWebGPU = false;
      updateBackendBadge();
      return false;
    } finally {
      if (gpu) gpu.busy = false;
    }
  }

  function renderWasmFrame() {
    if (!wasmEx || !wasmBufPtr) return;
    if (offscreen.width !== renderW || offscreen.height !== renderH) {
      offscreen.width = renderW;
      offscreen.height = renderH;
      imgData = offCtx.createImageData(renderW, renderH);
    }
    const t0 = performance.now();
    wasmEx.render_frame(
      wasmBufPtr,
      renderW,
      renderH,
      simTime,
      yaw,
      pitch,
      camDist,
      glowAmt,
      preset
    );
    const dt = performance.now() - t0;
    const view = new Uint8ClampedArray(wasmEx.memory.buffer, wasmBufPtr, renderW * renderH * 4);
    imgData.data.set(view);
    offCtx.putImageData(imgData, 0, 0);
    c2d.imageSmoothingEnabled = true;
    c2d.drawImage(offscreen, 0, 0, canvas.width, canvas.height);
    msSmooth = msSmooth * 0.85 + dt * 0.15;
    drawHud("Glorious WASM", renderW, renderH, msSmooth);
  }

  function frame(now) {
    if (destroyed) return;
    const dtSec = Math.min(0.05, Math.max(0.001, (now - lastFrameTs) / 1000));
    lastFrameTs = now;
    fpsSmooth = fpsSmooth * 0.9 + (1 / dtSec) * 0.1;
    simTime += dtSec * speed;
    if (autoOrbit) yaw += dtSec * 0.28 * speed;

    if (useWebGPU && gpu) {
      renderWebGPUFrame();
    } else {
      renderWasmFrame();
    }
    rafId = requestAnimationFrame(frame);
  }

  // Initial load
  const wasmUrl = ctx.wasmUrl || new URL("./app.wasm", import.meta.url).href;
  const wgslUrl = ctx.wgslUrl || new URL("./kernel.wgsl", import.meta.url).href;

  const wasmBytes = await fetchBytes(wasmUrl);
  await loadWasm(wasmBytes);
  log("[raymarch_sdf] Loaded Glorious WASM SDF raymarcher (3 presets, ACES filmic)\n");

  try {
    const wgsl = await fetchText(wgslUrl);
    await tryAttachWebGPU(wgsl);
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
      if (gpu) {
        gpu.destroy();
        gpu = null;
      }
      if (wasmBufPtr && wasmEx && wasmEx.free_buf) {
        try {
          wasmEx.free_buf(wasmBufPtr);
        } catch (_) {}
        wasmBufPtr = 0;
      }
      bar.remove();
      if (ownedCanvas) canvas.remove();
    },
    async onRecompile(newWasmBytes, newWgslText) {
      if (newWasmBytes) {
        await loadWasm(newWasmBytes);
        log("[raymarch_sdf] Hot-reloaded WASM module\n");
      }
      if (newWgslText) {
        await tryAttachWebGPU(newWgslText);
      }
    },
  };
}
