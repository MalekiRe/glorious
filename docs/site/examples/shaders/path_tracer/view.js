// Progressive Monte Carlo Cornell Box Path Tracer — Interactive WebGPU + Glorious WASM View
// Conforms to the shared Flagship Gallery Contract:
//   export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const VIEWS = [
  { name: "Front", yaw: 0.0, pitch: 0.0 },
  { name: "Angled", yaw: 0.24, pitch: 0.08 },
  { name: "Low Hero", yaw: -0.18, pitch: -0.14 },
];

function patchWgslForDevice(wgslText, hasSubgroups) {
  if (!wgslText) return null;
  if (hasSubgroups) return `enable subgroups;\n${wgslText}`;
  if (/\bsub_lid\b/.test(wgslText.split("fn path_trace_kernel")[1]?.split("{")[1] || "")) {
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
      compute: { module: shaderModule, entryPoint: "path_trace_kernel" },
    });
    const outBytes = w * h * 4;
    const accBytes = w * h * 12;
    const outBuf = device.createBuffer({
      size: outBytes,
      usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC,
    });
    const accBuf = device.createBuffer({
      size: accBytes,
      usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST,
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
        { binding: 1, resource: { buffer: accBuf } },
        { binding: 2, resource: { buffer: paramStorage } },
        { binding: 3, resource: { buffer: uniformBuf } },
      ],
    });
    return {
      device,
      pipeline,
      bindGroup,
      outBuf,
      accBuf,
      readBuf,
      paramStorage,
      uniformBuf,
      w,
      h,
      busy: false,
      destroy() {
        try {
          outBuf.destroy();
          accBuf.destroy();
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

  // Path tracer state
  let destroyed = false;
  let rafId = 0;
  let paused = false;
  let roughness = 0.22;
  let metallic = 0.88;
  let maxBounces = 4;
  let camYaw = 0.0;
  let camPitch = 0.0;
  let spp = 0;
  const renderW = 200;
  const renderH = 160;

  // WASM buffers
  let wasmEx = null;
  let outPtr = 0;
  let accPtr = 0;
  let imgData = null;

  // WebGPU optional backend
  let gpu = null;
  let useWebGPU = false;

  let msSmooth = 28.0;
  let lastTs = performance.now();
  let sppPerSec = 30.0;

  function freeWasmBuffers() {
    if (!wasmEx || !wasmEx.free_buf) return;
    try {
      if (outPtr) wasmEx.free_buf(outPtr);
      if (accPtr) wasmEx.free_buf(accPtr);
    } catch (_) {}
    outPtr = 0;
    accPtr = 0;
  }

  function resetAccumulation() {
    spp = 0;
    if (wasmEx && accPtr) {
      wasmEx.reset_accum(accPtr, renderW, renderH);
    }
  }

  function allocBuffers() {
    if (!wasmEx) return;
    freeWasmBuffers();
    outPtr = wasmEx.alloc_buf(renderW * renderH * 4);
    accPtr = wasmEx.alloc_buf(renderW * renderH * 12);
    offscreen.width = renderW;
    offscreen.height = renderH;
    imgData = offCtx.createImageData(renderW, renderH);
    if (canvas.width < 600 || canvas.height < 480) {
      canvas.width = Math.max(canvas.clientWidth || 640, 640);
      canvas.height = Math.max(canvas.clientHeight || 480, 480);
    }
    resetAccumulation();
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
    allocBuffers();
  }

  async function tryAttachWebGPU(text) {
    if (gpu) {
      gpu.destroy();
      gpu = null;
    }
    const g = await initWebGPU(text, 400, 320);
    if (g && !destroyed) {
      gpu = g;
      useWebGPU = true;
      spp = 0;
      updateBackendBadge();
      log("[path_tracer] WebGPU compute pipeline ready (Glorious kernel.wgsl @ 400×320)\n");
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
      active ? "#f59e0b" : "rgba(148,163,184,0.3)"
    };background:${
      active ? "rgba(245,158,11,0.24)" : "rgba(30,41,59,0.75)"
    };color:${active ? "#fef3c7" : "#cbd5e1"};cursor:pointer;font-weight:600;font-size:12px;`;

  function makeSlider(label, min, max, step, initVal, fmt, onChange) {
    const wrap = document.createElement("label");
    wrap.style.cssText = "display:inline-flex;align-items:center;gap:5px;margin-left:2px;";
    const txt = document.createElement("span");
    txt.textContent = `${label}: ${fmt(initVal)}`;
    txt.style.cssText = "color:#94a3b8;min-width:86px;";
    const inp = document.createElement("input");
    inp.type = "range";
    inp.min = String(min);
    inp.max = String(max);
    inp.step = String(step);
    inp.value = String(initVal);
    inp.style.cssText = "width:74px;accent-color:#f59e0b;cursor:pointer;";
    inp.addEventListener("input", () => {
      const v = parseFloat(inp.value);
      txt.textContent = `${label}: ${fmt(v)}`;
      onChange(v);
      resetAccumulation();
    });
    wrap.appendChild(txt);
    wrap.appendChild(inp);
    bar.appendChild(wrap);
  }

  makeSlider("Roughness", 0.0, 1.0, 0.02, roughness, (v) => v.toFixed(2), (v) => (roughness = v));
  makeSlider("Metallic", 0.0, 1.0, 0.02, metallic, (v) => v.toFixed(2), (v) => (metallic = v));
  makeSlider("Bounces", 1, 6, 1, maxBounces, (v) => String(Math.round(v)), (v) => (maxBounces = Math.round(v)));

  const resetBtn = document.createElement("button");
  resetBtn.type = "button";
  resetBtn.textContent = "Reset Accumulation";
  resetBtn.style.cssText = btnStyle(true);
  resetBtn.addEventListener("click", () => resetAccumulation());
  bar.appendChild(resetBtn);

  const pauseBtn = document.createElement("button");
  pauseBtn.type = "button";
  pauseBtn.textContent = "Pause";
  pauseBtn.style.cssText = btnStyle(false);
  pauseBtn.addEventListener("click", () => {
    paused = !paused;
    pauseBtn.textContent = paused ? "Resume" : "Pause";
    pauseBtn.style.cssText = btnStyle(paused);
  });
  bar.appendChild(pauseBtn);

  VIEWS.forEach((vw) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = vw.name;
    b.style.cssText = btnStyle(false);
    b.addEventListener("click", () => {
      camYaw = vw.yaw;
      camPitch = vw.pitch;
      resetAccumulation();
    });
    bar.appendChild(b);
  });

  const backendBtn = document.createElement("button");
  backendBtn.type = "button";
  function updateBackendBadge() {
    backendBtn.textContent = useWebGPU && gpu ? "Backend: WebGPU" : "Backend: WASM";
    backendBtn.style.cssText = btnStyle(useWebGPU && !!gpu);
  }
  backendBtn.addEventListener("click", () => {
    if (gpu) {
      useWebGPU = !useWebGPU;
      resetAccumulation();
      updateBackendBadge();
    }
  });
  updateBackendBadge();
  bar.appendChild(backendBtn);

  if (controlsRoot) controlsRoot.appendChild(bar);

  // Subtle camera orbit drag (clamped to front of Cornell Box so you never clip behind walls)
  let dragging = false;
  let lastX = 0;
  let lastY = 0;
  const onPointerDown = (e) => {
    dragging = true;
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
    camYaw = Math.max(-0.42, Math.min(0.42, camYaw + dx * 0.004));
    camPitch = Math.max(-0.24, Math.min(0.24, camPitch + dy * 0.004));
    resetAccumulation();
  };
  const onPointerUp = () => {
    dragging = false;
  };

  canvas.style.cursor = "grab";
  canvas.addEventListener("pointerdown", onPointerDown);
  window.addEventListener("pointermove", onPointerMove);
  window.addEventListener("pointerup", onPointerUp);

  function drawHud(modeLabel, w, h) {
    const pad = 10;
    const text = `${modeLabel} · ${w}×${h} · ${spp} SPP · ${sppPerSec.toFixed(0)} SPP/s · ${maxBounces} bounces · ${msSmooth.toFixed(1)} ms`;
    c2d.save();
    c2d.font = "600 12px ui-monospace, SFMono-Regular, Menlo, monospace";
    const tw = c2d.measureText(text).width + 18;
    c2d.fillStyle = "rgba(2, 6, 23, 0.74)";
    c2d.beginPath();
    c2d.roundRect(pad, pad, tw, 26, 7);
    c2d.fill();
    c2d.strokeStyle = "rgba(245, 158, 11, 0.52)";
    c2d.lineWidth = 1;
    c2d.stroke();
    c2d.fillStyle = "#fef3c7";
    c2d.fillText(text, pad + 9, pad + 17);
    c2d.restore();
  }

  async function stepWebGPU() {
    if (!gpu || gpu.busy) return;
    gpu.busy = true;
    try {
      const t0 = performance.now();
      spp += 1;
      const paramsF32 = new Float32Array([spp, roughness, metallic, maxBounces, camYaw, camPitch, 0, 0]);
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
      drawHud("WebGPU WGSL", gpu.w, gpu.h);
    } catch (_) {
      useWebGPU = false;
      spp = 0;
      updateBackendBadge();
    } finally {
      if (gpu) gpu.busy = false;
    }
  }

  function stepWasm() {
    if (!wasmEx || !outPtr || !accPtr) return;
    if (offscreen.width !== renderW || offscreen.height !== renderH) {
      offscreen.width = renderW;
      offscreen.height = renderH;
      imgData = offCtx.createImageData(renderW, renderH);
    }
    const t0 = performance.now();
    spp += 1;
    wasmEx.trace_sample(
      outPtr,
      accPtr,
      renderW,
      renderH,
      spp,
      roughness,
      metallic,
      maxBounces,
      camYaw,
      camPitch
    );
    const dt = performance.now() - t0;
    msSmooth = msSmooth * 0.85 + dt * 0.15;
    const view = new Uint8ClampedArray(wasmEx.memory.buffer, outPtr, renderW * renderH * 4);
    imgData.data.set(view);
    offCtx.putImageData(imgData, 0, 0);
    c2d.imageSmoothingEnabled = true;
    c2d.drawImage(offscreen, 0, 0, canvas.width, canvas.height);
    drawHud("Glorious WASM", renderW, renderH);
  }

  function frame(now) {
    if (destroyed) return;
    const dtSec = Math.min(0.1, Math.max(0.001, (now - lastTs) / 1000));
    lastTs = now;
    if (!paused) {
      sppPerSec = sppPerSec * 0.9 + (1 / dtSec) * 0.1;
      if (useWebGPU && gpu) {
        stepWebGPU();
      } else {
        stepWasm();
      }
    }
    rafId = requestAnimationFrame(frame);
  }

  const wasmUrl = ctx.wasmUrl || new URL("./app.wasm", import.meta.url).href;
  const wgslUrl = ctx.wgslUrl || new URL("./kernel.wgsl", import.meta.url).href;
  const wasmBytes = await fetchBytes(wasmUrl);
  await loadWasm(wasmBytes);
  log("[path_tracer] Loaded Glorious Monte Carlo Cornell Box path tracer (NEE + ACES)\n");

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
      if (gpu) {
        gpu.destroy();
        gpu = null;
      }
      freeWasmBuffers();
      bar.remove();
      if (ownedCanvas) canvas.remove();
    },
    async onRecompile(newWasmBytes, newWgslText) {
      if (newWasmBytes) {
        await loadWasm(newWasmBytes);
        log("[path_tracer] Hot-reloaded WASM path tracer\n");
      }
      if (newWgslText) {
        await tryAttachWebGPU(newWgslText);
      }
    },
  };
}
