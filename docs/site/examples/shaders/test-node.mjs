#!/usr/bin/env node
// CPU-only Node.js smoke & correctness suite for all 3 WebGPU + WASM shader flagships.
// Verifies:
//   1. manifest.json schema, paths, and existence of all artifacts
//   2. `node --check` syntax validation on all 3 view.js modules
//   3. Non-empty, structurally valid WGSL (`@compute`, expected kernel entry) & PTX (`.version`, `.target sm_86`, `.visible .entry`)
//   4. Live WebAssembly instantiation & pixel-level framebuffer assertions for all 3 demos

import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const EXAMPLES_DIR = path.resolve(__dirname, "..");

let passed = 0;
let failed = 0;

function ok(msg) {
  passed += 1;
  console.log(`  [PASS] ${msg}`);
}

function fail(msg) {
  failed += 1;
  console.error(`  [FAIL] ${msg}`);
}

function assert(cond, msg) {
  if (cond) ok(msg);
  else fail(msg);
}

function inspectRgba(buf, w, h) {
  let nonZero = 0;
  let alphaOpaque = 0;
  let rSum = 0;
  let gSum = 0;
  let bSum = 0;
  let minLum = 255;
  let maxLum = 0;
  const n = w * h;
  for (let i = 0; i < n * 4; i += 4) {
    const r = buf[i];
    const g = buf[i + 1];
    const b = buf[i + 2];
    const a = buf[i + 3];
    if (r + g + b > 0) nonZero += 1;
    if (a === 255) alphaOpaque += 1;
    rSum += r;
    gSum += g;
    bSum += b;
    const lum = (r + g + b) / 3;
    if (lum < minLum) minLum = lum;
    if (lum > maxLum) maxLum = lum;
  }
  return {
    n,
    nonZero,
    alphaOpaque,
    avgR: rSum / n,
    avgG: gSum / n,
    avgB: bSum / n,
    contrast: maxLum - minLum,
  };
}

console.log("=== [1/4] Manifest & Artifact Integrity ===");
const manifestPath = path.join(__dirname, "manifest.json");
const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
assert(Array.isArray(manifest) && manifest.length === 3, "manifest.json has 3 shader flagships");

const expectedKernels = {
  raymarch_sdf: ["raymarch_sdf_kernel"],
  gaussian_splat: ["splat_project_kernel", "splat_raster_kernel"],
  path_tracer: ["path_trace_kernel"],
};

for (const item of manifest) {
  const reqFields = ["id", "category", "title", "tagline", "badges", "source", "wasm", "wgsl", "ptx", "entryJs"];
  for (const f of reqFields) {
    assert(item[f] !== undefined && item[f] !== null, `${item.id}: manifest field '${f}' present`);
  }
  assert(item.category === "Graphics & WebGPU", `${item.id}: category is 'Graphics & WebGPU'`);

  for (const f of ["source", "wasm", "wgsl", "ptx", "entryJs"]) {
    const abs = path.join(EXAMPLES_DIR, item[f]);
    const st = fs.existsSync(abs) ? fs.statSync(abs) : null;
    assert(st !== null && st.size > 0, `${item.id}: ${item[f]} exists & non-empty (${st ? st.size : 0} B)`);
  }

  // Verify view.js syntax with `node --check` + mount export
  const viewAbs = path.join(EXAMPLES_DIR, item.entryJs);
  try {
    execFileSync(process.execPath, ["--check", viewAbs], { stdio: "pipe" });
    ok(`${item.id}: node --check view.js`);
  } catch (err) {
    fail(`${item.id}: node --check view.js failed: ${err.message}`);
  }
  const viewSrc = fs.readFileSync(viewAbs, "utf8");
  assert(
    /export\s+async\s+function\s+mount\s*\(/.test(viewSrc),
    `${item.id}: view.js exports async function mount(container, ctx)`
  );

  // Verify WGSL & PTX structure & entry symbols
  const wgsl = fs.readFileSync(path.join(EXAMPLES_DIR, item.wgsl), "utf8");
  const ptx = fs.readFileSync(path.join(EXAMPLES_DIR, item.ptx), "utf8");
  assert(wgsl.includes("@compute") && wgsl.includes("@workgroup_size"), `${item.id}: kernel.wgsl has @compute @workgroup_size`);
  assert(ptx.includes(".version") && ptx.includes(".target sm_86"), `${item.id}: kernel.ptx targets sm_86`);
  for (const sym of expectedKernels[item.id] || []) {
    assert(wgsl.includes(`fn ${sym}(`), `${item.id}: kernel.wgsl defines fn ${sym}`);
    assert(ptx.includes(`.visible .entry ${sym}(`), `${item.id}: kernel.ptx defines .visible .entry ${sym}`);
  }
}

console.log("\n=== [2/4] WASM Verification: raymarch_sdf ===");
{
  const wasmBytes = fs.readFileSync(path.join(__dirname, "raymarch_sdf/app.wasm"));
  const { instance } = await WebAssembly.instantiate(wasmBytes, {});
  const ex = instance.exports;
  assert(typeof ex.render_frame === "function" && typeof ex.alloc_buf === "function", "raymarch_sdf exports render_frame/alloc_buf");
  const w = 160;
  const h = 100;
  const ptr = ex.alloc_buf(w * h * 4);
  for (let preset = 0; preset < 3; preset++) {
    const t0 = performance.now();
    const count = ex.render_frame(ptr, w, h, 1.25, 0.5, 0.2, 3.4, 1.0, preset);
    const dt = performance.now() - t0;
    const px = new Uint8Array(ex.memory.buffer, ptr, w * h * 4);
    const st = inspectRgba(px, w, h);
    assert(
      count === w * h && st.nonZero === w * h && st.alphaOpaque === w * h && st.contrast > 30,
      `raymarch_sdf preset=${preset}: ${w}x${h} valid RGBA (avg=${st.avgR.toFixed(0)},${st.avgG.toFixed(0)},${st.avgB.toFixed(0)}, contrast=${st.contrast.toFixed(0)}, ${dt.toFixed(1)}ms)`
    );
  }
  ex.free_buf(ptr);
}

console.log("\n=== [3/4] WASM Verification: gaussian_splat ===");
{
  const wasmBytes = fs.readFileSync(path.join(__dirname, "gaussian_splat/app.wasm"));
  const { instance } = await WebAssembly.instantiate(wasmBytes, {});
  const ex = instance.exports;
  assert(
    typeof ex.init_scene === "function" && typeof ex.render_splats === "function" && typeof ex.soa_bytes === "function",
    "gaussian_splat exports init_scene/render_splats/soa_bytes"
  );
  const w = 200;
  const h = 125;
  const splats = 2000;
  const soaPtr = ex.alloc_buf(ex.soa_bytes());
  const outPtr = ex.alloc_buf(w * h * 4);
  const scrPtr = ex.alloc_buf(ex.scratch_bytes(w, h));
  for (let sc = 0; sc < 3; sc++) {
    const inited = ex.init_scene(soaPtr, splats, sc);
    const t0 = performance.now();
    const vis = ex.render_splats(outPtr, soaPtr, scrPtr, w, h, splats, 0.45, 0.35, 4.1, 1.0, 1.0);
    const dt = performance.now() - t0;
    const px = new Uint8Array(ex.memory.buffer, outPtr, w * h * 4);
    const st = inspectRgba(px, w, h);
    assert(
      inited === splats && vis > 1500 && st.nonZero === w * h && st.alphaOpaque === w * h && st.contrast > 40,
      `gaussian_splat scene=${sc}: ${vis}/${splats} visible, valid RGBA (avg=${st.avgR.toFixed(0)},${st.avgG.toFixed(0)},${st.avgB.toFixed(0)}, contrast=${st.contrast.toFixed(0)}, ${dt.toFixed(1)}ms)`
    );
  }
  ex.free_buf(soaPtr);
  ex.free_buf(outPtr);
  ex.free_buf(scrPtr);
}

console.log("\n=== [4/4] WASM Verification: path_tracer ===");
{
  const wasmBytes = fs.readFileSync(path.join(__dirname, "path_tracer/app.wasm"));
  const { instance } = await WebAssembly.instantiate(wasmBytes, {});
  const ex = instance.exports;
  assert(
    typeof ex.trace_sample === "function" && typeof ex.reset_accum === "function",
    "path_tracer exports trace_sample/reset_accum"
  );
  const w = 120;
  const h = 100;
  const outPtr = ex.alloc_buf(w * h * 4);
  const accPtr = ex.alloc_buf(w * h * 12);
  ex.reset_accum(accPtr, w, h);
  let lastSpp = 0;
  const t0 = performance.now();
  for (let spp = 1; spp <= 6; spp++) {
    lastSpp = ex.trace_sample(outPtr, accPtr, w, h, spp, 0.22, 0.88, 4, 0.0, 0.0);
  }
  const dt = performance.now() - t0;
  const px = new Uint8Array(ex.memory.buffer, outPtr, w * h * 4);
  const st = inspectRgba(px, w, h);
  // Verify Cornell Box colored walls (left wall redder than green; right wall greener than red)
  const lOff = (Math.floor(h / 2) * w + 8) * 4;
  const rOff = (Math.floor(h / 2) * w + w - 9) * 4;
  const leftIsRed = px[lOff] > px[lOff + 1] + 25;
  const rightIsGreen = px[rOff + 1] > px[rOff] + 25;
  assert(
    lastSpp === 6 && st.nonZero > w * h * 0.9 && st.alphaOpaque === w * h && st.contrast > 80,
    `path_tracer 6 SPP @ ${w}x${h}: valid RGBA (avg=${st.avgR.toFixed(0)},${st.avgG.toFixed(0)},${st.avgB.toFixed(0)}, contrast=${st.contrast.toFixed(0)}, ${(dt / 6).toFixed(1)}ms/spp)`
  );
  assert(
    leftIsRed && rightIsGreen,
    `path_tracer Cornell Box walls: left=(${px[lOff]},${px[lOff + 1]},${px[lOff + 2]}) red, right=(${px[rOff]},${px[rOff + 1]},${px[rOff + 2]}) green`
  );
  ex.free_buf(outPtr);
  ex.free_buf(accPtr);
}

console.log(`\n=== SUMMARY: ${passed} passed, ${failed} failed ===`);
process.exit(failed === 0 ? 0 : 1);
