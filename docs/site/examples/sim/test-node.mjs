#!/usr/bin/env node
// Node.js Verification & Smoke-Test Suite for Physics, Particles & Simulation Flagships
// Instantiates & exercises all 3 WASM binaries, validates WGSL/PTX/manifest artifacts,
// and syntax-checks + imports all 3 interactive `view.js` modules.

import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";
import { fileURLToPath, pathToFileURL } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const examplesRoot = path.resolve(__dirname, "..");

let passed = 0;
function ok(msg) {
  passed += 1;
  console.log(`  [PASS] ${msg}`);
}

async function loadZeroImportWasm(wasmPath) {
  const bytes = fs.readFileSync(wasmPath);
  const mod = await WebAssembly.compile(bytes);
  const imports = WebAssembly.Module.imports(mod);
  assert.equal(imports.length, 0, `${wasmPath} must have 0 WASI imports, got ${JSON.stringify(imports)}`);
  const inst = await WebAssembly.instantiate(mod, {});
  return { exports: inst.exports, size: bytes.length };
}

function rgbaChecksum(mem, ptr, w, h) {
  const u32 = new Uint32Array(mem.buffer, ptr >>> 0, w * h);
  let nonBg = 0;
  let hash = 2166136261 >>> 0;
  const first = u32[0];
  for (let i = 0; i < u32.length; i += 7) {
    const v = u32[i];
    if (v !== first) nonBg += 1;
    hash = Math.imul(hash ^ v, 16777619) >>> 0;
  }
  return { hash, nonBg, alphaOk: ((first >>> 24) & 255) === 255 };
}

console.log("=== [1/4] Manifest & Artifact Integrity ===");
const manifestPath = path.join(__dirname, "manifest.json");
const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
assert.equal(manifest.category, "Physics & Simulation");
assert.equal(manifest.examples.length, 3);

for (const ex of manifest.examples) {
  assert.equal(ex.category, "Physics & Simulation");
  for (const field of ["source", "kernelSource", "wasm", "wgsl", "ptx", "entryJs"]) {
    assert.ok(typeof ex[field] === "string" && ex[field].startsWith("sim/"), `${ex.id}.${field} must be relative to docs/site/examples/`);
    const abs = path.join(examplesRoot, ex[field]);
    assert.ok(fs.existsSync(abs), `Missing artifact: ${abs}`);
  }
  const wgsl = fs.readFileSync(path.join(examplesRoot, ex.wgsl), "utf8");
  assert.ok(wgsl.includes("@compute @workgroup_size(64, 1, 1)"), `${ex.id} WGSL missing @compute entry`);
  const ptx = fs.readFileSync(path.join(examplesRoot, ex.ptx), "utf8");
  assert.ok(ptx.includes(".visible .entry"), `${ex.id} PTX missing .visible .entry`);
  ok(`${ex.id}: manifest paths + WGSL (${wgsl.split("\n").length}L) + PTX (${ptx.split("\n").length}L)`);
}

console.log("\n=== [2/4] WASM Physics Engine Smoke & Perf Tests ===");

// 1. boids_galaxy
{
  const { exports: w, size } = await loadZeroImportWasm(path.join(__dirname, "boids_galaxy/app.wasm"));
  w.init(640, 440, 8000, 0);
  assert.equal(w.get_width(), 640);
  assert.equal(w.get_height(), 440);
  assert.equal(w.get_count(), 8000);
  assert.equal(w.get_mode(), 0);

  const p0 = w.render_rgba();
  const c0 = rgbaChecksum(w.memory, p0, 640, 440);
  assert.ok(c0.alphaOk && c0.nonBg > 50, "boids_galaxy initial galaxy frame should render stars");

  const t0 = performance.now();
  w.set_pointer(320, 220, 1.5);
  for (let i = 0; i < 10; i++) w.step_galaxy(0.016, 1.0);
  const p1 = w.render_rgba();
  const galaxyMs = (performance.now() - t0) / 10;
  const c1 = rgbaChecksum(w.memory, p1, 640, 440);
  assert.notEqual(c0.hash, c1.hash, "boids_galaxy frame must evolve after galaxy steps");

  // Switch to Boids mode at 20k particles!
  w.set_mode(1);
  w.set_count(20000);
  assert.equal(w.get_mode(), 1);
  assert.equal(w.get_count(), 20000);
  const tb = performance.now();
  for (let i = 0; i < 5; i++) w.step_boids(0.016, 1.0, 1.1, 1.0);
  const p2 = w.render_rgba();
  const boidsMs = (performance.now() - tb) / 5;
  const c2 = rgbaChecksum(w.memory, p2, 640, 440);
  assert.ok(c2.alphaOk && c2.nonBg > 100, "boids_galaxy boids frame should render flock");
  ok(`boids_galaxy (${(size / 1024).toFixed(1)} KB, 0 imports): galaxy 8k=${galaxyMs.toFixed(2)}ms/step, boids 20k=${boidsMs.toFixed(2)}ms/step`);
}

// 2. falling_sand
{
  const { exports: w, size } = await loadZeroImportWasm(path.join(__dirname, "falling_sand/app.wasm"));
  w.init(240, 168);
  assert.equal(w.get_width(), 240);
  assert.equal(w.get_height(), 168);
  assert.equal(w.get_mode(), 0);

  const p0 = w.render_rgba();
  const c0 = rgbaChecksum(w.memory, p0, 240, 168);
  assert.ok(c0.alphaOk && c0.nonBg > 100, "falling_sand preset 0 should populate scene");

  // Paint all 7 materials & step cellular automata
  for (let m = 1; m <= 7; m++) {
    w.paint(30 + m * 22, 24, m, 4);
  }
  const ts = performance.now();
  for (let i = 0; i < 20; i++) w.step();
  const p1 = w.render_rgba();
  const sandMs = (performance.now() - ts) / 20;
  const c1 = rgbaChecksum(w.memory, p1, 240, 168);
  assert.notEqual(c0.hash, c1.hash, "falling_sand must evolve over CA ticks");
  assert.ok(w.get_active_count() > 500, "falling_sand should track active cells");

  // Test all 3 sand presets
  for (let p = 0; p < 3; p++) {
    w.seed_preset(p);
    w.step();
    assert.ok(w.get_active_count() > 200, `falling_sand preset ${p} should populate active cells`);
  }

  // Test Clear
  w.clear();
  w.step();
  assert.equal(w.get_active_count(), 0, "falling_sand clear() must zero grid");

  // Test Gray-Scott Reaction-Diffusion mode + all 3 organic presets
  w.set_mode(1);
  assert.equal(w.get_mode(), 1);
  for (let p = 0; p < 3; p++) {
    w.seed_preset(p);
    w.step();
  }
  const prd0 = w.render_rgba();
  const crd0 = rgbaChecksum(w.memory, prd0, 240, 168);
  w.paint(120, 84, 1, 6);
  const trd = performance.now();
  for (let i = 0; i < 6; i++) w.step();
  const prd1 = w.render_rgba();
  const rdMs = (performance.now() - trd) / 6;
  const crd1 = rgbaChecksum(w.memory, prd1, 240, 168);
  assert.notEqual(crd0.hash, crd1.hash, "Gray-Scott RD must evolve");
  ok(`falling_sand (${(size / 1024).toFixed(1)} KB, 0 imports): CA=${sandMs.toFixed(2)}ms/step, Gray-Scott(4x)=${rdMs.toFixed(2)}ms/step`);
}

// 3. verlet_cloth
{
  const { exports: w, size } = await loadZeroImportWasm(path.join(__dirname, "verlet_cloth/app.wasm"));
  w.init(640, 440);
  assert.equal(w.get_width(), 640);
  assert.equal(w.get_height(), 440);
  const initialLinks = w.get_active_links();
  assert.equal(initialLinks, 2536);
  assert.equal(w.get_torn_links(), 0);

  const p0 = w.render_rgba();
  const c0 = rgbaChecksum(w.memory, p0, 640, 440);
  assert.ok(c0.alphaOk && c0.nonBg > 500, "verlet_cloth should render shaded curtain");

  // Step with wind & grab
  w.grab(320, 200);
  const tc = performance.now();
  for (let i = 0; i < 12; i++) {
    w.grab(320 + i * 3, 200 - i * 2);
    w.step(0.016, 0.8, 1.0);
  }
  w.release();
  const p1 = w.render_rgba();
  const clothMs = (performance.now() - tc) / 12;
  const c1 = rgbaChecksum(w.memory, p1, 640, 440);
  assert.notEqual(c0.hash, c1.hash, "verlet_cloth must move under grab + wind");

  // Knife-slice straight across the middle of the curtain!
  const sliced = w.cut(150, 160, 490, 180);
  assert.ok(sliced >= 15, `expected knife cut to slice >= 15 threads, got ${sliced}`);
  assert.equal(w.get_torn_links() + w.get_active_links(), initialLinks);
  w.step(0.016, 1.2, 1.0);
  const p2 = w.render_rgba();
  const c2 = rgbaChecksum(w.memory, p2, 640, 440);
  assert.notEqual(c1.hash, c2.hash, "verlet_cloth must animate ripped fabric");

  // Reset restores every thread
  w.reset();
  assert.equal(w.get_active_links(), initialLinks);
  assert.equal(w.get_torn_links(), 0);
  ok(`verlet_cloth (${(size / 1024).toFixed(1)} KB, 0 imports): step=${clothMs.toFixed(2)}ms/step, knife sliced ${sliced} threads`);
}

console.log("\n=== [3/4] Interactive `view.js` Module & Contract Checks ===");
for (const ex of manifest.examples) {
  const viewPath = path.join(examplesRoot, ex.entryJs);
  const mod = await import(pathToFileURL(viewPath).href);
  assert.equal(typeof mod.mount, "function", `${ex.entryJs} must export async function mount(container, ctx)`);
  const src = fs.readFileSync(viewPath, "utf8");
  assert.ok(src.includes("destroy("), `${ex.entryJs} must return destroy()`);
  assert.ok(src.includes("onRecompile("), `${ex.entryJs} must return onRecompile(wasmBytes, wgslText)`);
  ok(`${ex.entryJs}: valid ESM, exports mount(container, ctx) + destroy + onRecompile`);
}

console.log(`\n=== [4/4] Summary: ${passed} checks PASSED ===`);
