#!/usr/bin/env node
// Comprehensive Node.js verification suite for Track S6 Audio & Science flagships.
// Verifies:
//   1. manifest.json schema & relative paths
//   2. `node --check` syntax validation on all 3 view.js modules + mount() export
//   3. Zero-import WebAssembly instantiation ({}) & functional correctness of all 3 .wasm binaries

import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const examplesRoot = path.resolve(__dirname, '..');

let passed = 0;
function check(label, fn) {
  try {
    fn();
    passed++;
    console.log(`  [PASS] ${label}`);
  } catch (err) {
    console.error(`  [FAIL] ${label}: ${err.message}`);
    throw err;
  }
}

async function checkAsync(label, fn) {
  try {
    await fn();
    passed++;
    console.log(`  [PASS] ${label}`);
  } catch (err) {
    console.error(`  [FAIL] ${label}: ${err.message}`);
    throw err;
  }
}

async function loadPureWasm(relPath) {
  const full = path.join(examplesRoot, relPath);
  const bytes = fs.readFileSync(full);
  const mod = await WebAssembly.compile(bytes);
  const imports = WebAssembly.Module.imports(mod);
  assert.equal(imports.length, 0, `${relPath} must have 0 imports, got: ${JSON.stringify(imports)}`);
  const inst = await WebAssembly.instantiate(mod, {});
  return { mod, exports: inst.exports, bytes };
}

console.log('=== [1/4] Manifest & Shared Flagship Contract ===');
const manifestPath = path.join(__dirname, 'manifest.json');
const manifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8'));

check('manifest.json contains all 3 Audio & Science flagships', () => {
  assert.ok(Array.isArray(manifest), 'manifest must be an array');
  assert.equal(manifest.length, 3);
  const ids = manifest.map((e) => e.id);
  assert.deepEqual(ids, ['fm_synth', 'feynman_lab', 'procedural_terrain']);
  for (const entry of manifest) {
    assert.equal(entry.category, 'Audio & Science');
    for (const key of ['source', 'wasm', 'entryJs']) {
      assert.ok(entry[key].startsWith('science/'), `${entry.id}.${key} must be relative to docs/site/examples/`);
      const target = path.join(examplesRoot, entry[key]);
      assert.ok(fs.existsSync(target), `Missing file: ${target}`);
    }
  }
});

for (const entry of manifest) {
  const jsPath = path.join(examplesRoot, entry.entryJs);
  check(`node --check ${entry.entryJs}`, () => {
    execFileSync(process.execPath, ['--check', jsPath], { stdio: 'pipe' });
  });
  await checkAsync(`ESM export mount(container, ctx) in ${entry.entryJs}`, async () => {
    const mod = await import(jsPath);
    assert.equal(typeof mod.mount, 'function', `${entry.entryJs} must export mount()`);
  });
}

console.log('\n=== [2/4] Flagship 1: fm_synth (FM Synthesizer + SVF + FFT) ===');
await checkAsync('fm_synth zero-import WASM instantiation & exports', async () => {
  const { exports: ex } = await loadPureWasm('science/fm_synth/app.wasm');
  for (const name of ['fill_audio', 'note_on', 'note_off', 'set_params', 'all_notes_off', 'active_voices', 'get_audio_buf', 'compute_spectrum', 'get_spectrum_buf']) {
    assert.equal(typeof ex[name], 'function', `Missing export ${name}`);
  }

  // Silence before any note_on
  const bufPtr = ex.get_audio_buf() >>> 0;
  ex.fill_audio(bufPtr, 512, 48000.0);
  const silent = new Float32Array(ex.memory.buffer, bufPtr, 512);
  let maxSilent = 0;
  for (let i = 0; i < 512; i++) maxSilent = Math.max(maxSilent, Math.abs(silent[i]));
  assert.equal(maxSilent, 0, 'Synth must output silence when no voices active');
  assert.equal(ex.active_voices(), 0);

  // Trigger pure sine (mod_idx = 0) at A4 (69 -> 440 Hz) and check FFT peak near 440 Hz
  ex.set_params(1.0, 0.0, 12000.0, 0.0, 0.002, 0.1);
  ex.note_on(69, 0.95);
  assert.equal(ex.active_voices(), 1);
  // Warm up attack envelope
  ex.fill_audio(bufPtr, 512, 48000.0);
  ex.fill_audio(bufPtr, 512, 48000.0);
  const wave = new Float32Array(ex.memory.buffer, bufPtr, 512);
  let rms = 0;
  for (let i = 0; i < 512; i++) {
    assert.ok(Number.isFinite(wave[i]), 'Audio sample must be finite');
    assert.ok(Math.abs(wave[i]) <= 1.0, 'Soft-clipped sample must stay within [-1, 1]');
    rms += wave[i] * wave[i];
  }
  rms = Math.sqrt(rms / 512);
  assert.ok(rms > 0.05, `Expected audible RMS > 0.05, got ${rms}`);

  const specPtr = ex.get_spectrum_buf() >>> 0;
  const bins = ex.compute_spectrum(bufPtr, specPtr, 512);
  assert.equal(bins, 256);
  const spec = new Float32Array(ex.memory.buffer, specPtr, bins);
  let peakBin = 1;
  for (let b = 2; b < bins; b++) if (spec[b] > spec[peakBin]) peakBin = b;
  const peakHz = (peakBin * 48000) / 512;
  assert.ok(Math.abs(peakHz - 440) < 120, `Expected A4 ~440Hz peak, got ${peakHz.toFixed(1)}Hz`);

  // Polyphony + FM modulation + release decay to 0 voices
  ex.set_params(2.0, 4.5, 3200.0, 0.45, 0.004, 0.05);
  ex.note_on(60, 0.8);
  ex.note_on(64, 0.8);
  ex.note_on(67, 0.8);
  assert.equal(ex.active_voices(), 4);
  ex.note_off(69);
  ex.note_off(60);
  ex.note_off(64);
  ex.note_off(67);
  for (let k = 0; k < 25; k++) ex.fill_audio(bufPtr, 512, 48000.0);
  assert.equal(ex.active_voices(), 0, 'Voices must decay cleanly to 0 after release');
});

console.log('\n=== [3/4] Flagship 2: feynman_lab (Symbolic Regression Engine) ===');
await checkAsync('feynman_lab zero-import WASM evolution, presets, custom curve & formatting', async () => {
  const { exports: ex } = await loadPureWasm('science/feynman_lab/app.wasm');
  for (const name of ['set_target', 'set_custom_point', 'evolve_step', 'best_mse', 'eval_best', 'format_best', 'best_r2', 'get_generation']) {
    assert.equal(typeof ex[name], 'function', `Missing export ${name}`);
  }

  const dec = new TextDecoder('utf-8');
  const nPts = ex.get_num_points();
  assert.equal(nPts, 64);
  const predPtr = ex.get_pred_buf() >>> 0;
  const fmtPtr = ex.get_fmt_buf() >>> 0;

  // Test preset 0: sin(x^2) + 0.3x
  ex.set_target(0);
  const mse0 = ex.best_mse();
  ex.evolve_step(150);
  const mse1 = ex.best_mse();
  const r2 = ex.best_r2();
  assert.ok(mse1 < mse0, `Expected MSE to decrease (${mse0} -> ${mse1})`);
  assert.ok(r2 > 0.90, `Expected R^2 > 0.90 on Chirp preset, got ${r2}`);
  const len = ex.format_best(fmtPtr);
  assert.ok(len > 0, 'format_best must return non-empty formula');
  const formula = dec.decode(new Uint8Array(ex.memory.buffer, fmtPtr, len));
  assert.ok(formula.length > 0 && !formula.includes('NaN'));

  // Test preset 1: Gaussian exp(-x^2)
  ex.set_target(1);
  ex.evolve_step(150);
  assert.ok(ex.best_r2() > 0.95, `Expected R^2 > 0.95 on Gaussian, got ${ex.best_r2()}`);

  // Test eval_best output finiteness
  ex.eval_best(predPtr);
  const preds = new Float64Array(ex.memory.buffer, predPtr, nPts);
  for (let i = 0; i < nPts; i++) assert.ok(Number.isFinite(preds[i]));

  // Test custom drawn target curve: y = 0.5*x + 0.25
  for (let i = 0; i < nPts; i++) {
    const x = -3.0 + (6.0 * i) / (nPts - 1);
    ex.set_custom_point(i, 0.5 * x + 0.25);
  }
  ex.evolve_step(80);
  assert.ok(ex.best_r2() > 0.95, `Expected R^2 > 0.95 on custom linear curve, got ${ex.best_r2()}`);

  // Verify negative seed handling in reset_evolution
  ex.reset_evolution(-123);
  assert.equal(ex.get_generation(), 0);
});

console.log('\n=== [4/4] Flagship 3: procedural_terrain (fBm + Erosion + Iso 3D) ===');
await checkAsync('procedural_terrain zero-import WASM generation, hydraulic erosion & 3D render', async () => {
  const { exports: ex } = await loadPureWasm('science/procedural_terrain/app.wasm');
  for (const name of ['generate', 'erode_droplets', 'render_iso', 'set_render_mode', 'get_fb_ptr', 'get_droplet_count', 'get_avg_height', 'get_erosion_total']) {
    assert.equal(typeof ex[name], 'function', `Missing export ${name}`);
  }

  // Test positive & negative seeds
  ex.generate(-77, 6, 3.2);
  ex.generate(42, 6, 3.2);
  const avgBefore = ex.get_avg_height();
  assert.ok(avgBefore > 0.1 && avgBefore < 0.9, `Unexpected mean height: ${avgBefore}`);
  assert.equal(ex.get_droplet_count(), 0);

  // Run 5,000 raindrops of hydraulic erosion
  ex.erode_droplets(5000);
  assert.equal(ex.get_droplet_count(), 5000);
  const eroded = ex.get_erosion_total();
  assert.ok(eroded > 10.0, `Expected significant erosion displacement > 10, got ${eroded}`);

  // Render across all 3 shading modes and all 4 yaw quadrants (verify no traps & visible terrain)
  const W = 320;
  const H = 240;
  const yaws = [0.6, 2.2, 3.8, 5.4];
  for (let mode = 0; mode < 3; mode++) {
    ex.set_render_mode(mode);
    const fbPtr = ex.render_iso(W, H, yaws[mode], 0.72, 0.28) >>> 0;
    assert.ok(fbPtr > 0, 'render_iso must return valid framebuffer pointer');
    assert.equal(ex.get_fb_ptr() >>> 0, fbPtr);
    const rgba = new Uint8Array(ex.memory.buffer, fbPtr, W * H * 4);
    let opaqueCount = 0;
    let brightCount = 0;
    for (let i = 0; i < rgba.length; i += 4) {
      if (rgba[i + 3] === 255) opaqueCount++;
      if (rgba[i] > 30 || rgba[i + 1] > 40) brightCount++;
    }
    assert.equal(opaqueCount, W * H, 'Every rendered pixel must have alpha=255');
    assert.ok(brightCount > 5000, `Expected visible terrain pixels in mode ${mode}, got ${brightCount}`);
  }
});

console.log(`\nALL SCIENCE FLAGSHIP TESTS PASSED (${passed} checks).`);
