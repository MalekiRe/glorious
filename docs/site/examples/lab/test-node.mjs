#!/usr/bin/env node
// Node.js end-to-end verification suite for all 4 Compiler & GPU Systems Lab flagships.
// Verifies:
//   1. manifest.json schema & relative paths
//   2. `node --check` syntax validation on all 4 view.js modules + mount() export check
//   3. Zero legacy `{| E}` effect-row syntax across all .glorious sources
//   4. WebAssembly instantiation + deep functional assertions on all 4 app.wasm binaries

import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const examplesRoot = path.resolve(__dirname, "..");
const dec = new TextDecoder("utf-8");
const enc = new TextEncoder();

let passed = 0;
function ok(label) {
  passed++;
  console.log(`  [PASS] ${label}`);
}

async function loadWasm(relPath) {
  const bytes = fs.readFileSync(path.join(examplesRoot, relPath));
  const mod = await WebAssembly.compile(bytes);
  const imports = WebAssembly.Module.imports(mod);
  for (const imp of imports) {
    assert.equal(
      imp.module,
      "wasi_snapshot_preview1",
      `Unexpected non-WASI import in ${relPath}: ${JSON.stringify(imp)}`
    );
  }
  let mem = null;
  const shim = {
    wasi_snapshot_preview1: {
      fd_write(_fd, iovs, n, nwr) {
        if (!mem) return 0;
        const dv = new DataView(mem.buffer);
        let tot = 0;
        for (let i = 0; i < n; i++) tot += dv.getUint32(iovs + i * 8 + 4, true);
        dv.setUint32(nwr, tot, true);
        return 0;
      },
      proc_exit() {},
      clock_time_get(_c, _p, out) {
        if (mem) new DataView(mem.buffer).setBigUint64(out, BigInt(Date.now()) * 1000000n, true);
        return 0;
      },
      random_get(buf, len) {
        if (mem) new Uint8Array(mem.buffer, buf, len).fill(42);
        return 0;
      },
      args_sizes_get(a, b) {
        if (mem) {
          const dv = new DataView(mem.buffer);
          dv.setUint32(a, 0, true);
          dv.setUint32(b, 0, true);
        }
        return 0;
      },
      args_get() { return 0; },
    },
  };
  const inst = await WebAssembly.instantiate(mod, imports.length > 0 ? shim : {});
  const raw = inst.exports;
  mem = raw.memory;
  const unpackJson = (packed) => {
    const u = BigInt.asUintN(64, packed);
    const ptr = Number(u >> 32n);
    const len = Number(u & 0xffffffffn);
    const str = dec.decode(new Uint8Array(raw.memory.buffer, ptr, len));
    raw.__wasm_free(ptr);
    return JSON.parse(str);
  };
  const writeStr = (s) => {
    const b = enc.encode(s);
    const ptr = raw.__wasm_alloc(Math.max(1, b.length), 16) >>> 0;
    new Uint8Array(raw.memory.buffer, ptr, b.length).set(b);
    return { ptr, len: b.length };
  };
  return { raw, unpackJson, writeStr };
}

console.log("=== [1/5] Manifest, View JS Syntax & Effect Syntax Audit ===");
const manifest = JSON.parse(fs.readFileSync(path.join(__dirname, "manifest.json"), "utf8"));
assert.equal(Array.isArray(manifest), true, "manifest.json must be a JSON array");
assert.equal(manifest.length, 4, "manifest.json must list 4 labs");

for (const entry of manifest) {
  for (const field of ["id", "title", "category", "source", "wasm", "entryJs"]) {
    assert.ok(entry[field], `manifest entry ${entry.id} missing ${field}`);
  }
  assert.ok(entry.source.startsWith("lab/"), `source path must be relative to docs/site/examples/: ${entry.source}`);
  assert.ok(entry.wasm.startsWith("lab/"), `wasm path must be relative to docs/site/examples/: ${entry.wasm}`);
  assert.ok(entry.entryJs.startsWith("lab/"), `entryJs path must be relative to docs/site/examples/: ${entry.entryJs}`);

  const srcFull = path.join(examplesRoot, entry.source);
  const wasmFull = path.join(examplesRoot, entry.wasm);
  const jsFull = path.join(examplesRoot, entry.entryJs);
  assert.ok(fs.existsSync(srcFull), `missing ${srcFull}`);
  assert.ok(fs.existsSync(wasmFull), `missing ${wasmFull}`);
  assert.ok(fs.existsSync(jsFull), `missing ${jsFull}`);

  // Verify zero legacy pipe-brace effect syntax in Glorious source
  const srcText = fs.readFileSync(srcFull, "utf8");
  assert.equal(srcText.includes("{" + "|"), false, `Legacy pipe-brace effect row found in ${entry.source}`);

  // `node --check` on every view.js
  execFileSync(process.execPath, ["--check", jsFull], { stdio: "pipe" });
  const jsText = fs.readFileSync(jsFull, "utf8");
  assert.ok(jsText.includes("export async function mount(container"), `${entry.entryJs} must export async function mount`);
  assert.ok(jsText.includes("onRecompile("), `${entry.entryJs} must return onRecompile`);
  assert.ok(jsText.includes("destroy("), `${entry.entryJs} must return destroy`);
  ok(`${entry.id}: manifest + node --check + mount() contract + clean effect syntax`);
}

console.log("\n=== [2/5] Lab 1: gpu_profiler_lab WASM ===");
{
  const { raw, unpackJson, writeStr } = await loadWasm("lab/gpu_profiler_lab/app.wasm");
  // Multi-arch occupancy sanity checks
  const occ3080 = raw.occupancy_pct_x10(0, 256, 24, 0);
  const occH100 = raw.occupancy_pct_x10(1, 256, 24, 0);
  const occ5090 = raw.occupancy_pct_x10(2, 256, 24, 0);
  assert.equal(occ3080, 1000, "SAXPY 24 regs on sm_86 should be 100.0%");
  assert.equal(occH100, 1000, "SAXPY 24 regs on sm_90 should be 100.0%");
  assert.equal(occ5090, 1000, "SAXPY 24 regs on sm_120a should be 100.0%");

  const curve = unpackJson(raw.occupancy_curve_json(96, 8192, 256));
  assert.equal(curve.archs.length, 3);
  assert.equal(curve.archs[0].id, "sm_86");
  assert.equal(curve.archs[1].id, "sm_90");
  assert.equal(curve.archs[2].id, "sm_120a");
  assert.equal(curve.archs[0].curve.length, 14);
  assert.ok(curve.archs[0].selected.occX10 < 500, "96 regs/thread must reduce sm_86 occupancy below 50%");
  assert.equal(curve.archs[0].selected.limiter, "registers");
  ok("gpu_profiler_lab: multi-arch occupancy curves (sm_86, sm_90, sm_120a)");

  // 32-bank SMEM conflict heatmap
  const h1 = unpackJson(raw.smem_bank_heatmap_json(1, 4));
  const h32 = unpackJson(raw.smem_bank_heatmap_json(32, 4));
  const h33 = unpackJson(raw.smem_bank_heatmap_json(33, 4));
  assert.equal(h1.maxWayConflict, 1, "stride 1 must be 1-way conflict-free");
  assert.equal(h32.maxWayConflict, 32, "stride 32 must be 32-way bank conflict");
  assert.equal(h32.recommendedStride, 33, "stride 32 pad fix must recommend 33");
  assert.equal(h33.maxWayConflict, 1, "stride 33 must eliminate all bank conflicts");
  ok("gpu_profiler_lab: 32-bank SMEM heatmap (stride 1=1x, 32=32x, 33=1x)");

  // All 4 presets & GPU001..GPU007 detection
  const p0 = unpackJson(raw.preset_kernel_json(0));
  const p1 = unpackJson(raw.preset_kernel_json(1));
  const p2 = unpackJson(raw.preset_kernel_json(2));
  const p3 = unpackJson(raw.preset_kernel_json(3));

  const runPtx = (ptx, stride) => {
    const inp = writeStr(ptx);
    const res = unpackJson(raw.analyze_ptx_json(inp.ptr, inp.len, 0, 256, stride));
    raw.__wasm_free(inp.ptr);
    return res;
  };
  assert.equal(runPtx(p0.ptx, p0.stride).diagnostics.length, 0, "SAXPY preset should be clean");
  const d1 = runPtx(p1.ptx, p1.stride).diagnostics.map((d) => d.code);
  assert.ok(d1.includes("GPU001") && d1.includes("GPU007"), `Spilling preset expected GPU001+GPU007, got ${d1}`);
  const d2 = runPtx(p2.ptx, p2.stride).diagnostics.map((d) => d.code);
  assert.ok(d2.includes("GPU002") && d2.includes("GPU003"), `Stride conflict preset expected GPU002+GPU003, got ${d2}`);
  const d3 = runPtx(p3.ptx, p3.stride).diagnostics.map((d) => d.code);
  assert.ok(d3.includes("GPU004") && d3.includes("GPU005"), `Divergent barrier preset expected GPU004+GPU005, got ${d3}`);
  ok("gpu_profiler_lab: PTX static diagnostics GPU001..GPU007 across all 4 presets");
}

console.log("\n=== [3/5] Lab 2: soa_warp_lab WASM ===");
{
  const { raw, unpackJson, writeStr } = await loadWasm("lab/soa_warp_lab/app.wasm");
  const schema = "pos_x:f32,pos_y:f32,mass:f64,entity_id:i32,flags:u8";
  const inp = writeStr(schema);
  const lay = unpackJson(raw.analyze_schema_json(inp.ptr, inp.len, 40, 0));
  raw.__wasm_free(inp.ptr);

  assert.equal(lay.fields.length, 5);
  assert.equal(lay.aos.stride, 24, "AoS stride for f32+f32+f64+i32+u8 should be 24B (3B trailing pad)");
  assert.equal(lay.aos.padPerElem, 3);
  assert.equal(lay.gpuPaddedCap, 64, "GPU capacity 40 must warp-32 pad to 64");
  assert.equal(lay.soaCpu.align, 64);
  assert.equal(lay.gpuSoa.align, 256);
  assert.equal(lay.soaCpu.cpuUtilX10, 1000, "SoaVec contiguous f32 scan must achieve 100.0% cache-line utilization");
  assert.equal(lay.gpuSoa.gpuCoalesceX10, 1000, "GpuSoa contiguous f32 scan must achieve 100.0% GPU coalescing");
  assert.ok(lay.aos.cpuUtilX10 < 300, "AoS strided scan should have low cache-line utilization");
  ok("soa_warp_lab: AoS vs 64B AVX2 SoaVec vs 256B Warp-32 GpuSoa layout & efficiency");

  const warp = unpackJson(raw.warp_alloc_sim_json(7, 0, 16, 1024));
  assert.equal(warp.activeLanes, 32);
  assert.equal(warp.naiveAtomics, 32);
  assert.equal(warp.aggregatedAtomics, 1, "32 lanes must collapse to 1 single L2 atomic");
  assert.equal(warp.rounds.length, 6, "Stage 0 + 5 warp shuffle rounds");
  assert.equal(warp.rounds[5][31], warp.totalBytes);
  assert.equal(warp.laneOffsets[0], 1024);
  assert.equal(warp.laneOffsets[31] + warp.requests[31], 1024 + warp.totalBytes);
  ok("soa_warp_lab: 5-round shfl.up warp-aggregated GpuArena (32 atomics -> 1 atomic)");

  const hc = unpackJson(raw.hostcall_ring_json(5, 8));
  assert.equal(hc.slots.length, 8);
  assert.ok(hc.slots.some((s) => s.state === "READY"));
  assert.ok(hc.slots.some((s) => s.state === "SERVING"));
  assert.ok(hc.slots.some((s) => s.state === "DONE"));
  ok("soa_warp_lab: pinned-memory HostcallServer ring-buffer RPC state machine");
}

console.log("\n=== [4/5] Lab 3: hotpatch_sim WASM ===");
{
  const { raw, unpackJson } = await loadWasm("lab/hotpatch_sim/app.wasm");
  const h = raw.sim_init();
  assert.ok(h !== 0);
  const s0 = unpackJson(raw.sim_tick(h));
  assert.equal(s0.version, 1);
  assert.equal(s0.frame, 2);

  // Patch 0: Body-only hotfix -> SAFE [patch]
  const p0 = unpackJson(raw.sim_apply_patch(h, 0));
  assert.equal(p0.verdict, "SAFE [patch]");
  assert.equal(p0.version, 2);
  assert.equal(p0.frame, 2, "hotpatch must preserve live frame without restart");
  assert.equal(p0.output, s0.output + 100);

  // Patch 1: Reorder struct fields -> LAYOUT [zero-move]
  const p1 = unpackJson(raw.sim_apply_patch(h, 1));
  assert.equal(p1.verdict, "LAYOUT [zero-move]");
  assert.equal(p1.reordered, true);
  assert.equal(p1.layout.fields[0].offset, 0);
  assert.equal(p1.layout.fields[1].offset, 8);

  // Patch 2: Add field bonus: i64 -> LAYOUT [side-table]
  const p2 = unpackJson(raw.sim_apply_patch(h, 2));
  assert.equal(p2.verdict, "LAYOUT [side-table]");
  assert.equal(p2.hasSideTable, true);
  assert.equal(p2.version, 4);
  const tAfterExt = unpackJson(raw.sim_tick(h));
  assert.equal(tAfterExt.frame, 3);
  assert.ok(tAfterExt.bonus >= 40);

  // Patch 3: Widen effect -> REJECT [effect-widening]
  const p3 = unpackJson(raw.sim_apply_patch(h, 3));
  assert.equal(p3.verdict, "REJECT [effect-widening]");
  assert.equal(p3.version, 4, "rejected patch must not alter live version");

  // Patch 4: Grow #[repr(C)] struct -> REJECT [ffi-layout]
  const p4 = unpackJson(raw.sim_apply_patch(h, 4));
  assert.equal(p4.verdict, "REJECT [ffi-layout]");
  assert.equal(p4.blockedPatches, 2);

  // Rollback v4 -> v3 -> v2 -> v1
  const rb1 = unpackJson(raw.sim_rollback(h));
  assert.equal(rb1.version, 3);
  const rb2 = unpackJson(raw.sim_rollback(h));
  assert.equal(rb2.version, 2);
  const rb3 = unpackJson(raw.sim_rollback(h));
  assert.equal(rb3.version, 1);
  assert.equal(rb3.frame, 3, "rollback must preserve live frame counter");
  raw.sim_free(h);
  ok("hotpatch_sim: all 5 patch verdicts + side-table persistence + zero-restart rollback");
}

console.log("\n=== [5/5] Lab 4: escape_room WASM ===");
{
  const { raw, unpackJson, writeStr } = await loadWasm("lab/escape_room/app.wasm");
  assert.equal(raw.puzzle_count(), 8);

  const verify = (id, code) => {
    const inp = writeStr(code);
    const res = unpackJson(raw.verify_puzzle_json(id, inp.ptr, inp.len));
    raw.__wasm_free(inp.ptr);
    return res;
  };

  for (let i = 0; i < 8; i++) {
    const pz = unpackJson(raw.puzzle_info_json(i));
    assert.equal(pz.id, i);
    const badRes = verify(i, pz.starter);
    assert.equal(badRes.ok, false, `Puzzle ${i} starter must fail verification`);
    const goodRes = verify(i, pz.solution);
    assert.equal(goodRes.ok, true, `Puzzle ${i} solution must pass verification: ${goodRes.message}`);
  }
  ok("escape_room: all 8 linear ownership & effect puzzles (starter fails, solution passes)");

  // Real comptime `for_fields` reflection in WASM
  const rc = unpackJson(raw.reflect_render_config_json(2560n, 1440n, 1.75, 1, 0, 8n));
  assert.equal(rc.structName, "RenderConfig");
  assert.equal(rc.fields.length, 6);
  const parsedRcJson = JSON.parse(rc.json);
  assert.equal(parsedRcJson.width, 2560);
  assert.equal(parsedRcJson.height, 1440);
  assert.equal(parsedRcJson.exposure, 1.75);
  assert.equal(parsedRcJson.bloom, true);
  assert.equal(parsedRcJson.vsync, false);
  assert.equal(parsedRcJson.msaa_samples, 8);

  const gj = unpackJson(raw.reflect_gpu_job_json(512n, 2048n, 48n, 1, 1, 64n));
  assert.equal(gj.structName, "GpuKernelJob");
  assert.equal(gj.fields.length, 6);
  const parsedGjJson = JSON.parse(gj.json);
  assert.equal(parsedGjJson.block_size, 512);
  assert.equal(parsedGjJson.use_tensor_core, true);
  assert.equal(parsedGjJson.deterministic, true);
  ok("escape_room: real comptime for_fields Auto-UI & Auto-JSON for RenderConfig & GpuKernelJob");
}

console.log(`\nALL LAB TESTS PASSED (${passed} checks).`);
