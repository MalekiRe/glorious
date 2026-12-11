#!/usr/bin/env node
// End-to-End Node.js Verification Suite for `docs/site/compiler/gloriousc.wasm`
// and `docs/site/compiler/compiler-api.js`.
//
// Verifies:
//   (a) `gloriousc.wasm` loads in Node with zero host OS syscalls & all linear-memory ABI exports
//   (b) `web_check` accepts valid code & rejects leaked linear `Use<[1, 1]>` with real Ariadne `Error[E0302]`
//   (c) `web_compile_wasm` compiles Glorious -> real `.wasm` bytes AND Node executes those bytes with exact output
//   (d) `web_compile_target` compiles a `#[gpu_kernel]` to valid WGSL, PTX (`sm_86` + `sm_120a`), SPIR-V, Core, SSA, C
//   (e) `web_gpu_inspect` performs static PTX register / occupancy / spill / SMEM analysis (clean + spill + sm_120a)
//   (f) High-level `gloriousCompiler` API (`compiler-api.js`) matches all contract shapes

import assert from "node:assert/strict";
import fs from "node:fs";
import { gloriousCompiler, runCompiledWasm } from "./compiler-api.js";

const WASM_URL = new URL("./gloriousc.wasm", import.meta.url);
const VFS_URL = new URL("./library-vfs.json", import.meta.url);
const dec = new TextDecoder("utf-8");
const enc = new TextEncoder();

let passed = 0;
function pass(label, detail = "") {
  passed++;
  console.log(`  [PASS] ${label}${detail ? ` (${detail})` : ""}`);
}

console.log("=== Glorious In-Browser Compiler (gloriousc.wasm) Verification ===");

// ---------------------------------------------------------------- (a) Raw WASM binary & zero-OS-syscall check
const wasmBytes = fs.readFileSync(WASM_URL);
const vfsMap = JSON.parse(fs.readFileSync(VFS_URL, "utf8"));
const wasmMod = await WebAssembly.compile(wasmBytes);
const modImports = WebAssembly.Module.imports(wasmMod);

for (const imp of modImports) {
  // Only pure console fd_write stub is allowed; zero OS file/process/clock/env syscalls!
  assert.equal(imp.module, "wasi_snapshot_preview1", `Unexpected import module: ${imp.module}`);
  assert.equal(imp.name, "fd_write", `Unexpected host syscall import: ${imp.module}.${imp.name}`);
}
pass("zero host OS syscalls", `${(wasmBytes.length / 1048576).toFixed(2)} MiB, ${modImports.length} import(s)`);

const requiredExports = [
  "memory",
  "web_alloc",
  "web_free",
  "web_result_ptr",
  "web_result_len",
  "web_status",
  "web_vfs_reset",
  "web_vfs_put",
  "web_check",
  "web_compile_wasm",
  "web_compile_target",
  "web_gpu_inspect"
];
const exportNames = new Set(WebAssembly.Module.exports(wasmMod).map((e) => e.name));
for (const name of requiredExports) {
  assert.ok(exportNames.has(name), `Missing required WASM export: ${name}`);
}
pass("linear-memory ABI exports verified", `${requiredExports.length} required exports present`);

// Instantiate raw module directly with pure in-memory stub (zero OS access)
let rawMem = null;
const rawInst = await WebAssembly.instantiate(wasmMod, {
  wasi_snapshot_preview1: {
    fd_write(_fd, iovs, n, nwr) {
      const dv = new DataView(rawMem.buffer);
      let tot = 0;
      for (let i = 0; i < n; i++) tot += dv.getUint32(iovs + i * 8 + 4, true);
      dv.setUint32(nwr, tot, true);
      return 0;
    }
  }
});
const ex = rawInst.exports;
rawMem = ex.memory;

const rawWriteStr = (str) => {
  const b = enc.encode(str);
  const p = ex.web_alloc(b.length || 1) >>> 0;
  if (b.length) new Uint8Array(rawMem.buffer, p, b.length).set(b);
  return { ptr: p, len: b.length };
};
const rawReadRes = () => {
  const p = ex.web_result_ptr() >>> 0;
  const l = ex.web_result_len() >>> 0;
  return new Uint8Array(rawMem.buffer.slice(p, p + l));
};

// Populate VFS via raw ABI
ex.web_vfs_reset();
let vfsCount = 0;
for (const [relPath, text] of Object.entries(vfsMap)) {
  const p = rawWriteStr(relPath);
  const d = rawWriteStr(text);
  assert.equal(ex.web_vfs_put(p.ptr, p.len, d.ptr, d.len), 0);
  ex.web_free(p.ptr);
  ex.web_free(d.ptr);
  vfsCount++;
}
assert.ok(vfsCount >= 50, `Expected >= 50 library files in library-vfs.json, got ${vfsCount}`);
pass("raw VFS populated from library-vfs.json", `${vfsCount} .glorious files`);

// ---------------------------------------------------------------- (b) web_check valid + E0302 linear leak
{
  const validSrc = `fn add(a: i64, b: i64) -> i64 { a + b }
fn main() / {Console} {
    println(add(20, 22))
}
`;
  const s = rawWriteStr(validSrc);
  const st = ex.web_check(s.ptr, s.len);
  ex.web_free(s.ptr);
  assert.equal(st, 0, `Expected valid code to pass web_check, got: ${dec.decode(rawReadRes())}`);
  assert.equal(ex.web_status(), 0);
  pass("raw web_check accepts valid Glorious program");
}

{
  const leakSrc = `struct LinearToken { id: i64 }
impl Use<[1, 1]> for LinearToken {}
fn leak_it(tok: LinearToken) -> i64 {
    42
}
`;
  const s = rawWriteStr(leakSrc);
  const st = ex.web_check(s.ptr, s.len);
  ex.web_free(s.ptr);
  const diag = dec.decode(rawReadRes());
  assert.notEqual(st, 0, "Expected leaked linear Use<[1, 1]> value to fail web_check");
  assert.equal(ex.web_status(), st);
  assert.ok(diag.includes("Error[E0302]"), `Expected Ariadne Error[E0302], got:\n${diag}`);
  assert.ok(diag.includes("╭─[main.glorious:"), `Expected Ariadne box-drawing span, got:\n${diag}`);
  pass("raw web_check rejects Use<[1, 1]> leak with real Ariadne Error[E0302]");
}

// ---------------------------------------------------------------- (c) web_compile_wasm -> instantiate & execute!
{
  const userProg = `use std::io::{println};

fn fib(n: i64) -> i64 {
    if(n <= 1) { n } else { fib(n - 1) + fib(n - 2) }
}

fn main() / {Console} {
    println("glorious-in-wasm");
    println(fib(12))
}
`;
  const t0 = performance.now();
  const s = rawWriteStr(userProg);
  const st = ex.web_compile_wasm(s.ptr, s.len);
  ex.web_free(s.ptr);
  const compileMs = (performance.now() - t0).toFixed(1);
  const compiledBytes = rawReadRes();
  assert.equal(st, 0, `web_compile_wasm failed: ${dec.decode(compiledBytes)}`);
  assert.deepEqual(Array.from(compiledBytes.slice(0, 8)), [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00], "Invalid WASM magic/version");

  const run = await runCompiledWasm(compiledBytes);
  assert.equal(run.exitCode, 0);
  assert.equal(run.stdout, "glorious-in-wasm\n144\n", `Unexpected stdout from user-compiled WASM: ${JSON.stringify(run.stdout)}`);
  pass("web_compile_wasm -> instantiate & run user WASI executable", `${compiledBytes.length} B in ${compileMs}ms, stdout="glorious-in-wasm\\n144\\n"`);
}

// Also verify pure zero-import library compilation via web_compile_wasm
{
  const libProg = `#[export_name = "triple_add"]
pub extern "C" fn triple_add(a: i64, b: i64, c: i64) -> i64 {
    a + b + c
}
`;
  const res = await gloriousCompiler.compileWasm(libProg);
  assert.equal(res.ok, true, `Library compileWasm failed: ${res.diagnostics}`);
  const mod = await WebAssembly.compile(res.wasmBytes);
  assert.equal(WebAssembly.Module.imports(mod).length, 0, "Expected 0 imports for pure library WASM");
  const inst = await WebAssembly.instantiate(mod, {});
  assert.equal(inst.exports.triple_add(10n, 20n, 12n), 42n);
  pass("compileWasm pure zero-import library executes in Node", `${res.wasmBytes.length} B in ${res.timeMs}ms, triple_add(10,20,12)=42`);
}

// ---------------------------------------------------------------- (d) web_compile_target: wgsl, ptx, ptx_sm120a, spirv, core, ssa, c
const gpuKernelSrc = `use std::gpu::{global_id_x, gpu_ld_global_f32, gpu_st_global_f32, gpu_f32_fma};

#[gpu_kernel]
pub fn saxpy_kernel(a: f32, x: u64, y: u64, n: u32) {
    let i = global_id_x();
    if(i < n) {
        unsafe {
            let xv = gpu_ld_global_f32(x, i as u64);
            let yv = gpu_ld_global_f32(y, i as u64);
            gpu_st_global_f32(y, i as u64, gpu_f32_fma(a, xv, yv))
        }
    };
}
`;

{
  const readyInfo = await gloriousCompiler.ready();
  assert.equal(readyInfo.ok, true);
  assert.ok(readyInfo.fileCount >= 50);
  pass("gloriousCompiler.ready()", `${readyInfo.fileCount} VFS files, init ${readyInfo.initMs}ms`);
}

{
  const chkErr = await gloriousCompiler.check(`struct Ticket { n: i64 }\nimpl Use<[1, 1]> for Ticket {}\nfn drop_bad(t: Ticket) -> i64 { 0 }\n`);
  assert.equal(chkErr.ok, false);
  assert.ok(chkErr.diagnostics.includes("Error[E0302]"));
  assert.ok(Array.isArray(chkErr.errors) && chkErr.errors.length >= 1);
  assert.equal(chkErr.errors[0].code, "E0302");
  assert.equal(chkErr.errors[0].line, 3);
  assert.ok(chkErr.errors[0].col >= 1);
  assert.ok(typeof chkErr.errors[0].message === "string" && chkErr.errors[0].message.length > 0);
  pass("gloriousCompiler.check() structured errors + Ariadne", `${chkErr.errors[0].code} at ${chkErr.errors[0].line}:${chkErr.errors[0].col} in ${chkErr.timeMs}ms`);
}

{
  const wgsl = await gloriousCompiler.compileTarget(gpuKernelSrc, "wgsl");
  assert.equal(wgsl.ok, true, `wgsl failed: ${wgsl.diagnostics}`);
  assert.ok(wgsl.output.includes("@compute"), "WGSL missing @compute");
  assert.ok(wgsl.output.includes("fn saxpy_kernel"), "WGSL missing saxpy_kernel");
  pass("compileTarget('wgsl')", `${wgsl.output.length} chars in ${wgsl.timeMs}ms`);

  const ptx = await gloriousCompiler.compileTarget(gpuKernelSrc, "ptx");
  assert.equal(ptx.ok, true, `ptx failed: ${ptx.diagnostics}`);
  assert.ok(ptx.output.includes(".target sm_86"), "PTX missing .target sm_86");
  assert.ok(ptx.output.includes(".entry saxpy_kernel"), "PTX missing .entry saxpy_kernel");
  assert.ok(ptx.output.includes("fma.rn.f32"), "PTX missing fma.rn.f32");
  pass("compileTarget('ptx')", `${ptx.output.length} chars in ${ptx.timeMs}ms`);

  const ptx120 = await gloriousCompiler.compileTarget(gpuKernelSrc, "ptx_sm120a");
  assert.equal(ptx120.ok, true, `ptx_sm120a failed: ${ptx120.diagnostics}`);
  assert.ok(ptx120.output.includes(".target sm_120a"), "PTX missing .target sm_120a");
  assert.ok(ptx120.output.includes(".entry saxpy_kernel"), "PTX sm_120a missing .entry saxpy_kernel");
  pass("compileTarget('ptx_sm120a')", `${ptx120.output.length} chars in ${ptx120.timeMs}ms`);

  const spv = await gloriousCompiler.compileTarget(gpuKernelSrc, "spirv");
  assert.equal(spv.ok, true, `spirv failed: ${spv.diagnostics}`);
  assert.ok(spv.bytes instanceof Uint8Array && spv.bytes.length >= 20);
  assert.equal(new DataView(spv.bytes.buffer, spv.bytes.byteOffset).getUint32(0, true), 0x07230203, "Invalid SPIR-V magic");
  assert.ok(spv.output.includes("0x07230203"));
  pass("compileTarget('spirv')", `${spv.bytes.length} B in ${spv.timeMs}ms`);

  const core = await gloriousCompiler.compileTarget(gpuKernelSrc, "core");
  assert.equal(core.ok, true, `core failed: ${core.diagnostics}`);
  assert.ok(core.output.startsWith("core 1"));
  pass("compileTarget('core')", `${core.output.length} chars in ${core.timeMs}ms`);

  const ssa = await gloriousCompiler.compileTarget(gpuKernelSrc, "ssa");
  assert.equal(ssa.ok, true, `ssa failed: ${ssa.diagnostics}`);
  assert.ok(ssa.output.includes("@saxpy_kernel"));
  pass("compileTarget('ssa')", `${ssa.output.length} chars in ${ssa.timeMs}ms`);

  const c99 = await gloriousCompiler.compileTarget(gpuKernelSrc, "c");
  assert.equal(c99.ok, true, `c failed: ${c99.diagnostics}`);
  assert.ok(c99.output.includes("#include <stdint.h>"));
  pass("compileTarget('c')", `${c99.output.length} chars in ${c99.timeMs}ms`);
}

// ---------------------------------------------------------------- (e) web_gpu_inspect: clean + spill + Blackwell sm_120a
{
  const insp = await gloriousCompiler.gpuInspect(gpuKernelSrc, "sm_86");
  assert.equal(insp.ok, true, `gpuInspect sm_86 failed: ${insp.diagnostics}`);
  assert.ok(insp.report.includes("Kernel: saxpy_kernel"));
  assert.ok(insp.report.includes("100.0%"));
  assert.ok(insp.report.includes("0 B local, 0 B spill stores, 0 B spill loads"));
  assert.ok(insp.json && insp.json.arch === "sm_86" && insp.json.kernels.length === 1);
  assert.equal(insp.json.kernels[0].name, "saxpy_kernel");
  assert.equal(insp.json.kernels[0].occupancy.percent, 100);
  assert.equal(insp.json.kernels[0].has_spills, false);
  pass("gpuInspect(clean_saxpy, 'sm_86')", `regs=${insp.json.kernels[0].registers}, occ=${insp.json.kernels[0].occupancy.percent}%, ${insp.timeMs}ms`);

  const insp120 = await gloriousCompiler.gpuInspect(gpuKernelSrc, "sm_120a");
  assert.equal(insp120.ok, true, `gpuInspect sm_120a failed: ${insp120.diagnostics}`);
  assert.equal(insp120.json.arch, "sm_120a");
  pass("gpuInspect(clean_saxpy, 'sm_120a')", `arch=${insp120.json.arch}, occ=${insp120.json.kernels[0].occupancy.percent}%, ${insp120.timeMs}ms`);

  const spillKernelSrc = `use std::gpu::{global_id_x, gpu_tid_x, gpu_ld_global_f32, gpu_st_global_f32};

#[gpu_kernel]
pub fn spill_kernel(inp: u64, out: u64) {
    let i = global_id_x();
    let tid = gpu_tid_x();
    let mut scratch: [f32; 32] = [0.0f32; 32];
    let idx = (tid % 32u32) as usize;
    scratch[idx] = unsafe { gpu_ld_global_f32(inp, i as u64) };
    let v = scratch[(idx + 1) % 32];
    unsafe { gpu_st_global_f32(out, i as u64, v) }
}
`;
  const spill = await gloriousCompiler.gpuInspect(spillKernelSrc, "sm_86");
  assert.equal(spill.ok, true, `gpuInspect spill_kernel failed: ${spill.diagnostics}`);
  assert.ok(spill.report.includes("GPU001"), `Expected GPU001 spill diagnostic in report:\n${spill.report}`);
  assert.equal(spill.json.kernels[0].has_spills, true);
  assert.ok(spill.json.kernels[0].local_bytes > 0);
  pass("gpuInspect(spill_kernel, 'sm_86') detects .local spills", `local=${spill.json.kernels[0].local_bytes} B, GPU001 reported in ${spill.timeMs}ms`);
}

console.log(`\nALL ${passed} IN-BROWSER COMPILER CHECKS PASSED!`);
