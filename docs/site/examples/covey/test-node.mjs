#!/usr/bin/env node
// Smoke-test all 4 Covey ECS & Pure-Glorious UI WASM flagships + manifest.json + view.js syntax.
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const examplesRoot = path.resolve(__dirname, "..");
const enc = new TextEncoder();
const dec = new TextDecoder("utf-8");

let passed = 0;
let failed = 0;

function assert(cond, msg) {
  if (!cond) throw new Error(msg);
}

async function runTest(name, fn) {
  try {
    const info = await fn();
    passed++;
    console.log(`  [PASS] ${name}${info ? " — " + info : ""}`);
  } catch (err) {
    failed++;
    console.error(`  [FAIL] ${name}: ${err.message}`);
  }
}

async function loadWasm(relPath) {
  const full = path.join(__dirname, relPath);
  const bytes = fs.readFileSync(full);
  let mem = null;
  const { instance } = await WebAssembly.instantiate(bytes, {
    wasi_snapshot_preview1: {
      fd_write(_fd, iovs, n, nwr) {
        const dv = new DataView(mem.buffer);
        let t = 0;
        for (let i = 0; i < n; i++) t += dv.getUint32(iovs + i * 8 + 4, true);
        dv.setUint32(nwr, t, true);
        return 0;
      },
      proc_exit(c) {
        throw new Error(`proc_exit(${c})`);
      },
    },
  });
  mem = instance.exports.memory;
  return { exports: instance.exports, memory: mem, byteLength: bytes.byteLength };
}

console.log("=== Covey ECS & Pure-Glorious UI Flagship Verification ===");

// 1. Validate manifest.json & view.js syntax + mount() export
await runTest("manifest.json + view.js syntax & S2 contract", async () => {
  const manifestPath = path.join(__dirname, "manifest.json");
  const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
  assert(Array.isArray(manifest) && manifest.length === 4, "Expected 4 manifest entries");
  const wantIds = ["covey_arena", "covey_timetravel", "covey_relations", "covey_ui"];
  for (const id of wantIds) {
    const item = manifest.find((x) => x.id === id);
    assert(item, `Missing manifest entry ${id}`);
    assert(item.category === "Covey ECS & UI", `Wrong category for ${id}: ${item.category}`);
    for (const key of ["source", "wasm", "entryJs"]) {
      const p = path.join(examplesRoot, item[key]);
      assert(fs.existsSync(p), `Missing file referenced by ${id}.${key}: ${item[key]}`);
    }
    const viewPath = path.join(examplesRoot, item.entryJs);
    execFileSync(process.execPath, ["--check", viewPath], { stdio: "pipe" });
    const viewSrc = fs.readFileSync(viewPath, "utf8");
    assert(viewSrc.includes("export async function mount("), `${id}/view.js missing mount()`);
    assert(viewSrc.includes("onRecompile("), `${id}/view.js missing onRecompile()`);
    assert(viewSrc.includes("destroy()"), `${id}/view.js missing destroy()`);
  }
  return "4 entries valid, all view.js pass node --check + mount/destroy/onRecompile";
});

// 2. Smoke-test covey_arena (10k-entity bullet-hell ECS)
await runTest("covey_arena WASM (10k-entity SoA ECS + RGBA render)", async () => {
  const { exports: ex, memory, byteLength } = await loadWasm("covey_arena/app.wasm");
  const h = ex.init(480, 320);
  assert(h !== 0, "init returned null handle");
  ex.set_input(h, 240.0, 250.0, 1, 0, 1);
  ex.set_target_entities(h, 10000);
  let active = 0;
  for (let i = 0; i < 45; i++) active = ex.step(h, 0.016);
  assert(active >= 5000, `Expected >=5000 live entities at 10k target, got ${active}`);
  const ptr = ex.fb_ptr(h) >>> 0;
  const px = new Uint8Array(memory.buffer, ptr, 480 * 320 * 4);
  let lit = 0;
  for (let i = 0; i < px.length; i += 4) if (px[i] > 30 || px[i + 1] > 30 || px[i + 2] > 40) lit++;
  assert(lit > 5000, `Expected glowing rendered pixels, got ${lit}`);
  ex.trigger_nova(h);
  ex.destroy(h);
  return `${(byteLength / 1024).toFixed(1)}KB, active=${active}, lit_px=${lit}`;
});

// 3. Smoke-test covey_timetravel (300-frame rewind + speculative fork)
await runTest("covey_timetravel WASM (300-frame rewind + speculative fork)", async () => {
  const { exports: ex, memory, byteLength } = await loadWasm("covey_timetravel/app.wasm");
  const h = ex.init(520, 340);
  assert(ex.get_max_frames() === 300, "Expected 300-frame snapshot buffer");
  ex.scrub(h, 20);
  assert(ex.get_mean_divergence(h) === 0, "Pre-fork divergence must be exactly 0.0");
  ex.scrub(h, 180);
  const divComet = ex.get_mean_divergence(h);
  assert(divComet > 1.0, `Expected positive fork divergence at frame 180, got ${divComet}`);
  ex.scrub(h, 75);
  assert(ex.fork_here(h, 1) === 75, "fork_here should record frame 75");
  ex.scrub(h, 210);
  const divImpulse = ex.get_mean_divergence(h);
  assert(divImpulse > 10.0, `Expected strong impulse divergence at 210, got ${divImpulse}`);
  const ptr = ex.fb_ptr(h) >>> 0;
  assert(new Uint8Array(memory.buffer, ptr, 520 * 340 * 4)[3] === 255, "Framebuffer alpha mismatch");
  ex.destroy(h);
  return `${(byteLength / 1024).toFixed(1)}KB, comet_div=${divComet.toFixed(1)}px, impulse_div=${divImpulse.toFixed(1)}px`;
});

// 4. Smoke-test covey_relations (Typed OneToMany + Cascading cleanup)
await runTest("covey_relations WASM (typed OneToMany + cascading cleanup)", async () => {
  const { exports: ex, memory, byteLength } = await loadWasm("covey_relations/app.wasm");
  const h = ex.init(520, 340);
  ex.step(h, 0.016);
  const live0 = ex.get_live_count(h);
  const cmd0 = ex.get_edge_counts(h, 0);
  const dock0 = ex.get_edge_counts(h, 1);
  assert(live0 === 45 && cmd0 === 6 && dock0 === 30, `Unexpected initial graph: live=${live0} cmd=${cmd0} dock=${dock0}`);
  const cascaded = ex.destroy_selected(h);
  assert(cascaded === 6, `Destroying a Flagship must cascade to 6 entities (1 Flagship + 5 Fighters), got ${cascaded}`);
  assert(ex.get_live_count(h) === 39, "Expected 39 live entities post-cascade");
  assert(ex.get_edge_counts(h, 0) === 5 && ex.get_edge_counts(h, 1) === 25, "OneToMany edges did not auto-unlink cleanly");
  const ev = dec.decode(new Uint8Array(memory.buffer, ex.get_last_event_ptr(h) >>> 0, ex.get_last_event_len(h) >>> 0));
  assert(ev.includes("CASCADE") && ev.includes("0 dangling"), `Unexpected event log: ${ev}`);
  ex.destroy(h);
  return `${(byteLength / 1024).toFixed(1)}KB, cascade=${cascaded} ent, edges [6,30]->[5,25]`;
});

// 5. Smoke-test covey_ui (Clay Flexbox + SDF UI Rasterizer + Live MCP JSON-RPC)
await runTest("covey_ui WASM (Flexbox + SDF raster + 5 MCP JSON-RPC handlers)", async () => {
  const { exports: ex, memory, byteLength } = await loadWasm("covey_ui/app.wasm");
  const h = ex.init(560, 340);
  function rpc(obj) {
    const raw = enc.encode(JSON.stringify(obj));
    const p = ex.__wasm_alloc(raw.length, 16) >>> 0;
    new Uint8Array(memory.buffer, p, raw.length).set(raw);
    const outLen = ex.mcp_call(h, p, raw.length);
    const outPtr = ex.mcp_reply_ptr(h) >>> 0;
    const str = dec.decode(new Uint8Array(memory.buffer, outPtr, outLen));
    ex.__wasm_free(p);
    return JSON.parse(str);
  }
  const rInspect = rpc({ jsonrpc: "2.0", id: 1, method: "inspect", params: {} });
  assert(rInspect.result.reflow_mode === "row-sidebar" && rInspect.result.layout_nodes === 19, "Wide inspect mismatch");
  const rStep = rpc({ jsonrpc: "2.0", id: 2, method: "step", params: {} });
  assert(rStep.result.tick === 2, "step did not advance tick");
  const rTheme = rpc({ jsonrpc: "2.0", id: 3, method: "set_theme", params: { theme: "sunset" } });
  assert(rTheme.result.theme === "sunset" && ex.get_theme_id(h) === 2, "set_theme failed");
  const rExplain = rpc({ jsonrpc: "2.0", id: 4, method: "explain", params: {} });
  assert(rExplain.result.systems.length === 4, "explain systems mismatch");
  const rWidgets = rpc({ jsonrpc: "2.0", id: 5, method: "list_widgets", params: {} });
  assert(rWidgets.result.count === 19 && rWidgets.result.widgets.length === 19, "list_widgets count mismatch");
  // Responsive reflow check (< 450px switches to col-stacked)
  ex.set_viewport(h, 360, 320);
  ex.set_wireframe(h, 1);
  const rNarrow = rpc({ jsonrpc: "2.0", id: 6, method: "inspect", params: {} });
  assert(rNarrow.result.reflow_mode === "col-stacked" && rNarrow.result.wireframe === true, "Narrow reflow/wireframe failed");
  ex.destroy(h);
  return `${(byteLength / 1024).toFixed(1)}KB, 19 flex nodes, 5/5 MCP RPCs + responsive reflow OK`;
});

console.log(`\nSummary: ${passed} passed, ${failed} failed`);
process.exit(failed > 0 ? 1 : 0);
