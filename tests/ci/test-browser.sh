#!/bin/sh
# End-to-End CPU-Only Test Suite for First-Class `std` in the Browser (`std::browser` +
# `stage2::wasm::bindgen` Browser Host JS/TS Runtime).
#
# Verifies:
#   1. Generated `createBrowserHost` / `loadGloriousBrowser` `.mjs` + `.d.ts` from `bindgen.glorious`
#   2. ONE polymorphic Glorious app (`/ {Console, Clock, Entropy, FileWrite, FileRead}`) running:
#        - Natively on Linux x86-64 via `std::host::run_host`
#        - Natively on Linux CPU via pure-Glorious `std::browser::run_browser_mock`
#        - In WebAssembly (`wasm32`, both unopt & `wasm-opt -O2`) via `std::browser::run_browser_host`
#          inside Node.js with the generated JS Browser Host glue — byte-for-byte matching stdout!
#   3. Browser-specific effects (`BrowserDom` + Canvas 2D, `BrowserStorage`, `BrowserHttp`,
#      `BrowserTimer`/`Sleep`, `BrowserWebGpu` dispatching a REAL Glorious-emitted WGSL compute shader!)
#   4. Browser `--lib` linear memory string marshaling (`glorious_alloc`/`glorious_free`)
#   5. `wasm-opt -O2` validation on every `.wasm`, `.d.ts` verification, `tests/ci/test-wasm.sh` regression,
#      and `glorious2-base check --library library compiler/glorious2.glorious`.
#
# Strictly CPU-only (zero CUDA/Vulkan execution).
# Usage:
#   GLORIOUS=/tmp/g2-browser sh tests/ci/test-browser.sh
set -eu
ulimit -c 0

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
if [ ! -x "$G" ] && command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
fi
WASM_OPT=${WASM_OPT:-$(command -v wasm-opt 2>/dev/null || true)}
NODE=${NODE:-$(command -v node)}

if [ ! -x "$G" ]; then
    echo "test-browser.sh: compiler not found at $G (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi

export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
if [ -z "${GLORIOUS_RT:-}" ]; then
    if [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
        export GLORIOUS_RT="$root/compiler/runtime/libglorious_rt.a"
    elif [ -f /tmp/g2-wasm-rt.a ]; then
        export GLORIOUS_RT=/tmp/g2-wasm-rt.a
    fi
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/g2-browser-suite.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0

ok() {
    pass=$((pass + 1))
    printf '  [PASS] %s\n' "$1"
}

bad() {
    fail=$((fail + 1))
    printf '  [FAIL] %s: %s\n' "$1" "$2" >&2
}

run_cpu() {
    nice -n 19 ionice -c 3 timeout 30s "$@"
}

opt_wasm() {
    in_w=$1
    out_w=$2
    if [ -n "$WASM_OPT" ] && [ -x "$WASM_OPT" ]; then
        run_cpu "$WASM_OPT" -O2 "$in_w" -o "$out_w"
    else
        run_cpu "$NODE" -e 'const fs=require("fs"); if(!WebAssembly.validate(fs.readFileSync(process.argv[1]))) process.exit(1);' "$in_w" \
            && cp "$in_w" "$out_w"
    fi
}

echo "=== [1/5] Emit & Validate Browser Host JS/TS Glue from bindgen.glorious ==="

# Compile a tiny Glorious emitter using the real `compiler/stage2/wasm/bindgen/bindgen.glorious`
# (via symlinks inside $tmp so the repository working tree is never touched).
mkdir -p "$tmp/glue_gen/stage2/wasm" "$tmp/glue_gen/stage2/ssa"
ln -s "$root/compiler/stage2/core" "$tmp/glue_gen/stage2/core"
ln -s "$root/compiler/stage2/ssa/ir" "$tmp/glue_gen/stage2/ssa/ir"
ln -s "$root/compiler/stage2/wasm/bindgen" "$tmp/glue_gen/stage2/wasm/bindgen"
cat > "$tmp/glue_gen/stage2/stage2.glorious" << 'EOF'
pub mod core;
pub mod ssa;
pub mod wasm;
EOF
cat > "$tmp/glue_gen/stage2/ssa/ssa.glorious" << 'EOF'
pub mod ir;
pub use ir::{STy, SFn, SProg, new_sprog};
EOF
cat > "$tmp/glue_gen/stage2/wasm/wasm.glorious" << 'EOF'
pub mod bindgen;
EOF
cat > "$tmp/glue_gen/emit_glue.glorious" << 'EOF'
pub mod stage2;
use std::host::{run_host, write_text, args};
use stage2::wasm::bindgen::{emit_browser_host_js, emit_browser_host_dts, emit_js_glue, emit_ts_dts};
use stage2::ssa::ir::{new_sprog};

fn main() {
    run_host({
        let a = match(args()) { Ok(v) => v, Err(_) => std::vec::Vec::new() };
        let out_dir = a[1].as_str();
        let js = emit_browser_host_js();
        let dts = emit_browser_host_dts("glorious_browser");
        let sp = new_sprog();
        let glue = emit_js_glue(&sp, "./app.wasm");
        let glue_dts = emit_ts_dts(&sp, "app");
        let _ = write_text(("" + out_dir + "/browser_host.mjs").as_str(), js.as_str());
        let _ = write_text(("" + out_dir + "/browser_host.d.ts").as_str(), dts.as_str());
        let _ = write_text(("" + out_dir + "/app_glue.mjs").as_str(), glue.as_str());
        let _ = write_text(("" + out_dir + "/app_glue.d.ts").as_str(), glue_dts.as_str());
        ()
    })
}
EOF

if run_cpu "$G" native "$tmp/glue_gen/emit_glue.glorious" -o "$tmp/emit_glue" 2>"$tmp/emit_glue.err" \
   && run_cpu "$tmp/emit_glue" "$tmp" 2>>"$tmp/emit_glue.err"; then
    ok "bindgen.glorious emitted browser_host.mjs, browser_host.d.ts, app_glue.mjs, app_glue.d.ts"
else
    bad "bindgen glue emitter" "$(cat "$tmp/emit_glue.err")"
    exit 1
fi

if run_cpu "$NODE" --check "$tmp/browser_host.mjs" 2>"$tmp/mjs_chk.err" \
   && run_cpu "$NODE" --check "$tmp/app_glue.mjs" 2>>"$tmp/mjs_chk.err"; then
    ok "Node.js syntax check passed for generated browser_host.mjs & app_glue.mjs"
else
    bad "Node.js syntax check" "$(cat "$tmp/mjs_chk.err")"
fi

if run_cpu "$NODE" --input-type=module -e '
import fs from "node:fs";
import { pathToFileURL } from "node:url";

const hostMod = await import(pathToFileURL(process.argv[1]).href);
const glueMod = await import(pathToFileURL(process.argv[2]).href);
if (typeof hostMod.createBrowserHost !== "function") throw new Error("missing createBrowserHost");
if (typeof hostMod.loadGloriousBrowser !== "function") throw new Error("missing loadGloriousBrowser");
if (typeof glueMod.load !== "function") throw new Error("missing legacy load()");
if (typeof glueMod.createBrowserHost !== "function") throw new Error("missing createBrowserHost on app_glue");

const dts = fs.readFileSync(process.argv[3], "utf8");
const glueDts = fs.readFileSync(process.argv[4], "utf8");
for (const sym of [
  "export interface BrowserHostOptions",
  "export interface GloriousBrowserHost",
  "export interface GloriousBrowserInstance",
  "export function createBrowserHost",
  "export function loadGloriousBrowser",
  "glorious_alloc(",
  "glorious_free("
]) {
  if (!dts.includes(sym)) throw new Error("browser_host.d.ts missing: " + sym);
  if (!glueDts.includes(sym)) throw new Error("app_glue.d.ts missing: " + sym);
}
if (!glueDts.includes("export interface GloriousWasmModule") || !glueDts.includes("export function load(")) {
  throw new Error("app_glue.d.ts lost backwards-compatible WasmModule/load declarations");
}
' "$tmp/browser_host.mjs" "$tmp/app_glue.mjs" "$tmp/browser_host.d.ts" "$tmp/app_glue.d.ts"; then
    ok "Generated ESM exports & TypeScript .d.ts contracts verified"
else
    bad "ESM / .d.ts contract check" "verification failed"
fi

echo ""
echo "=== [2/5] Test 1: Same Polymorphic App on Native Linux, Mock CPU, and Browser WASM ==="

mkdir -p "$tmp/t1"
cat > "$tmp/t1/shared_app.glorious" << 'EOF'
use std::host::{Console, Clock, Entropy, FileWrite, FileRead, println, print, eprintln, write_text, read_text, monotonic, now};
use std::random::{HostEntropy, random_u64};

// ONE polymorphic effectful Glorious function — runs identically under:
//   - Native Linux OS (`std::host::run_host`)
//   - Native CPU Unit Test (`std::browser::run_browser_mock`)
//   - Browser / Node.js WebAssembly (`std::browser::run_browser_host`)
pub fn portable_app(path: &str) / {Console, Clock, Entropy, FileWrite, FileRead} {
    println("=== Glorious Portable Effectful App ===");
    print("mode:");
    println("shared-effects");

    let payload = "glorious-opfs-roundtrip:42";
    let wr_ok = match(write_text(path, payload)) { Ok(_) => true, Err(_) => false };
    println(if(wr_ok) { "fs_write:ok" } else { "fs_write:err" });

    let rd = match(read_text(path)) { Ok(s) => s, Err(_) => String::from("ERR") };
    print("fs_read:");
    println(rd.as_str());

    let t0 = monotonic();
    let t1 = monotonic();
    let rt = now();
    println(if(t0 >= 0i64 and { t1 >= t0 } and { rt > 0i64 }) { "clock:ok" } else { "clock:bad" });

    let mut rng = HostEntropy;
    let r1 = match(random_u64(&mut rng)) { Ok(v) => v, Err(_) => 0u64 };
    let r2 = match(random_u64(&mut rng)) { Ok(v) => v, Err(_) => 0u64 };
    println(if(r1 != r2 or { r1 != 0u64 }) { "random:ok" } else { "random:bad" });

    eprintln("diag:portable-ok")
}
EOF

# 1a. Native Linux x86-64 entry point using `std::host::run_host`
cat > "$tmp/t1/main_native.glorious" << EOF
mod shared_app;
use std::host::{run_host};
fn main() / {Console} {
    run_host(fn() { shared_app::portable_app("$tmp/t1/native_file.txt") })
}
EOF

# 1b. Native CPU unit-test entry point using `std::browser::run_browser_mock`
cat > "$tmp/t1/main_mock.glorious" << 'EOF'
mod shared_app;
use std::browser::{run_browser_mock, BrowserMockState};
use std::host::{println};
fn main() / {Console} {
    let mut st = BrowserMockState::new();
    run_browser_mock(&mut st, fn() { shared_app::portable_app("/virtual/mock.txt") });
    let has_file = std::hash::HashMap::contains_key(&st.files, &String::from("/virtual/mock.txt"));
    let has_err = st.stderr.as_str() == "diag:portable-ok\n";
    if(has_file and { has_err }) {
        print_captured(st.stdout.as_str())
    } else {
        println("MOCK_CHECK_FAILED")
    }
}
fn print_captured(s: &str) / {Console} {
    std::host::print(s)
}
EOF

# 1c. Browser WebAssembly entry point using `std::browser::run_browser_host`
cat > "$tmp/t1/main_browser.glorious" << 'EOF'
mod shared_app;
use std::browser::{run_browser_host};
fn main() {
    run_browser_host(fn() { shared_app::portable_app("/opfs/data.txt") })
}
EOF

if run_cpu "$G" native "$tmp/t1/main_native.glorious" -o "$tmp/t1/app_native" 2>"$tmp/t1/nat.err" \
   && run_cpu "$tmp/t1/app_native" >"$tmp/t1/native.out" 2>"$tmp/t1/native.err"; then
    ok "t1a native Linux (std::host::run_host) compiled & executed"
else
    bad "t1a native Linux" "$(cat "$tmp/t1/nat.err")"
fi

if run_cpu "$G" native "$tmp/t1/main_mock.glorious" -o "$tmp/t1/app_mock" 2>"$tmp/t1/mock.err" \
   && run_cpu "$tmp/t1/app_mock" >"$tmp/t1/mock.out"; then
    if cmp -s "$tmp/t1/native.out" "$tmp/t1/mock.out"; then
        ok "t1b native CPU mock (std::browser::run_browser_mock) matches native stdout byte-for-byte"
    else
        bad "t1b native CPU mock" "stdout mismatch vs native"
        diff -u "$tmp/t1/native.out" "$tmp/t1/mock.out" || true
    fi
else
    bad "t1b native CPU mock" "$(cat "$tmp/t1/mock.err")"
fi

if run_cpu "$G" wasm "$tmp/t1/main_browser.glorious" -o "$tmp/t1/app_browser.wasm" 2>"$tmp/t1/wasm.err" \
   && opt_wasm "$tmp/t1/app_browser.wasm" "$tmp/t1/app_browser.opt.wasm" 2>"$tmp/t1/opt.err"; then
    ok "t1c browser WASM compiled & validated with wasm-opt -O2"
    if run_cpu "$NODE" --input-type=module -e '
import fs from "node:fs";
import { pathToFileURL } from "node:url";

const { loadGloriousBrowser } = await import(pathToFileURL(process.argv[1]).href);
const wantOut = fs.readFileSync(process.argv[2], "utf8");
const wantErr = fs.readFileSync(process.argv[3], "utf8");

for (const wasmPath of [process.argv[4], process.argv[5]]) {
  let printed = "";
  let errored = "";
  let rngCalls = 0;
  const app = await loadGloriousBrowser(fs.readFileSync(wasmPath), {
    quiet: true,
    onPrint: (s) => { printed += s; },
    onError: (s) => { errored += s; },
    randomBytes: (out) => { rngCalls++; globalThis.crypto.getRandomValues(out); }
  });
  const rc = app.run();
  if (rc !== 0) throw new Error("non-zero exit code: " + rc);
  if (printed !== wantOut) throw new Error("stdout mismatch (" + wasmPath + "):\nGOT:\n" + printed + "\nWANT:\n" + wantOut);
  if (errored !== wantErr) throw new Error("stderr mismatch (" + wasmPath + "):\nGOT:\n" + errored + "\nWANT:\n" + wantErr);
  if (app.host.stdout !== wantOut) throw new Error("host.stdout buffer mismatch");
  const fileBytes = app.host.fs.get("/opfs/data.txt");
  if (!fileBytes) throw new Error("virtual OPFS file /opfs/data.txt not written");
  const fileText = new TextDecoder().decode(fileBytes);
  if (fileText !== "glorious-opfs-roundtrip:42") throw new Error("virtual FS content mismatch: " + fileText);
  if (rngCalls < 2) throw new Error("expected >= 2 crypto.getRandomValues calls, got " + rngCalls);
}
' "$tmp/browser_host.mjs" "$tmp/t1/native.out" "$tmp/t1/native.err" "$tmp/t1/app_browser.wasm" "$tmp/t1/app_browser.opt.wasm"; then
        ok "t1c Browser WASM (unopt + -O2) matches Linux native stdout byte-for-byte + virtual OPFS + crypto.getRandomValues"
    else
        bad "t1c Browser WASM run" "Node.js verification failed"
    fi
else
    bad "t1c browser WASM compile/opt" "$(cat "$tmp/t1/wasm.err" "$tmp/t1/opt.err" 2>/dev/null)"
fi

echo ""
echo "=== [3/5] Test 2: Browser Effects (DOM, Canvas, Storage, Fetch, Timer, Real WGSL WebGPU Dispatch) ==="

mkdir -p "$tmp/t2"

# First emit a REAL Glorious WebGPU WGSL compute shader via `glorious2 wgsl`!
cat > "$tmp/t2/scale_add_kernel.glorious" << 'EOF'
use std::gpu::{gpu_tid_x, gpu_bid_x, gpu_bdim_x, gpu_ld_global_f32, gpu_st_global_f32};

#[gpu_kernel]
#[export_name = "scale_add"]
pub extern "C" fn scale_add(inp: u64, out: u64, n: u32) {
    let i = gpu_bid_x() * gpu_bdim_x() + gpu_tid_x();
    if(i < n) {
        let x = unsafe { gpu_ld_global_f32(inp, i as u64) };
        let y = x * narrow(2.0) + narrow(1.0);
        unsafe { gpu_st_global_f32(out, i as u64, y) }
    };
}
EOF

if run_cpu "$G" wgsl "$tmp/t2/scale_add_kernel.glorious" -o "$tmp/t2/scale_add.wgsl" 2>"$tmp/t2/wgsl.err"; then
    if grep -q "@compute @workgroup_size" "$tmp/t2/scale_add.wgsl" && grep -q "fn scale_add" "$tmp/t2/scale_add.wgsl"; then
        ok "t2a Glorious WGSL backend emitted real WebGPU compute shader (scale_add.wgsl)"
    else
        bad "t2a WGSL emit" "missing @compute or fn scale_add in emitted WGSL"
    fi
else
    bad "t2a WGSL emit" "$(cat "$tmp/t2/wgsl.err")"
fi

cat > "$tmp/t2/browser_effects.glorious" << 'EOF'
use std::browser::{
    run_browser_host,
    println, print, read_text, write_text,
    fetch_get, fetch_post,
    storage_set, storage_get, storage_remove,
    dom_set_text, dom_get_text, dom_append_html, canvas_draw_rect,
    webgpu_dispatch_f32, timer_sleep_ms, timer_now_ms
};
use std::time::{Duration, sleep};
use std::vec::{Vec};

fn main() {
    run_browser_host(fn() {
        // 1. DOM & Canvas 2D mutations
        let _ = dom_set_text(String::from("#title"), String::from("Glorious WebApp"));
        let got_title = match(dom_get_text(String::from("#title"))) { Ok(s) => s, Err(_) => String::from("ERR") };
        print("dom:");
        println(got_title.as_str());
        let _ = dom_append_html(String::from("#log"), String::from("<p>booted</p>"));
        let _ = dom_append_html(String::from("#log"), String::from("<p>ready</p>"));
        let _ = canvas_draw_rect(String::from("#viewport"), 10.5, 20.25, 100.0, 50.0, String::from("#38bdf8"));

        // 2. localStorage persistence + removal
        let _ = storage_set(String::from("theme"), String::from("dark-solar"));
        let _ = storage_set(String::from("ephemeral"), String::from("drop-me"));
        let _ = storage_remove(String::from("ephemeral"));
        let th = match(storage_get(String::from("theme"))) { Some(v) => v, None => String::from("NONE") };
        let ep = match(storage_get(String::from("ephemeral"))) { Some(v) => v, None => String::from("REMOVED") };
        print("storage:");
        print(th.as_str());
        print("|");
        println(ep.as_str());

        // 3. HTTP fetch GET + POST string marshaling across linear memory
        let g_res = match(fetch_get(String::from("https://api.glorious.web/status"))) {
            Ok(r) => "" + r.status as usize + ":" + r.body.as_str(),
            Err(e) => String::from("ERR:") + e.message.as_str()
        };
        print("http_get:");
        println(g_res.as_str());

        let p_res = match(fetch_post(String::from("https://api.glorious.web/echo"), String::from("hello-utf8-λ"))) {
            Ok(r) => "" + r.status as usize + ":" + r.body.as_str(),
            Err(e) => String::from("ERR:") + e.message.as_str()
        };
        print("http_post:");
        println(p_res.as_str());

        // 4. Timers & std::time::Sleep
        let t_ms = timer_now_ms();
        let _ = timer_sleep_ms(15u64);
        sleep(Duration::from_millis(25u64));
        println(if(t_ms > 0i64) { "timer:ok" } else { "timer:bad" });

        // 5. WebGPU WGSL Compute Dispatch: load real Glorious-emitted WGSL from virtual FS
        let wgsl_src = match(read_text("/shaders/scale_add.wgsl")) {
            Ok(s) => s,
            Err(_) => String::from("MISSING")
        };
        let in_f32: [f32; 4] = [narrow(1.0), narrow(2.0), narrow(3.0), narrow(4.0)];
        match(webgpu_dispatch_f32(wgsl_src.as_str(), "scale_add", 1u32, fixed_slice(&in_f32), 4)) {
            Ok(out_f32) =>
                let mut sum: f64 = 0.0;
                for(0..Vec::len(&out_f32)) { i => sum = sum + widen(out_f32[i]) };
                // Expected: [3.0, 5.0, 7.0, 9.0] -> sum = 24.0
                print("webgpu_sum:");
                let s = format(&sum);
                println(s.as_str());
                let _ = write_text("/out/gpu_done.txt", s.as_str());
                (),
            Err(e) =>
                print("webgpu_err:");
                println(e.message.as_str())
        }
    })
}
EOF

if run_cpu "$G" wasm "$tmp/t2/browser_effects.glorious" -o "$tmp/t2/browser_effects.wasm" 2>"$tmp/t2/wasm.err" \
   && opt_wasm "$tmp/t2/browser_effects.wasm" "$tmp/t2/browser_effects.opt.wasm" 2>"$tmp/t2/opt.err"; then
    ok "t2b browser_effects.wasm compiled & validated with wasm-opt -O2"
    if run_cpu "$NODE" --input-type=module -e '
import fs from "node:fs";
import { pathToFileURL } from "node:url";

const { createBrowserHost, loadGloriousBrowser } = await import(pathToFileURL(process.argv[1]).href);
const wgslText = fs.readFileSync(process.argv[2], "utf8");

for (const wasmPath of [process.argv[3], process.argv[4]]) {
  const host = createBrowserHost({
    quiet: true,
    fs: { "/shaders/scale_add.wgsl": wgslText },
    fetch({ method, url, body }) {
      if (method === "GET" && url === "https://api.glorious.web/status") {
        return { status: 200, body: "{\"ok\":true,\"runtime\":\"browser\"}" };
      }
      if (method === "POST" && url === "https://api.glorious.web/echo") {
        return { status: 201, body: "echo[" + body + "]" };
      }
      return { status: 404, body: "not-found" };
    },
    webgpu({ wgsl, entry, workgroupsX, input, outLen }) {
      if (!wgsl.includes("@compute @workgroup_size(64, 1, 1)")) {
        throw new Error("Expected real Glorious WGSL shader, got: " + wgsl.slice(0, 80));
      }
      if (entry !== "scale_add" || workgroupsX !== 1) {
        throw new Error("Unexpected WebGPU dispatch params: " + entry + " wgx=" + workgroupsX);
      }
      const inView = new DataView(input.buffer, input.byteOffset, input.byteLength);
      const out = new Uint8Array(outLen);
      const outView = new DataView(out.buffer);
      const count = Math.min(input.byteLength, outLen) >>> 2;
      for (let i = 0; i < count; i++) {
        const x = inView.getFloat32(i * 4, true);
        outView.setFloat32(i * 4, x * 2.0 + 1.0, true);
      }
      return out;
    }
  });

  const app = await loadGloriousBrowser(fs.readFileSync(wasmPath), { host });
  const rc = app.run();
  if (rc !== 0) throw new Error("non-zero exit: " + rc);

  const wantStdout = [
    "dom:Glorious WebApp",
    "storage:dark-solar|REMOVED",
    "http_get:200:{\"ok\":true,\"runtime\":\"browser\"}",
    "http_post:201:echo[hello-utf8-λ]",
    "timer:ok",
    "webgpu_sum:24.0",
    ""
  ].join("\n");
  if (host.stdout !== wantStdout) {
    throw new Error("stdout mismatch (" + wasmPath + "):\nGOT:\n" + host.stdout + "\nWANT:\n" + wantStdout);
  }
  if (host.dom.elements.get("#title") !== "Glorious WebApp") throw new Error("DOM #title mismatch");
  if (host.dom.elements.get("#log") !== "<p>booted</p><p>ready</p>") throw new Error("DOM #log mismatch");
  if (host.dom.canvasOps.length !== 1) throw new Error("expected 1 canvas op");
  const cop = host.dom.canvasOps[0];
  if (cop.selector !== "#viewport" || cop.x !== 10.5 || cop.y !== 20.25 || cop.w !== 100 || cop.h !== 50 || cop.color !== "#38bdf8") {
    throw new Error("canvas op mismatch: " + JSON.stringify(cop));
  }
  if (host.storage.get("theme") !== "dark-solar" || host.storage.has("ephemeral")) {
    throw new Error("storage state mismatch");
  }
  if (host.sleptMs !== 40) throw new Error("expected sleptMs=40, got " + host.sleptMs);
  if (host.webgpuLog.length !== 1 || host.webgpuLog[0].entry !== "scale_add") {
    throw new Error("webgpuLog mismatch: " + JSON.stringify(host.webgpuLog));
  }
  const doneTxt = new TextDecoder().decode(host.fs.get("/out/gpu_done.txt") || new Uint8Array());
  if (doneTxt !== "24.0") throw new Error("gpu_done.txt mismatch: " + doneTxt);
}
' "$tmp/browser_host.mjs" "$tmp/t2/scale_add.wgsl" "$tmp/t2/browser_effects.wasm" "$tmp/t2/browser_effects.opt.wasm"; then
        ok "t2b Browser DOM/Canvas/Storage/Fetch/Timer/WebGPU WGSL dispatch verified (unopt + -O2)"
    else
        bad "t2b Browser effects run" "Node.js verification failed"
    fi
else
    bad "t2b browser_effects compile/opt" "$(cat "$tmp/t2/wasm.err" "$tmp/t2/opt.err" 2>/dev/null)"
fi

# Also verify `run_browser_mock` covers ALL browser-specific effects natively on Linux CPU!
cat > "$tmp/t2/browser_effects_mock.glorious" << 'EOF'
use std::browser::{
    run_browser_mock, BrowserMockState,
    println, fetch_get, storage_set, storage_get,
    dom_set_text, dom_get_text, dom_append_html, canvas_draw_rect,
    webgpu_dispatch_wgsl, timer_sleep_ms
};
use std::vec::{Vec};

fn main() / {Console} {
    let mut st = BrowserMockState::new();
    BrowserMockState::set_http_route(&mut st, "https://mock.local/ping", "pong-ok");
    let ok = run_browser_mock(&mut st, fn() -> Bool {
        let _ = dom_set_text(String::from("#h"), String::from("MockTitle"));
        let _ = dom_append_html(String::from("#h"), String::from("!"));
        let h = match(dom_get_text(String::from("#h"))) { Ok(s) => s, Err(_) => String::new() };
        let _ = canvas_draw_rect(String::from("#c"), 1.0, 2.0, 3.0, 4.0, String::from("#fff"));
        let _ = storage_set(String::from("k1"), String::from("v1"));
        let v1 = match(storage_get(String::from("k1"))) { Some(s) => s, None => String::new() };
        let body = match(fetch_get(String::from("https://mock.local/ping"))) { Ok(r) => r.body, Err(_) => String::new() };
        let inp: [u8; 4] = [10u8, 20u8, 30u8, 40u8];
        let mut out: Vec<u8> = Vec::new();
        let n = match(webgpu_dispatch_wgsl("@compute fn k() {}", "k", 2u32, fixed_slice(&inp), &mut out)) { Ok(k) => k, Err(_) => 0 };
        let _ = timer_sleep_ms(12u64);
        h.as_str() == "MockTitle!" and { v1.as_str() == "v1" } and { body.as_str() == "pong-ok" } and { n == 4 } and { out[2] == 30u8 }
    });
    let checks = ok and { st.slept_ms == 12u64 } and { Vec::len(&st.canvas_ops) == 1 }
        and { st.canvas_ops[0].selector.as_str() == "#c" } and { st.canvas_ops[0].w == 3.0 }
        and { Vec::len(&st.webgpu_dispatches) == 1 };
    println(if(checks) { "MOCK_BROWSER_EFFECTS:OK" } else { "MOCK_BROWSER_EFFECTS:BAD" })
}
EOF

if run_cpu "$G" native "$tmp/t2/browser_effects_mock.glorious" -o "$tmp/t2/browser_effects_mock" 2>"$tmp/t2/mock_eff.err" \
   && out_mock=$(run_cpu "$tmp/t2/browser_effects_mock") && [ "$out_mock" = "MOCK_BROWSER_EFFECTS:OK" ]; then
    ok "t2c Native CPU run_browser_mock unit test for DOM/Canvas/Storage/Fetch/WebGPU/Timer"
else
    bad "t2c Native CPU run_browser_mock" "$(cat "$tmp/t2/mock_eff.err" 2>/dev/null) out=${out_mock:-}"
fi

echo ""
echo "=== [4/5] Test 3: Browser --lib Export + Linear-Memory String Marshaling + Regression Gates ==="

cat > "$tmp/t2/browser_lib.glorious" << 'EOF'
use std::browser::{run_browser_host, dom_set_text, storage_set, storage_get};
use std::wasm::{wasm_read_str, wasm_write_str};
use std::intrinsics::{int_or, int_shl};

#[export_name = "greet_and_store"]
pub extern "C" fn greet_and_store(ptr: i32, len: i32) -> i64 {
    run_browser_host(fn() -> i64 {
        let name = unsafe { wasm_read_str(ptr as usize, len as usize) };
        let msg = String::from("Welcome, ") + name.as_str() + "!";
        let _ = dom_set_text(String::from("#greeting"), clone(&msg));
        let _ = storage_set(String::from("last_user"), name);
        let saved = match(storage_get(String::from("last_user"))) { Some(s) => s, None => String::new() };
        let out = msg + " [" + saved.as_str() + "]";
        let (op, ol) = unsafe { wasm_write_str(out.as_str()) };
        int_or(int_shl(op as i64, 32i64), ol as i64)
    })
}
EOF

if run_cpu "$G" wasm --lib "$tmp/t2/browser_lib.glorious" -o "$tmp/t2/browser_lib.wasm" 2>"$tmp/t2/lib.err" \
   && opt_wasm "$tmp/t2/browser_lib.wasm" "$tmp/t2/browser_lib.opt.wasm" 2>"$tmp/t2/lib.opt.err"; then
    if run_cpu "$NODE" --input-type=module -e '
import fs from "node:fs";
import { pathToFileURL } from "node:url";

const { loadGloriousBrowser } = await import(pathToFileURL(process.argv[1]).href);

for (const wasmPath of [process.argv[2], process.argv[3]]) {
  const bytes = fs.readFileSync(wasmPath);
  const mod = await WebAssembly.compile(bytes);
  const meta = JSON.parse(new TextDecoder().decode(WebAssembly.Module.customSections(mod, "glorious.bindgen")[0]));
  if (meta.browserHost !== true) throw new Error("missing browserHost:true in bindgen metadata");

  const inst = await loadGloriousBrowser(bytes, { quiet: true });
  const inp = inst.writeString("Ada");
  const packed = inst.exports.greet_and_store(inp.ptr, inp.len);
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  const res = inst.readString(outPtr, outLen);
  inst.glorious_free(inp.ptr);
  inst.glorious_free(outPtr);
  if (res !== "Welcome, Ada! [Ada]") throw new Error("greet_and_store mismatch: " + res);
  if (inst.host.dom.elements.get("#greeting") !== "Welcome, Ada!") throw new Error("DOM #greeting mismatch");
  if (inst.host.storage.get("last_user") !== "Ada") throw new Error("storage last_user mismatch");
}
' "$tmp/browser_host.mjs" "$tmp/t2/browser_lib.wasm" "$tmp/t2/browser_lib.opt.wasm"; then
        ok "t3a Browser --lib linear-memory UTF-8 marshaling + bindgen metadata (unopt + -O2)"
    else
        bad "t3a Browser --lib run" "Node.js verification failed"
    fi
else
    bad "t3a Browser --lib compile/opt" "$(cat "$tmp/t2/lib.err" "$tmp/t2/lib.opt.err" 2>/dev/null)"
fi

# Regression gate 1: `glorious2 check --library library compiler/glorious2.glorious`
BASE_G=${BASE_GLORIOUS:-$G}
if [ -n "$BASE_G" ] && [ -x "$BASE_G" ]; then
    if run_cpu "$BASE_G" check --library "$root/library" "$root/compiler/glorious2.glorious" 2>"$tmp/base_chk.err"; then
        ok "t3b glorious2-base check --library library compiler/glorious2.glorious"
    else
        bad "t3b glorious2-base check" "$(cat "$tmp/base_chk.err")"
    fi
fi

# Regression gate 2: existing Track K `tests/ci/test-wasm.sh` (32/32 PASS)
if nice -n 19 ionice -c 3 timeout 120s env GLORIOUS="$G" sh "$root/tests/ci/test-wasm.sh" </dev/null >"$tmp/wasm_reg.out" 2>&1; then
    summary=$(grep "WASM SUITE:" "$tmp/wasm_reg.out" || echo "passed")
    ok "t3c tests/ci/test-wasm.sh backwards compatibility ($summary)"
else
    bad "t3c tests/ci/test-wasm.sh regression" "$(tail -n 15 "$tmp/wasm_reg.out")"
fi

echo ""
echo "=== [5/5] Summary ==="
echo "BROWSER SUITE: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
