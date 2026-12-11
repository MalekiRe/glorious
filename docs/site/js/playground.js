// Glorious Playground Controller
// Clean Rust-Playground-style toolbar + 50/50 split pane + 10-target explorer
// + Compare with Rust/Zig/CUDA switcher + compressed share URLs + downloads.

import { runWasmBytes } from './browser-host.js';
import {
  loadGloriousCompiler,
  extractDiagnostics,
  extractTextOutput,
  extractWasmBytes,
  isCompileOk,
} from './compiler-loader.js';
import { createCodeEditor, highlightCode, escapeHtml } from './syntax.js';
import { renderAriadneHtml } from './ariadne.js';
import {
  encodeCodeToHash,
  decodeCodeFromHash,
  parseHashParams,
  setHashParams,
  downloadBlob,
  copyToClipboard,
  showToast,
} from './share.js';

const PRESETS = [
  {
    id: 'linear-tx',
    label: 'Linear Transaction (Use<[1, 1]>)',
    defaultTarget: 'wasm',
    code: `// True linear types: forgetting to consume \`tx\` is a compile error, not a silent drop.
struct TxToken { id: i64 }
impl Use<[1, 1]> for TxToken {}

fn commit(tx: TxToken) -> String {
    let TxToken { id } = tx;
    "committed tx #" + id.to_string()
}

fn rollback(tx: TxToken) -> String {
    let TxToken { id } = tx;
    "rolled back tx #" + id.to_string()
}

fn transfer(id: i64, amount: i64) -> String {
    let tx = TxToken { id: id };
    // Ordinary library \`if\` / \`else\` safely shares linear \`tx\` across mutually exclusive branches:
    if(amount > 10000) {
        rollback(tx)
    } else {
        commit(tx)
    }
}

fn main() / {Console} {
    println(transfer(101, 500));
    println(transfer(102, 25000))
}`,
  },
  {
    id: 'effects',
    label: 'Zero-Color Algebraic Effects',
    defaultTarget: 'wasm',
    code: `// Swap real vs. deterministic test handlers at the edge — zero mocks, zero async coloring.
use std::vec::{Vec};

effect AppClock { [1, 1] now_ms() -> i64 }
effect Audit    { [1, 1] record(entry: String) -> () }

fn place_order(sku: &str, qty: i64) -> i64 / {AppClock, Audit} {
    let ts = now_ms();
    record("t=" + ts.to_string() + " sku=" + sku + " qty=" + qty.to_string());
    ts + qty
}

fn run_prod<T, E: EffectRow>(body: fn() -> T / AppClock + Audit + E) -> T / Console + E {
    handle (handle body() {
        now_ms() => 1700000000
    }) {
        record(msg) => println("[PROD] " + msg)
    }
}

fn run_test<T, E: EffectRow>(body: fn() -> T / AppClock + Audit + E) -> (T, Vec<String>) / E {
    let mut clock = 1000i64;
    let mut logs: Vec<String> = Vec::new();
    let res = handle (handle body() {
        now_ms() => { let t = clock; clock += 50; t }
    }) {
        record(msg) => { Vec::push(&mut logs, msg); () }
    };
    (res, logs)
}

fn main() / {Console} {
    let prod_id = run_prod(fn() { place_order("gpu-node", 4) });
    println("prod receipt: " + prod_id.to_string());

    let (test_id, logs) = run_test(fn() {
        let a = place_order("widget", 2);
        let b = place_order("gadget", 5);
        a + b
    });
    println("test receipt: " + test_id.to_string() + ", captured " + logs.len().to_string() + " logs");
    for(0usize..logs.len()) { i => println("  [" + i.to_string() + "] " + logs[i].as_str()) }
}`,
  },
  {
    id: 'library-control-flow',
    label: 'User-Defined Control Flow & Labels',
    defaultTarget: 'wasm',
    code: `// Custom \`unless\` and \`retry(n)\` written as ordinary functions — zero macros!
fn unless<F, E: EffectRow>(cond: Bool, body: F) / E
where F: Fn<(), Output = (), Effects = E> {
    if(not(cond)) { body() };
}

fn retry<T, Err, F, E: EffectRow>(attempts: usize, body: F) -> Result<T, Err> / E
where F: Fn<(usize,), Output = Result<T, Err>, Effects = E> {
    for(1usize..attempts) { i =>
        if(body(i)) { v => return(Ok(v), @retry) };
    };
    body(attempts)
}

fn parse_port(raw: Option<&str>) -> Result<i64, &'static str> {
    let text = (raw or { Err("missing port") }).?(@parse_port);
    let port = (text.parse_int() or { Err("not an integer") }).?(@parse_port);
    if(port < 1 or { port > 65535 }) { return(Err("out of range"), @parse_port) };
    Ok(port)
}

fn main() / {Console} {
    unless(10 < 3) {
        println("unless: condition was false, ran body")
    };
    let port = parse_port(Some("8080")) else { _ => 0 };
    println("parsed port via .?(@parse_port): " + port.to_string());

    let outcome = retry(3) { attempt =>
        println("attempt #" + attempt.to_string() + "...");
        if(attempt == 3) { Ok("connected") }
        else { Err("timeout") }
    };
    let status = outcome else { err => err };
    println("result: " + status)
}`,
  },
  {
    id: 'gpu-kernel',
    label: '#[gpu_kernel] Safe SAXPY (WGSL / PTX / SPIR-V)',
    defaultTarget: 'wgsl',
    code: `// Zero-unsafe GPU kernel: inspect WGSL, PTX (sm_86 / sm_120a), SPIR-V, and GPU Inspect!
use std::gpu::{GpuSlice, GpuMutSlice, global_id_x, gpu_f32_fma};

#[gpu_kernel]
#[fast_math]
pub fn saxpy(a: f32, x_ptr: u64, y_ptr: u64, n: u32) {
    let x: GpuSlice<f32> = GpuSlice::new(x_ptr, n);
    let y: GpuMutSlice<f32> = GpuMutSlice::new(y_ptr, n);
    let i = global_id_x();
    if(i < n) {
        y.set(i, gpu_f32_fma(a, x.get(i), y.get(i)))
    };
}

fn main() / {Console} {
    println("Switch target tabs above to inspect WGSL, PTX, SPIR-V, or GPU Inspect!")
}`,
  },
  {
    id: 'comptime-spread',
    label: 'Variadic Spread Tuples (H, ..R)',
    defaultTarget: 'wasm',
    code: `// Real variadic generics: one impl handles any tuple arity with zero macro boilerplate.
trait Part {
    fn write_part(Self, out: &mut String);
}

impl Part for () {
    fn write_part(_: (), _: &mut String) {}
}

impl Part for &'static str {
    fn write_part(s: &'static str, out: &mut String) { out.push_str(s) }
}

impl Part for i64 {
    fn write_part(n: i64, out: &mut String) { out.push_str(format(&n).as_str()) }
}

impl<H, ..R> Part for (H, ..R)
where H: Part, R: Part, R: Spread {
    fn write_part(parts: (H, ..R), out: &mut String) {
        let (head, rest) = spread_split(parts);
        Part::write_part(head, out);
        Part::write_part(rest, out)
    }
}

fn main() / {Console} {
    let mut buf = String::new();
    Part::write_part(("%", 0, " = add i64 %", 1, ", %", 2), &mut buf);
    println(buf.as_str())
}`,
  },
  {
    id: 'tool-attrs-defaults',
    label: 'Zero-Macro #[serde::rename] & impl Debug/Eq',
    defaultTarget: 'wasm',
    code: `// Open namespaced tool attributes (#[serde::rename], #[serde::skip]) +
// zero-macro comptime default traits (impl Debug / Eq / Clone for T {})!
use std::comptime::{for_fields, has_field_attr, field_attr};

struct User {
    #[serde::rename = "user_id"]
    pub id: i64,
    #[serde::skip]
    pub secret: String,
    pub name: String
}
impl Debug for User {}
impl Eq for User {}
impl Clone for User {}

trait JsonVal { fn write_json(&Self, out: &mut String) }
impl JsonVal for i64 { fn write_json(n: &i64, out: &mut String) { push_parts(out, (*n,)) } }
impl JsonVal for String {
    fn write_json(s: &String, out: &mut String) { push_parts(out, ("\\"", s.as_str(), "\\"")) }
}

fn to_json<T>(val: &T) -> String {
    let mut out = String::from("{");
    let mut first = true;
    for_fields(val) { fname, fval =>
        if(not(has_field_attr::<T>(fname, "serde::skip"))) {
            if(not(first)) { out += ", " };
            first = false;
            let renamed = field_attr::<T>(fname, "serde::rename");
            let key = if(renamed.len() > 0) { renamed } else { fname };
            push_parts(&mut out, ("\\"", key, "\\": "));
            JsonVal::write_json(fval, &mut out)
        };
    };
    out += "}";
    out
}

fn main() / {Console} {
    let u1 = User { id: 42, secret: String::from("never-emitted"), name: String::from("Ada") };
    let u2 = clone(&u1);
    println("json: " + to_json(&u1));
    println("eq: " + format(&(u1 == u2)))
}`,
  },
  {
    id: 'for-slicing-try',
    label: 'Unified for(0..n), Slicing & .?(@label)',
    defaultTarget: 'wasm',
    code: `// Unified loops, range slicing (xs[1..4], s[0..5]), HashMap indexing, and postfix .?(@label).
use std::hash::{HashMap};

fn parse_double(raw: &str) -> Result<i64, IntParseError> {
    let n = raw.parse::<i64>().?(@parse_double);
    Ok(n << 1i64)
}

fn main() / {Console} {
    let mut xs = Vec::from_array([10i64, 20, 30, 40, 50]);
    for(&mut xs[1..4]) { x => *x += 5i64 };
    let mut mid_sum = 0i64;
    for(xs[1..=3]) { x => mid_sum += *x };

    let title = String::from("Glorious!");
    let mut scores: HashMap<String, i64> = HashMap::new();
    let k = String::from("ada");
    HashMap::insert(&mut scores, String::from("ada"), 10i64);
    scores[&k] += 32i64;

    let doubled = parse_double("21") else { _ => -1i64 };
    println(
        "slice_sum=" + mid_sum.to_string()
        + " prefix=" + title[0..8]
        + " map[ada]=" + scores[&k].to_string()
        + " try=" + doubled.to_string()
    )
}`,
  },
];

const COMPARISONS = [
  {
    id: 'linear-if',
    title: 'Linear if/else',
    otherLang: 'rust',
    otherLabel: 'Rust (Affine Only — Silent Leak)',
    takeaway: 'Rust is affine ([0, 1]), so early returns silently invoke Drop (which cannot fail, take args, or do async I/O). Glorious enforces Use<[1, 1]> linearity across library if/else via mutually exclusive linear capture sharing.',
    glorious: `// Glorious — True Linear Ownership + Library if/else + .?(@label)
struct TxToken { id: usize }
impl Use<[1, 1]> for TxToken {}

fn transfer(amount: u64) -> Result<(), DbErr> / {Db} {
    let tx = begin().?(@transfer);

    if(amount > 10_000) {
        // Omit rollback(tx) => compile error:
        // "linear value \`tx\` is not consumed on all paths"
        rollback(tx);
        return(Ok(()), @transfer)
    };

    // Mutually exclusive branches share linear \`tx\` safely:
    if(amount < 100) { commit_fast(tx) }
    else { commit(tx) }
}`,
    other: `// Rust — Affine [0, 1]: forgetting commit() compiles silently!
fn transfer(db: &mut Db, amount: u64) -> Result<(), DbErr> {
    let tx = db.begin()?;
    tx.debit(amount)?;

    if amount > 10_000 {
        // Compiles with 0 warnings! Drop cannot return Result,
        // take extra arguments, or perform async rollback I/O.
        return Ok(());
    }

    // And you can't pass \`tx\` into two closures representing
    // custom library \`if\` / \`else\` branches without Option/Rc.
    tx.commit()
}`,
  },
  {
    id: 'zero-color-effects',
    title: 'Zero-Color Effects',
    otherLang: 'rust',
    otherLabel: 'Rust (async fn Coloring + Pin + Mocks)',
    takeaway: 'One Glorious function with `/ {Net, Clock}` runs synchronously in tests, concurrently on Linux epoll + work-stealing pool, inside GPU kernels via Hostcall, and in browsers via WASM — just swap the handler at the edge.',
    glorious: `// Glorious — One function, postfix .await, zero coloring, zero Pin
fn fetch_pair(a: &str, b: &str) -> Result<(String, String), NetErr> / {Reactor, Net, Clock} {
    let t1 = spawn_task { http_get(a) };
    let t2 = spawn_task { http_get(b) };
    let body_a = t1.await.?(@fetch_pair);
    let body_b = t2.await.?(@fetch_pair);
    Ok((body_a, body_b))
}

// Unit test: deterministic 0ms in-memory handler
// Production: wrap in run_reactor(...) or run_browser_host(...)`,
    other: `// Rust — Colored async fn, Pin, Send + Sync bounds, trait mocks
#[async_trait] // or manual Pin<Box<dyn Future<...>>>
trait HttpClient: Send + Sync {
    async fn get(&self, url: &str) -> Result<String, NetErr>;
}
trait Sleeper: Send + Sync {
    async fn sleep_ms(&self, ms: u64);
}

async fn fetch_with_retry<H: HttpClient, S: Sleeper>(
    http: &H, clock: &S, url: &str
) -> Result<String, NetErr> {
    for attempt in 1..=3 {
        match http.get(url).await {
            Ok(body) => return Ok(body),
            Err(e) if attempt == 3 => return Err(e),
            Err(_) => clock.sleep_ms(100 * attempt).await,
        }
    }
    unreachable!()
}`,
  },
  {
    id: 'comptime-for-fields',
    title: 'Comptime for_fields',
    otherLang: 'zig',
    otherLabel: 'Zig (@typeInfo) / Rust (Proc Macros)',
    takeaway: 'Glorious combines effect-checked pure `comptime`, zero-macro `impl Debug / Eq / Clone / Hash`, open namespaced `#[ns::attr]` field reflection, and privacy-respecting `std::reflect` — zero derives, zero proc-macro compile tax, and zero runtime reflection overhead in SSA.',
    glorious: `// Glorious — Zero proc macros: #[serde::rename], impl Debug/Eq, for_fields!
struct User {
    #[serde::rename = "user_id"] pub id: i64,
    #[serde::skip]               pub secret: String,
    pub name: String
}
impl Debug for User {}
impl Eq for User {}

fn dump_fields<T>(v: &T) / {Console} {
    for_fields(v) { name, val =>
        if(not(has_field_attr::<T>(name, "serde::skip"))) {
            let renamed = field_attr::<T>(name, "serde::rename");
            let key = if(renamed.len() > 0) { renamed } else { name };
            println(key + " = " + format(val))
        };
    }
}`,
    other: `// Zig — Comptime reflection (no privacy enforcement or ownership)
fn dumpFields(v: anytype) void {
    const info = @typeInfo(@TypeOf(v)).@"struct";
    inline for (info.fields) |f| {
        std.debug.print("{s} = {any}\\n", .{ f.name, @field(v, f.name) });
    }
}

// Rust — Requires a separate proc-macro crate (syn + quote),
// #[derive(Debug, Reflect, Soa)] on every single type, and breaks
// on third-party structs that forgot the derive attribute.`,
  },
  {
    id: 'gpu-kernel-soa',
    title: '#[gpu_kernel] + GpuSoa',
    otherLang: 'cuda',
    otherLabel: 'CUDA C++ (.cu + Manual SoA + Raw Barriers)',
    takeaway: 'One Glorious kernel emits NVIDIA PTX (sm_80..sm_120a), Vulkan SPIR-V, and WebGPU WGSL directly from SSA, enforces barrier convergence with linear `BlockToken<P>`, generates coalesced `GpuSoa<T>`, and catches spills/bank conflicts statically with `glorious-gpu-inspect`.',
    glorious: `// Glorious — PTX + SPIR-V + WGSL from one linear-safe kernel
struct Body { pub px: f32, pub py: f32, pub vx: f32, pub vy: f32 }

#[gpu_kernel]
#[fast_math]
pub fn step_bodies(
    n: u32, dt: f32,
    bodies: &mut GpuSoa<Body>,
    tok: BlockToken<0>
) -> BlockToken<1> {
    let i = gpu_global_id_x();
    if(i < n) {
        bodies.px[i] += bodies.vx[i] * dt;
        bodies.py[i] += bodies.vy[i] * dt
    };
    // Linear barrier token cannot be dropped or skipped on divergent paths!
    gpu_sync_block(tok)
}`,
    other: `// CUDA C++ — Separate nvcc toolchain, manual SoA, unchecked barriers
__global__ void step_bodies(
    uint32_t n, float dt,
    float* __restrict__ px, float* __restrict__ py,
    const float* __restrict__ vx, const float* __restrict__ vy
) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return; // DANGER: if __syncthreads() follows, DEADLOCK!

    px[i] = fmaf(vx[i], dt, px[i]);
    py[i] = fmaf(vy[i], dt, py[i]);
    __syncthreads(); // Unchecked! Also: NVIDIA-only, no WGSL/SPIR-V.
}`,
  },
  {
    id: 'pure-glorious-quic',
    title: 'Pure-Glorious QUIC/Iroh',
    otherLang: 'rust',
    otherLabel: 'Rust (Multi-Crate Async Runtime Stack)',
    takeaway: 'Glorious Iroh (`packages/iroh/`) implements wire-compatible RFC 9000/9001/9002 QUIC v1 + TLS 1.3 + STUN/DISCO/Relay in 3.9k LOC of zero-dependency pure Glorious — and runs identically in-memory in tests, natively on Linux epoll, or compiled to WebAssembly.',
    glorious: `// Glorious — packages/iroh: 3.9k LOC zero-dep QUIC v1 + TLS 1.3 + Iroh
use iroh::endpoint::{Endpoint, EndpointConfig};
use iroh::transport::{UdpSocket};

fn ping_peer(peer: NodeAddr) -> Result<Vec<u8>, IrohErr>
    / {UdpSocket, Clock, Entropy}
{
    let mut ep = Endpoint::bind(EndpointConfig::default()).?(@ping_peer);
    let mut conn = ep.connect(peer).?(@ping_peer);
    let mut stream = conn.open_bi().?(@ping_peer);
    stream.send(b"ping").?(@ping_peer);
    stream.recv_exact(4)
}
// Swap {UdpSocket, Clock, Entropy} => 100% deterministic packet loss
// simulation in unit tests OR real UDP sockets on Linux/Android!`,
    other: `// Rust — Heavy multi-crate stack tied to Tokio + ring/aws-lc-rs
// Cargo.toml pulls 180+ transitive crates (tokio, quinn, rustls,
// iroh-net, hickory-dns, hyper...) with multi-minute cold builds.

async fn ping_peer(ep: &iroh::Endpoint, addr: NodeAddr) -> anyhow::Result<Vec<u8>> {
    let conn = ep.connect(addr, ALPN).await?;
    let (mut send, mut recv) = conn.open_bi().await?;
    send.write_all(b"ping").await?;
    send.finish()?;
    let mut buf = vec![0u8; 4];
    recv.read_exact(&mut buf).await?;
    Ok(buf)
}`,
  },
];

const TARGET_INFO = {
  wasm: { label: 'Run (WASM)', lang: 'plain' },
  diagnostics: { label: 'Check', lang: 'plain' },
  wgsl: { label: 'WGSL', lang: 'wgsl', apiTarget: 'wgsl' },
  'ptx-sm86': { label: 'PTX (sm_86)', lang: 'ptx', apiTarget: 'ptx' },
  'ptx-sm120a': { label: 'PTX (sm_120a)', lang: 'ptx', apiTarget: 'ptx_sm120a', fallbackTarget: 'ptx' },
  spirv: { label: 'SPIR-V', lang: 'spirv', apiTarget: 'spirv' },
  ssa: { label: 'SSA IR', lang: 'ssa', apiTarget: 'ssa' },
  core: { label: 'Core IR', lang: 'core', apiTarget: 'core' },
  c99: { label: 'C99', lang: 'c99', apiTarget: 'c' },
  'gpu-inspect': { label: 'GPU Inspect', lang: 'plain' },
};

async function initPlayground() {
  const compilerPromise = loadGloriousCompiler('..');

  const presetSelect = document.getElementById('preset-select');
  const targetSelect = document.getElementById('pg-target-select');
  const runBtn = document.getElementById('pg-run-btn');
  const compareToggleBtn = document.getElementById('pg-compare-btn');
  const shareBtn = document.getElementById('pg-share-btn');
  const downloadDrop = document.getElementById('pg-download-dropdown');
  const downloadBtn = document.getElementById('pg-download-btn');
  const resetBtn = document.getElementById('pg-reset-btn');

  const editorMount = document.getElementById('pg-editor-mount');
  const outputWrap = document.getElementById('pg-output-wrap');
  const targetBtns = Array.from(document.querySelectorAll('[data-pg-target]'));
  const statusEl = document.getElementById('pg-status');
  const statsEl = document.getElementById('pg-stats');
  const copyOutBtn = document.getElementById('pg-copy-out-btn');

  const comparePanel = document.getElementById('compare-panel');
  const compareTabsEl = document.getElementById('compare-tabs');
  const compareCloseBtn = document.getElementById('compare-close-btn');
  const compareGloriousCode = document.getElementById('compare-glorious-code');
  const compareOtherTitle = document.getElementById('compare-other-title');
  const compareOtherCode = document.getElementById('compare-other-code');
  const compareTakeaway = document.getElementById('compare-takeaway');
  const compareLoadBtn = document.getElementById('compare-load-btn');

  for (const p of PRESETS) {
    const opt = document.createElement('option');
    opt.value = p.id;
    opt.textContent = p.label;
    presetSelect.appendChild(opt);
  }

  let activePreset = PRESETS[0];
  let activeTarget = 'wasm';
  let gpuInspectArch = 'sm_86';
  let lastRawOutput = '';
  let lastWasmBytes = null;
  let lastWgslText = '';
  let lastPtxText = '';
  let activeCompare = COMPARISONS[0];
  let runSeq = 0;

  const editor = createCodeEditor(editorMount, {
    value: activePreset.code,
    lang: 'glorious',
    fill: true,
    ariaLabel: 'Glorious Playground editor',
    onRunShortcut() {
      runActiveTarget();
    },
  });

  function setStatus(text, cls = '') {
    statusEl.textContent = text;
    statusEl.className = 'pane-status' + (cls ? ' ' + cls : '');
  }

  function setStats(html) {
    statsEl.innerHTML = html;
  }

  function selectTarget(targetId, autoRun = true) {
    if (!TARGET_INFO[targetId]) targetId = 'wasm';
    activeTarget = targetId;
    if (targetSelect) targetSelect.value = targetId;
    targetBtns.forEach((b) => b.classList.toggle('active', b.dataset.pgTarget === targetId));
    if (autoRun) runActiveTarget();
  }

  targetSelect?.addEventListener('change', () => {
    selectTarget(targetSelect.value, true);
  });

  targetBtns.forEach((btn) => {
    btn.addEventListener('click', () => selectTarget(btn.dataset.pgTarget, true));
  });

  async function compileTargetWithFallback(compiler, src, info) {
    try {
      const res = await compiler.compileTarget(src, info.apiTarget);
      if (res && !res.unavailable) return res;
    } catch (err) {
      if (!info.fallbackTarget) throw err;
    }
    if (info.fallbackTarget) {
      return await compiler.compileTarget(src, info.fallbackTarget);
    }
    return await compiler.compileTarget(src, info.apiTarget);
  }

  async function runActiveTarget() {
    const seq = ++runSeq;
    const target = activeTarget;
    const info = TARGET_INFO[target];
    const src = editor.getValue();

    setStatus(`Running…`, 'busy');
    if (runBtn) runBtn.disabled = true;

    try {
      const compiler = await compilerPromise;
      if (seq !== runSeq) return;

      if (!compiler.available) {
        lastRawOutput = '';
        outputWrap.innerHTML = renderAriadneHtml(
          `Note: In-browser compiler (gloriousc.wasm) is not loaded yet.\n` +
          `Target "${info.label}" requires docs/site/compiler/compiler-api.js.\n\n` +
          `You can still edit Glorious code, compare with Rust/Zig/CUDA, share URLs, and download .glorious source.`,
          { title: `${info.label} — Compiler Offline` }
        );
        setStatus('Offline mode', '');
        setStats(`<span class="pg-stat-item">Source: <strong>${src.length} B</strong></span>`);
        return;
      }

      const t0 = performance.now();

      if (target === 'wasm') {
        const res = await compiler.compileWasm(src);
        if (seq !== runSeq) return;
        const compileMs = performance.now() - t0;
        const wasmBytes = extractWasmBytes(res);
        const diag = extractDiagnostics(res);

        if (!wasmBytes || !isCompileOk(res)) {
          lastRawOutput = diag || 'WASM compilation failed.';
          outputWrap.innerHTML = renderAriadneHtml(lastRawOutput);
          setStatus(`Error · ${compileMs.toFixed(0)}ms`, 'err');
          setStats(`<span class="pg-stat-item">Compile: <strong>${compileMs.toFixed(1)} ms</strong></span>`);
          return;
        }

        lastWasmBytes = wasmBytes;
        const runRes = await runWasmBytes(wasmBytes);
        if (seq !== runSeq) return;
        const combined = runRes.stdout + (runRes.stderr ? `\n[stderr]\n${runRes.stderr}` : '');
        lastRawOutput = combined;
        outputWrap.innerHTML = combined
          ? `<pre class="output-pre">${escapeHtml(combined)}</pre>`
          : `<div class="output-empty">(Program exited with code ${runRes.exitCode}, no stdout)</div>`;
        setStatus(runRes.exitCode === 0 ? 'OK' : `Exit ${runRes.exitCode}`, runRes.exitCode === 0 ? 'ok' : 'err');
        setStats(
          `<span class="pg-stat-item">Compile: <strong>${compileMs.toFixed(1)} ms</strong></span>` +
          `<span class="pg-stat-item">Run: <strong>${runRes.elapsedMs.toFixed(1)} ms</strong></span>` +
          `<span class="pg-stat-item">WASM: <strong>${(wasmBytes.length / 1024).toFixed(1)} KB</strong></span>`
        );
        return;
      }

      if (target === 'diagnostics') {
        const res = await compiler.check(src);
        if (seq !== runSeq) return;
        const ms = performance.now() - t0;
        const diag = extractDiagnostics(res);
        lastRawOutput = diag;
        const ok = isCompileOk(res) && !diag.trim();
        outputWrap.innerHTML = renderAriadneHtml(diag);
        setStatus(ok ? `0 errors · ${ms.toFixed(1)}ms` : `Error · ${ms.toFixed(1)}ms`, ok ? 'ok' : 'err');
        setStats(`<span class="pg-stat-item">Check: <strong>${ms.toFixed(1)} ms</strong></span>`);
        return;
      }

      if (target === 'gpu-inspect') {
        const arch = gpuInspectArch;
        const res = await compiler.gpuInspect(src, arch);
        if (seq !== runSeq) return;
        const ms = performance.now() - t0;
        const text = extractTextOutput(res) || extractDiagnostics(res);
        lastRawOutput = text;
        outputWrap.innerHTML = `
          <div class="gpu-inspect-bar">
            <span><strong>glorious-gpu-inspect</strong> — spills, 32-bank SMEM conflicts &amp; occupancy</span>
            <label style="display:inline-flex;align-items:center;gap:6px;">
              Arch:
              <select id="gpu-arch-select" class="pg-select" style="padding:3px 7px;font-size:0.75rem;">
                ${['sm_80', 'sm_86', 'sm_89', 'sm_90', 'sm_120a']
                  .map((a) => `<option value="${a}"${a === arch ? ' selected' : ''}>${a}</option>`)
                  .join('')}
              </select>
            </label>
          </div>
          ${renderAriadneHtml(text, { title: `GPU Inspect (${arch})`, emptyMessage: `✓ No spills, bank conflicts, or divergent barriers detected on ${arch}.` })}
        `;
        document.getElementById('gpu-arch-select')?.addEventListener('change', (e) => {
          gpuInspectArch = e.target.value;
          runActiveTarget();
        });
        setStatus(`${arch} · ${ms.toFixed(0)}ms`, 'ok');
        setStats(`<span class="pg-stat-item">Arch: <strong>${arch}</strong></span><span class="pg-stat-item">Time: <strong>${ms.toFixed(1)} ms</strong></span>`);
        return;
      }

      const res = await compileTargetWithFallback(compiler, src, info);
      if (seq !== runSeq) return;
      const ms = performance.now() - t0;
      const diag = extractDiagnostics(res);
      const code = extractTextOutput(res);

      if (!isCompileOk(res) && diag && !code) {
        lastRawOutput = diag;
        outputWrap.innerHTML = renderAriadneHtml(diag, { title: `${info.label} Error` });
        setStatus(`Error · ${ms.toFixed(0)}ms`, 'err');
        setStats(`<span class="pg-stat-item">Compile: <strong>${ms.toFixed(1)} ms</strong></span>`);
        return;
      }

      const finalText = code || diag || `// Empty output for ${info.label}`;
      lastRawOutput = finalText;
      if (target === 'wgsl') lastWgslText = finalText;
      if (target === 'ptx-sm86' || target === 'ptx-sm120a') lastPtxText = finalText;

      outputWrap.innerHTML = `<pre class="output-code">${highlightCode(finalText, info.lang)}</pre>`;
      setStatus(`${ms.toFixed(1)}ms`, 'ok');
      setStats(
        `<span class="pg-stat-item">Target: <strong>${info.label}</strong></span>` +
        `<span class="pg-stat-item">Lines: <strong>${finalText.split('\n').length}</strong></span>`
      );
    } catch (err) {
      if (seq !== runSeq) return;
      const msg = err && err.message ? err.message : String(err);
      lastRawOutput = msg;
      outputWrap.innerHTML = renderAriadneHtml(msg, { title: `${info.label} Exception` });
      setStatus('Error', 'err');
    } finally {
      if (seq === runSeq && runBtn) runBtn.disabled = false;
    }
  }

  presetSelect.addEventListener('change', () => {
    const found = PRESETS.find((p) => p.id === presetSelect.value);
    if (!found) return;
    activePreset = found;
    editor.setValue(found.code);
    selectTarget(found.defaultTarget || 'wasm', true);
  });

  runBtn.addEventListener('click', () => runActiveTarget());

  resetBtn.addEventListener('click', () => {
    editor.setValue(activePreset.code);
    runActiveTarget();
  });

  copyOutBtn?.addEventListener('click', () => {
    if (!lastRawOutput) { showToast('Nothing to copy yet'); return; }
    copyToClipboard(lastRawOutput, 'Output copied');
  });

  shareBtn.addEventListener('click', async () => {
    const encoded = await encodeCodeToHash(editor.getValue());
    setHashParams({ code: encoded, target: activeTarget }, true);
    copyToClipboard(window.location.href, 'Share URL copied');
  });

  downloadBtn.addEventListener('click', (e) => {
    e.stopPropagation();
    downloadDrop.classList.toggle('open');
  });
  document.addEventListener('click', () => downloadDrop.classList.remove('open'));

  async function handleDownload(kind) {
    downloadDrop.classList.remove('open');
    const src = editor.getValue();
    if (kind === 'glorious') {
      downloadBlob(src, 'main.glorious', 'text/plain;charset=utf-8');
      showToast('Downloaded main.glorious');
      return;
    }

    const compiler = await compilerPromise;
    if (kind === 'wasm') {
      let bytes = lastWasmBytes;
      if (compiler.available) {
        const res = await compiler.compileWasm(src);
        bytes = extractWasmBytes(res);
      }
      if (!bytes) { showToast('Compile to WASM first'); return; }
      downloadBlob(bytes, 'glorious_app.wasm', 'application/wasm');
      showToast(`Downloaded glorious_app.wasm (${bytes.length} B)`);
      return;
    }
    if (kind === 'wgsl') {
      let text = lastWgslText;
      if (compiler.available) {
        const res = await compiler.compileTarget(src, 'wgsl');
        if (isCompileOk(res)) text = extractTextOutput(res);
      }
      if (!text) { showToast('No WGSL output available'); return; }
      downloadBlob(text, 'kernel.wgsl', 'text/plain;charset=utf-8');
      showToast('Downloaded kernel.wgsl');
      return;
    }
    if (kind === 'ptx') {
      let text = lastPtxText;
      if (compiler.available) {
        const res = await compileTargetWithFallback(compiler, src, TARGET_INFO['ptx-sm86']);
        if (isCompileOk(res)) text = extractTextOutput(res);
      }
      if (!text) { showToast('No PTX output available'); return; }
      downloadBlob(text, 'kernel_sm86.ptx', 'text/plain;charset=utf-8');
      showToast('Downloaded kernel_sm86.ptx');
    }
  }

  document.querySelectorAll('[data-download-kind]').forEach((btn) => {
    btn.addEventListener('click', () => handleDownload(btn.dataset.downloadKind));
  });

  // Compare with Rust / Zig / CUDA Switcher
  function renderComparison(comp) {
    activeCompare = comp;
    compareTabsEl.querySelectorAll('.compare-tab').forEach((b) => {
      b.classList.toggle('active', b.dataset.cmpId === comp.id);
    });
    compareGloriousCode.innerHTML = highlightCode(comp.glorious, 'glorious');
    compareOtherTitle.textContent = comp.otherLabel;
    compareOtherCode.innerHTML = highlightCode(comp.other, comp.otherLang);
    compareTakeaway.innerHTML = `<strong>Why it matters:</strong> ${escapeHtml(comp.takeaway)}`;
  }

  compareTabsEl.innerHTML = '';
  for (const c of COMPARISONS) {
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'compare-tab' + (c === activeCompare ? ' active' : '');
    btn.dataset.cmpId = c.id;
    btn.textContent = c.title;
    btn.addEventListener('click', () => renderComparison(c));
    compareTabsEl.appendChild(btn);
  }
  renderComparison(activeCompare);

  function setCompareOpen(open) {
    comparePanel.classList.toggle('open', open);
    compareToggleBtn.classList.toggle('btn-active', open);
  }
  compareToggleBtn.addEventListener('click', () => setCompareOpen(!comparePanel.classList.contains('open')));
  compareCloseBtn.addEventListener('click', () => setCompareOpen(false));

  compareLoadBtn.addEventListener('click', () => {
    editor.setValue(activeCompare.glorious);
    setCompareOpen(false);
    const nextTarget = activeCompare.id === 'gpu-kernel-soa' ? 'wgsl' : 'diagnostics';
    selectTarget(nextTarget, true);
    showToast(`Loaded "${activeCompare.title}"`);
  });

  // Draggable split-pane resizer
  const workspaceEl = document.getElementById('pg-workspace');
  const splitterEl = document.getElementById('pg-splitter');
  if (workspaceEl && splitterEl) {
    let dragging = false;
    splitterEl.addEventListener('mousedown', () => {
      dragging = true;
      splitterEl.classList.add('dragging');
      document.body.style.userSelect = 'none';
    });
    window.addEventListener('mousemove', (e) => {
      if (!dragging) return;
      const rect = workspaceEl.getBoundingClientRect();
      const pct = Math.min(78, Math.max(22, ((e.clientX - rect.left) / rect.width) * 100));
      workspaceEl.style.gridTemplateColumns = `minmax(0, ${pct}fr) 5px minmax(0, ${100 - pct}fr)`;
    });
    window.addEventListener('mouseup', () => {
      if (!dragging) return;
      dragging = false;
      splitterEl.classList.remove('dragging');
      document.body.style.userSelect = '';
    });
  }

  // Restore URL hash state (`#code=...&target=...&compare=1`)
  const params = parseHashParams();
  if (params.compare === '1') setCompareOpen(true);
  if (params.code) {
    const decoded = await decodeCodeFromHash(params.code);
    if (decoded !== null) editor.setValue(decoded);
  }
  if (params.target) {
    const mapAlias = { ptx: 'ptx-sm86', output: 'wasm' };
    const resolved = mapAlias[params.target] || params.target;
    if (TARGET_INFO[resolved]) activeTarget = resolved;
  }

  selectTarget(activeTarget, true);
}

initPlayground();
