// Full-Screen Glorious Godbolt & Playground Controller
// Split-pane editor + 10-target explorer + Compare with Rust/Zig/CUDA switcher
// + compressed shareable URLs + Download .wasm / .wgsl / .ptx / .glorious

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
    code: `// True linear types: forgetting to consume \`tx\` is a compile error, not a runtime leak.
struct TxToken { id: usize }
impl Use<[1, 1]> for TxToken {}

fn commit(tx: TxToken) -> String {
    let TxToken { id } = tx;
    format("committed tx #{}", id)
}

fn rollback(tx: TxToken) -> String {
    let TxToken { id } = tx;
    format("rolled back tx #{}", id)
}

fn transfer(id: usize, amount: u64) -> String {
    let tx = TxToken { id: id };
    // Mutually exclusive library \`if\` / \`else\` safely shares linear value \`tx\`:
    if(amount > 10_000) {
        rollback(tx)
    } else {
        commit(tx)
    }
}

fn main() {
    println(transfer(101, 500));
    println(transfer(102, 25_000))
}`,
  },
  {
    id: 'effects',
    label: 'Zero-Color Algebraic Effects',
    defaultTarget: 'wasm',
    code: `// Algebraic effects eliminate async/await coloring and mock trait boilerplate.
effect Emit {
    line(String) -> ()
}

fn emit_stub(name: &str) / {Emit} {
    line(format("define void @{}() {{", name));
    line(String::from("  ret void")) ;
    line(String::from("}"))
}

fn collect<T, E: EffectRow>(body: fn() -> T / Emit + E) -> (T, Vec<String>) / E {
    let mut out = Vec::new();
    let result = handle(body()) {
        line(text, k) => {
            out.push(text);
            k(())
        }
    };
    (result, out)
}

fn main() {
    let (_, lines) = collect(fn() { emit_stub("glorious_entry") });
    for_n(lines.len()) { i => println(lines[i].as_str()) }
}`,
  },
  {
    id: 'library-control-flow',
    label: 'User-Defined Control Flow & Labels',
    defaultTarget: 'wasm',
    code: `// Custom early-exit guard & ?-like helper written as ordinary functions — zero macros.
fn ret_if<T, L>(cond: Bool, val: T, out: L)
where L: Label<T>, T: Use<[1, 1]> {
    when(cond) { return(val, out) }
}

fn try_or<T, E, R, L>(res: Result<T, E>, out: L) -> T
where L: Label<Result<R, E>>, T: Use<[1, 1]>, E: Use<[1, 1]> {
    res else { e => return(Err(e), out) }
}

fn parse_positive(x: i64) -> Result<i64, &'static str> {
    ret_if(x <= 0, Err("must be positive"), @parse_positive);
    Ok(x * 2)
}

fn compute(a: i64, b: i64) -> Result<i64, &'static str> {
    let x = try_or(parse_positive(a), @compute);
    let y = try_or(parse_positive(b), @compute);
    Ok(x + y)
}

fn main() {
    match(compute(10, 11)) {
        Ok(v) => println(format("compute(10, 11) = {}", v)),
        Err(e) => println(format("error: {}", e))
    };
    match(compute(-3, 11)) {
        Ok(v) => println(format("compute(-3, 11) = {}", v)),
        Err(e) => println(format("error: {}", e))
    }
}`,
  },
  {
    id: 'gpu-kernel',
    label: '#[gpu_kernel] SAXPY (WGSL / PTX / SPIR-V)',
    defaultTarget: 'wgsl',
    code: `// Direct multi-target GPU kernel: inspect WGSL, PTX (sm_86 / sm_120a), SPIR-V, and GPU Inspect!
#[gpu_kernel]
#[fast_math]
pub fn saxpy(n: u32, a: f32, x: &[f32], y: &mut [f32]) {
    let i = gpu_global_id_x();
    when(i < n) {
        y[i] = a * x[i] + y[i]
    }
}`,
  },
  {
    id: 'comptime-spread',
    label: 'Variadic Spread Tuples (H, ..R)',
    defaultTarget: 'ssa',
    code: `// Real variadic generics: one impl handles any tuple arity with zero macro_rules! hacks.
trait IrPart {
    fn push_ir(Self, out: &mut String);
}

impl IrPart for () {
    fn push_ir(_: (), _: &mut String) {}
}

impl IrPart for &'static str {
    fn push_ir(s: &'static str, out: &mut String) { out.push_str(s) }
}

impl IrPart for i64 {
    fn push_ir(n: i64, out: &mut String) { out.push_str(n.to_string().as_str()) }
}

impl<H, ..R> IrPart for (H, ..R)
where H: IrPart, R: IrPart, R: Spread {
    fn push_ir(parts: (H, ..R), out: &mut String) {
        let (head, rest) = spread_split(parts);
        IrPart::push_ir(head, out);
        IrPart::push_ir(rest, out)
    }
}

fn main() {
    let mut buf = String::new();
    IrPart::push_ir(("%", 0, " = add i64 %", 1, ", %", 2), &mut buf);
    println(buf.as_str())
}`,
  },
];

// 5 Honest, Punchy Side-by-Side Comparisons (Compare with Rust / Zig / CUDA)
const COMPARISONS = [
  {
    id: 'linear-if',
    title: 'Linear if/else',
    otherLang: 'rust',
    otherLabel: 'Rust (Affine Only — Silent Leak)',
    takeaway: 'Rust is affine ([0, 1]), so early returns silently invoke Drop (which cannot fail, take args, or do async I/O). Glorious enforces Use<[1, 1]> linearity across library if/else/when via mutually exclusive linear capture sharing.',
    glorious: `// Glorious — True Linear Ownership + Library if/else
struct TxToken { id: usize }
impl Use<[1, 1]> for TxToken {}

fn transfer(amount: u64) -> Result<(), DbErr> / {Db} {
    let tx = begin() else { e => return(Err(e), @transfer) };

    when(amount > 10_000) {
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
    glorious: `// Glorious — One function, zero coloring, zero Pin, zero mocks
fn fetch_with_retry(url: &str) -> Result<String, NetErr> / {Net, Clock} {
    let mut attempt = 0;
    loop {
        match(http_get(url)) {
            Ok(body) => return(Ok(body), @fetch_with_retry),
            Err(e) => {
                attempt = attempt + 1;
                when(attempt >= 3) { return(Err(e), @fetch_with_retry) };
                sleep_ms(100 * attempt)
            }
        }
    }
}

// Unit test: deterministic 0ms in-memory handler
// Production: wrap in run_reactor_pool(...) or run_browser_host(...)`,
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
    takeaway: 'Glorious combines effect-checked pure `comptime`, zero-cost trailing-block `for_fields`, and built-in privacy-respecting `std::reflect` — zero derives, zero proc-macro compile tax, and zero runtime reflection overhead in SSA.',
    glorious: `// Glorious — Zero derives, privacy-checked, monomorphized at comptime
struct Particle {
    pub x: f32,
    pub y: f32,
    pub mass: f32
}

fn dump_fields<T>(v: &T) / {Console} {
    for_fields(v) { name, val =>
        println(format("{} = {}", name, val))
    }
}

// Same comptime engine powers 64B-aligned SoaVec<Particle>
// and 256B-coalesced GpuSoa<Particle> with zero derives!`,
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
    when(i < n) {
        bodies.px[i] = bodies.px[i] + bodies.vx[i] * dt;
        bodies.py[i] = bodies.py[i] + bodies.vy[i] * dt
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
    let mut ep = Endpoint::bind(EndpointConfig::default())?;
    let mut conn = ep.connect(peer)?;
    let mut stream = conn.open_bi()?;
    stream.send(b"ping")?;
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
  diagnostics: { label: 'Ariadne Diagnostics', lang: 'plain' },
  wgsl: { label: 'WGSL', lang: 'wgsl', apiTarget: 'wgsl' },
  'ptx-sm86': { label: 'PTX (sm_86)', lang: 'ptx', apiTarget: 'ptx:sm_86', fallbackTarget: 'ptx' },
  'ptx-sm120a': { label: 'PTX (sm_120a)', lang: 'ptx', apiTarget: 'ptx:sm_120a', fallbackTarget: 'ptx' },
  spirv: { label: 'SPIR-V', lang: 'spirv', apiTarget: 'spirv' },
  ssa: { label: 'SSA IR', lang: 'ssa', apiTarget: 'ssa' },
  core: { label: 'Core IR', lang: 'core', apiTarget: 'core' },
  c99: { label: 'C99', lang: 'c99', apiTarget: 'c99', fallbackTarget: 'c' },
  'gpu-inspect': { label: 'GPU Inspect', lang: 'plain' },
};

async function initPlayground() {
  const compilerPromise = loadGloriousCompiler('..');

  const presetSelect = document.getElementById('preset-select');
  const runBtn = document.getElementById('pg-run-btn');
  const checkBtn = document.getElementById('pg-check-btn');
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

  // Populate presets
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
    targetBtns.forEach((b) => b.classList.toggle('active', b.dataset.pgTarget === targetId));
    if (autoRun) runActiveTarget();
  }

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
    const src = editor.getValue();
    const compiler = await compilerPromise;
    const info = TARGET_INFO[activeTarget];

    if (!compiler.available) {
      lastRawOutput = '';
      outputWrap.innerHTML = renderAriadneHtml(
        `Note: In-browser compiler (gloriousc.wasm) is not loaded in this environment yet.\n` +
        `Target "${info.label}" requires docs/site/compiler/compiler-api.js (Track S1).\n\n` +
        `Tip: You can still edit Glorious code, explore the 5 Rust/Zig/CUDA side-by-side comparisons, share compressed #code= URLs, and download .glorious source.`,
        { title: `${info.label} — Waiting for gloriousc.wasm` }
      );
      setStatus('Precompiled / offline mode', '');
      setStats(`<span>Source: <strong>${src.length} B</strong> · ${src.split('\n').length} lines</span>`);
      return;
    }

    setStatus(`Running ${info.label}…`, 'busy');
    const t0 = performance.now();

    try {
      if (activeTarget === 'wasm') {
        const res = await compiler.compileWasm(src);
        const compileMs = performance.now() - t0;
        const wasmBytes = extractWasmBytes(res);
        const diag = extractDiagnostics(res);

        if (!wasmBytes || !isCompileOk(res)) {
          lastRawOutput = diag || 'WASM compilation failed.';
          outputWrap.innerHTML = renderAriadneHtml(lastRawOutput);
          setStatus(`Compile error · ${compileMs.toFixed(0)}ms`, 'err');
          setStats(`<span>Compile: <strong>${compileMs.toFixed(1)} ms</strong></span>`);
          return;
        }

        lastWasmBytes = wasmBytes;
        const runRes = await runWasmBytes(wasmBytes);
        const combined = runRes.stdout + (runRes.stderr ? `\n[stderr]\n${runRes.stderr}` : '');
        lastRawOutput = combined;
        outputWrap.innerHTML = combined
          ? `<pre class="output-pre">${escapeHtml(combined)}</pre>`
          : `<div class="output-empty">(Program exited with code ${runRes.exitCode}, no stdout)</div>`;
        setStatus(runRes.exitCode === 0 ? 'Executed cleanly' : `Exit code ${runRes.exitCode}`, runRes.exitCode === 0 ? 'ok' : 'err');
        setStats(
          `<span class="pg-stat-item">Compile: <strong>${compileMs.toFixed(1)} ms</strong></span>` +
          `<span class="pg-stat-item">Run: <strong>${runRes.elapsedMs.toFixed(1)} ms</strong></span>` +
          `<span class="pg-stat-item">WASM: <strong>${(wasmBytes.length / 1024).toFixed(1)} KB</strong></span>` +
          `<span class="pg-stat-item">Exit: <strong>${runRes.exitCode}</strong></span>`
        );
        return;
      }

      if (activeTarget === 'diagnostics') {
        const res = await compiler.check(src);
        const ms = performance.now() - t0;
        const diag = extractDiagnostics(res);
        lastRawOutput = diag;
        const ok = isCompileOk(res) && !diag.trim();
        outputWrap.innerHTML = renderAriadneHtml(diag);
        setStatus(ok ? `0 errors · ${ms.toFixed(1)}ms` : `Diagnostics · ${ms.toFixed(1)}ms`, ok ? 'ok' : 'err');
        setStats(`<span class="pg-stat-item">Check: <strong>${ms.toFixed(1)} ms</strong></span>`);
        return;
      }

      if (activeTarget === 'gpu-inspect') {
        const res = await compiler.gpuInspect(src, gpuInspectArch);
        const ms = performance.now() - t0;
        const text = extractTextOutput(res) || extractDiagnostics(res);
        lastRawOutput = text;
        outputWrap.innerHTML = `
          <div class="gpu-inspect-bar">
            <span><strong>glorious-gpu-inspect</strong> — static .local spills, 32-bank SMEM conflicts, uncoalesced loads &amp; occupancy</span>
            <label style="display:inline-flex;align-items:center;gap:6px;">
              Target Arch:
              <select id="gpu-arch-select" class="pg-select" style="padding:3px 7px;font-size:0.75rem;">
                ${['sm_80', 'sm_86', 'sm_89', 'sm_90', 'sm_120a']
                  .map((a) => `<option value="${a}"${a === gpuInspectArch ? ' selected' : ''}>${a}</option>`)
                  .join('')}
              </select>
            </label>
          </div>
          ${renderAriadneHtml(text, { title: `GPU Inspect (${gpuInspectArch})`, emptyMessage: `✓ No spills, bank conflicts, or divergent barriers detected on ${gpuInspectArch}.` })}
        `;
        document.getElementById('gpu-arch-select')?.addEventListener('change', (e) => {
          gpuInspectArch = e.target.value;
          runActiveTarget();
        });
        setStatus(`Inspected (${gpuInspectArch}) · ${ms.toFixed(0)}ms`, 'ok');
        setStats(`<span class="pg-stat-item">Arch: <strong>${gpuInspectArch}</strong></span><span class="pg-stat-item">Time: <strong>${ms.toFixed(1)} ms</strong></span>`);
        return;
      }

      // Multi-backend IR / GPU codegen targets (WGSL, PTX sm_86, PTX sm_120a, SPIR-V, SSA, Core, C99)
      const res = await compileTargetWithFallback(compiler, src, info);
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
      if (activeTarget === 'wgsl') lastWgslText = finalText;
      if (activeTarget === 'ptx-sm86' || activeTarget === 'ptx-sm120a') lastPtxText = finalText;

      outputWrap.innerHTML = `<pre class="output-code">${highlightCode(finalText, info.lang)}</pre>`;
      setStatus(`${info.label} · ${ms.toFixed(1)}ms`, 'ok');
      setStats(
        `<span class="pg-stat-item">Target: <strong>${info.label}</strong></span>` +
        `<span class="pg-stat-item">Time: <strong>${ms.toFixed(1)} ms</strong></span>` +
        `<span class="pg-stat-item">Output: <strong>${finalText.split('\n').length} lines</strong> (${(finalText.length / 1024).toFixed(1)} KB)</span>`
      );
    } catch (err) {
      const msg = err && err.message ? err.message : String(err);
      lastRawOutput = msg;
      outputWrap.innerHTML = renderAriadneHtml(msg, { title: `${info.label} Exception` });
      setStatus('Error', 'err');
    }
  }

  // Preset switching
  presetSelect.addEventListener('change', () => {
    const found = PRESETS.find((p) => p.id === presetSelect.value);
    if (!found) return;
    activePreset = found;
    editor.setValue(found.code);
    selectTarget(found.defaultTarget || 'wasm', true);
  });

  runBtn.addEventListener('click', () => {
    if (activeTarget === 'diagnostics') selectTarget('wasm', true);
    else runActiveTarget();
  });

  checkBtn.addEventListener('click', () => selectTarget('diagnostics', true));

  resetBtn.addEventListener('click', () => {
    editor.setValue(activePreset.code);
    runActiveTarget();
  });

  copyOutBtn?.addEventListener('click', () => {
    if (!lastRawOutput) { showToast('Nothing to copy yet'); return; }
    copyToClipboard(lastRawOutput, 'Output copied!');
  });

  // Share compressed URL (`#code=...&target=...`)
  shareBtn.addEventListener('click', async () => {
    const encoded = await encodeCodeToHash(editor.getValue());
    setHashParams({ code: encoded, target: activeTarget }, true);
    copyToClipboard(window.location.href, 'Compressed share URL copied!');
  });

  // Download dropdown (`.wasm`, `.wgsl`, `.ptx`, `.glorious`)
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
      if (!bytes) { showToast('Compile to WASM first (requires gloriousc.wasm)'); return; }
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
      if (!text) { showToast('No WGSL output available yet'); return; }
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
      if (!text) { showToast('No PTX output available yet'); return; }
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
    compareToggleBtn.classList.toggle('btn-cyan', open);
  }
  compareToggleBtn.addEventListener('click', () => setCompareOpen(!comparePanel.classList.contains('open')));
  compareCloseBtn.addEventListener('click', () => setCompareOpen(false));

  compareLoadBtn.addEventListener('click', () => {
    editor.setValue(activeCompare.glorious);
    setCompareOpen(false);
    const nextTarget = activeCompare.id === 'gpu-kernel-soa' ? 'wgsl' : 'diagnostics';
    selectTarget(nextTarget, true);
    showToast(`Loaded "${activeCompare.title}" into editor`);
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
      workspaceEl.style.gridTemplateColumns = `minmax(0, ${pct}fr) 6px minmax(0, ${100 - pct}fr)`;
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
