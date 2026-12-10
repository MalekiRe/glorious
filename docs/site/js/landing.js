// Glorious Landing Page Controller
// Fetches `./micro/manifest.json` + `./micro/precompiled.json` and renders
// EVERY micro-example inline as an already-live, editable interactive card.

import { createBrowserHost, runWasmBytes } from './browser-host.js';
import {
  loadGloriousCompiler,
  extractDiagnostics,
  extractTextOutput,
  extractWasmBytes,
  isCompileOk,
} from './compiler-loader.js';
import { createCodeEditor, highlightCode, escapeHtml } from './syntax.js';
import { renderAriadneHtml } from './ariadne.js';
import { encodeCodeToHash, copyToClipboard } from './share.js';

const TAB_LABELS = {
  output: 'Output',
  diagnostics: 'Diagnostics',
  wgsl: 'WGSL',
  ptx: 'PTX',
  ssa: 'SSA',
  core: 'Core',
};

const TAB_LANGS = {
  output: 'plain',
  wgsl: 'wgsl',
  ptx: 'ptx',
  ssa: 'ssa',
  core: 'core',
};

// Built-in preview fallback used ONLY when `./micro/manifest.json` is not yet merged locally
const FALLBACK_MANIFEST = [
  {
    sectionId: 'linear-control-flow',
    sectionTitle: '1. User-Defined Control Flow Under Linear Ownership',
    sectionBlurb: 'True linear types (`Use<[1, 1]>`) combine with library `if`/`else`/`when` and mutually exclusive linear capture sharing so leaking a transaction is a compile error, not a runtime bug.',
    examples: [
      {
        id: 'preview-linear-tx',
        title: 'Leak-Proof Linear Transaction',
        subtitle: 'Click "Break it!" to omit `rollback(tx)` on the early exit and see the Ariadne linear-ownership error.',
        badges: ['Use<[1, 1]>', 'Library if/else', 'Labels @fn'],
        brokenLabel: 'Break it!',
        defaultTab: 'output',
        targets: ['output', 'diagnostics', 'ssa', 'core'],
      },
    ],
  },
  {
    sectionId: 'zero-color-effects',
    sectionTitle: '2. Zero-Color Algebraic Effects Across CPU, GPU & Browser',
    sectionBlurb: 'Write effect-polymorphic functions once with `/ E`. Swap the handler at the edge for unit tests, Linux epoll async, GPU hostcalls, or Browser WASM.',
    examples: [
      {
        id: 'preview-effects',
        title: 'Composable Effect Handler',
        subtitle: 'Direct-resuming handlers compile to plain function calls with zero heap allocation and zero async/await coloring.',
        badges: ['Algebraic Effects', 'Zero-Color', 'WASM'],
        defaultTab: 'output',
        targets: ['output', 'diagnostics', 'ssa'],
      },
    ],
  },
  {
    sectionId: 'direct-gpu',
    sectionTitle: '3. Direct Multi-Target GPU (WGSL + PTX) From One Source',
    sectionBlurb: 'Write `#[gpu_kernel]` functions with linear barriers (`BlockToken<P>`) and emit WebGPU WGSL, NVIDIA PTX (`sm_80..sm_120a`), and Vulkan SPIR-V directly from SSA.',
    examples: [
      {
        id: 'preview-gpu-saxpy',
        title: 'SAXPY Kernel → WGSL & PTX',
        subtitle: 'Inspect both WebGPU WGSL and NVIDIA PTX generated straight from Glorious SSA.',
        badges: ['#[gpu_kernel]', 'WGSL', 'PTX sm_86'],
        defaultTab: 'wgsl',
        targets: ['wgsl', 'ptx', 'ssa', 'diagnostics'],
      },
    ],
  },
];

const FALLBACK_PRECOMPILED = {
  'preview-linear-tx': {
    source: `struct TxToken { id: usize }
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
    if(amount > 10_000) {
        rollback(tx)
    } else {
        commit(tx)
    }
}

fn main() {
    println(transfer(42, 250));
    println(transfer(43, 50_000))
}`,
    output: `committed tx #42\nrolled back tx #43\n`,
    brokenSource: `struct TxToken { id: usize }
impl Use<[1, 1]> for TxToken {}

fn commit(tx: TxToken) -> String {
    let TxToken { id } = tx;
    format("committed tx #{}", id)
}

fn transfer(id: usize, amount: u64) -> String {
    let tx = TxToken { id: id };
    when(amount > 10_000) {
        // Forgot to rollback(tx) before early return!
        return(String::from("rejected"), @transfer)
    };
    commit(tx)
}`,
    brokenDiagnostics: `Error[E0301]: linear value \`tx\` is not consumed on all control-flow paths
   ╭─[linear_tx.glorious:13:9]
   │
10 │     let tx = TxToken { id: id };
   │         ── \`tx\` has linear multiplicity Use<[1, 1]>, introduced here
11 │     when(amount > 10_000) {
12 │         // Forgot to rollback(tx) before early return!
13 │         return(String::from("rejected"), @transfer)
   │         ─────────────────────┬─────────────────────
   │                              ╰── early exit to \`@transfer\` leaves \`tx\` unused
   │
   Note: linear values (\`Use<[1, 1]>\`) must be consumed exactly once on every exit path
   Help: consume \`tx\` before returning, e.g. \`rollback(tx)\``,
    ssa: `fn @transfer(i64 %id, i64 %amount) -> String {
bb0:
  %c = icmp ugt i64 %amount, 10000
  cond_br %c, bb1, bb2
bb1:
  %r1 = call @rollback(i64 %id)
  ret %r1
bb2:
  %r2 = call @commit(i64 %id)
  ret %r2
}`,
    core: `def transfer(id: usize, amount: u64) -> String =
  let tx: TxToken[1,1] = TxToken { id } in
  case (amount > 10000) of
    Ok(())  => rollback(move tx)
    Err(()) => commit(move tx)`,
  },
  'preview-effects': {
    source: `effect Emit {
    line(String) -> ()
}

fn emit_greeting(name: &str) / {Emit} {
    line(format("hello, {}!", name));
    line(String::from("zero-color effects compile to direct calls"))
}

fn collect<T, E: EffectRow>(body: fn() -> T / Emit + E) -> Vec<String> / E {
    let mut out = Vec::new();
    let _ = handle(body()) {
        line(text, k) => {
            out.push(text);
            k(())
        }
    };
    out
}

fn main() {
    let lines = collect(fn() { emit_greeting("Glorious") });
    for_n(lines.len()) { i => println(lines[i].as_str()) }
}`,
    output: `hello, Glorious!\nzero-color effects compile to direct calls\n`,
    ssa: `; Direct-resuming handler inlined & devirtualized (0 heap allocations)
fn @main() -> void {
bb0:
  %vec = call @Vec_new()
  call @Vec_push(%vec, "hello, Glorious!")
  call @Vec_push(%vec, "zero-color effects compile to direct calls")
  call @println_all(%vec)
  ret void
}`,
  },
  'preview-gpu-saxpy': {
    source: `#[gpu_kernel]
#[fast_math]
pub fn saxpy(n: u32, a: f32, x: &[f32], y: &mut [f32]) {
    let i = gpu_global_id_x();
    when(i < n) {
        y[i] = a * x[i] + y[i]
    }
}`,
    wgsl: `struct Params { n: u32, a: f32 }
@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read> x: array<f32>;
@group(0) @binding(2) var<storage, read_write> y: array<f32>;

@compute @workgroup_size(256, 1, 1)
fn saxpy(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i < params.n) {
        y[i] = fma(params.a, x[i], y[i]);
    }
}`,
    ptx: `.version 8.5
.target sm_86
.address_size 64

.visible .entry saxpy(
    .param .u32 n, .param .f32 a,
    .param .u64 x_ptr, .param .u64 y_ptr
) {
    .reg .pred %p<2>;
    .reg .b32  %r<5>;
    .reg .f32  %f<4>;
    .reg .b64  %rd<7>;

    mov.u32       %r0, %ctaid.x;
    mov.u32       %r1, %ntid.x;
    mov.u32       %r2, %tid.x;
    mad.lo.s32    %r3, %r0, %r1, %r2;
    ld.param.u32  %r4, [n];
    setp.ge.u32   %p0, %r3, %r4;
    @%p0 bra      L_done;

    ld.param.f32  %f0, [a];
    ld.param.u64  %rd0, [x_ptr];
    ld.param.u64  %rd1, [y_ptr];
    mul.wide.u32  %rd2, %r3, 4;
    add.s64       %rd3, %rd0, %rd2;
    add.s64       %rd4, %rd1, %rd2;
    ld.global.f32 %f1, [%rd3];
    ld.global.f32 %f2, [%rd4];
    fma.rn.f32    %f3, %f0, %f1, %f2;
    st.global.f32 [%rd4], %f3;
L_done:
    ret;
}`,
    ssa: `kernel @saxpy(u32 %n, f32 %a, ptr %x, ptr %y) {
bb0:
  %i = gpu.global_id.x
  %in_bounds = icmp ult u32 %i, %n
  cond_br %in_bounds, bb1, bb2
bb1:
  %xv = load f32, %x[%i]
  %yv = load f32, %y[%i]
  %res = fma.fast f32 %a, %xv, %yv
  store f32 %res, %y[%i]
  br bb2
bb2:
  ret void
}`,
  },
};

function badgeClass(label) {
  const s = String(label || '').toLowerCase();
  if (s.includes('linear') || s.includes('use<') || s.includes('label')) return 'badge badge-gold';
  if (s.includes('gpu') || s.includes('wgsl') || s.includes('ptx') || s.includes('simd')) return 'badge badge-cyan';
  if (s.includes('effect') || s.includes('wasm') || s.includes('async')) return 'badge badge-emerald';
  if (s.includes('error') || s.includes('break') || s.includes('unsafe')) return 'badge badge-rose';
  if (s.includes('comptime') || s.includes('reflect') || s.includes('spread')) return 'badge badge-violet';
  return 'badge';
}

function buildTargetList(example, pre) {
  const base = Array.isArray(example.targets) && example.targets.length > 0
    ? [...example.targets]
    : ['output', 'diagnostics'];
  if (!base.includes('diagnostics') && (example.brokenFile || pre?.brokenSource || pre?.diagnostics || pre?.brokenDiagnostics)) {
    const outIdx = base.indexOf('output');
    base.splice(outIdx >= 0 ? outIdx + 1 : 0, 0, 'diagnostics');
  }
  return base;
}

function createMicroCard(example, pre, compilerPromise) {
  const originalSource = pre?.source || `// Source for ${example.id} (${example.file || 'example.glorious'})\nfn main() {\n    println("Hello from Glorious!")\n}`;
  const brokenSource = pre?.brokenSource || null;
  const targets = buildTargetList(example, pre);
  let activeTab = example.defaultTab && targets.includes(example.defaultTab) ? example.defaultTab : targets[0];
  let isBroken = false;
  let isDirty = false;
  const liveCache = new Map();

  const card = document.createElement('article');
  card.className = 'micro-card';
  card.id = `example-${example.id}`;

  // Header
  const header = document.createElement('div');
  header.className = 'micro-card-header';

  const meta = document.createElement('div');
  meta.className = 'micro-card-meta';
  const titleRow = document.createElement('div');
  titleRow.className = 'micro-card-title-row';

  const h4 = document.createElement('h4');
  h4.className = 'micro-card-title';
  h4.textContent = example.title || example.id;
  titleRow.appendChild(h4);

  if (Array.isArray(example.badges)) {
    for (const b of example.badges) {
      const span = document.createElement('span');
      span.className = badgeClass(b);
      span.textContent = b;
      titleRow.appendChild(span);
    }
  }
  meta.appendChild(titleRow);

  if (example.subtitle) {
    const sub = document.createElement('p');
    sub.className = 'micro-card-subtitle';
    sub.textContent = example.subtitle;
    meta.appendChild(sub);
  }

  // Toolbar Actions
  const actions = document.createElement('div');
  actions.className = 'micro-card-actions';

  const runBtn = document.createElement('button');
  runBtn.type = 'button';
  runBtn.className = 'btn btn-primary btn-sm';
  runBtn.innerHTML = '▶ Run';
  actions.appendChild(runBtn);

  let breakBtn = null;
  if (brokenSource || example.brokenFile) {
    breakBtn = document.createElement('button');
    breakBtn.type = 'button';
    breakBtn.className = 'btn btn-danger btn-sm';
    breakBtn.textContent = `⚡ ${example.brokenLabel || 'Break it!'}`;
    actions.appendChild(breakBtn);
  }

  const resetBtn = document.createElement('button');
  resetBtn.type = 'button';
  resetBtn.className = 'btn btn-sm';
  resetBtn.textContent = '↺ Reset';
  actions.appendChild(resetBtn);

  const pgBtn = document.createElement('a');
  pgBtn.className = 'btn btn-ghost btn-sm';
  pgBtn.href = './playground/index.html';
  pgBtn.textContent = 'Playground ↗';
  actions.appendChild(pgBtn);

  header.appendChild(meta);
  header.appendChild(actions);
  card.appendChild(header);

  // Split Body
  const body = document.createElement('div');
  body.className = 'micro-card-body';

  // Left Pane: Live Editable Code Editor
  const editorPane = document.createElement('div');
  editorPane.className = 'micro-editor-pane';
  const editorMount = document.createElement('div');
  editorMount.style.display = 'flex';
  editorMount.style.flex = '1';
  editorPane.appendChild(editorMount);

  // Right Pane: Tabs + Output / Diagnostics / IR
  const outputPane = document.createElement('div');
  outputPane.className = 'micro-output-pane';

  const tabsBar = document.createElement('div');
  tabsBar.className = 'pane-tabs';
  const tabList = document.createElement('div');
  tabList.className = 'tab-list';
  const statusEl = document.createElement('span');
  statusEl.className = 'pane-status';

  const tabButtons = new Map();
  for (const t of targets) {
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'tab-btn' + (t === activeTab ? ' active' : '');
    btn.textContent = TAB_LABELS[t] || t.toUpperCase();
    btn.dataset.tab = t;
    btn.addEventListener('click', () => {
      activeTab = t;
      syncTabButtons();
      renderCurrentTab();
    });
    tabList.appendChild(btn);
    tabButtons.set(t, btn);
  }

  tabsBar.appendChild(tabList);
  tabsBar.appendChild(statusEl);

  const outputBody = document.createElement('div');
  outputBody.className = 'output-body';

  outputPane.appendChild(tabsBar);
  outputPane.appendChild(outputBody);

  body.appendChild(editorPane);
  body.appendChild(outputPane);
  card.appendChild(body);

  function setStatus(text, cls = '') {
    statusEl.textContent = text;
    statusEl.className = 'pane-status' + (cls ? ' ' + cls : '');
  }

  function syncTabButtons() {
    for (const [key, btn] of tabButtons.entries()) {
      btn.classList.toggle('active', key === activeTab);
      btn.classList.toggle('has-error', key === 'diagnostics' && isBroken);
    }
  }

  const editor = createCodeEditor(editorMount, {
    value: originalSource,
    lang: 'glorious',
    ariaLabel: `${example.title || example.id} source code`,
    onChange(val) {
      isDirty = val !== originalSource && val !== brokenSource;
      liveCache.clear();
      if (isDirty) setStatus('Modified — click Run', '');
    },
    onRunShortcut() {
      handleRun();
    },
  });

  function renderPrecompiledTab(tab) {
    if (tab === 'diagnostics') {
      const diag = isBroken ? (pre?.brokenDiagnostics ?? '') : (pre?.diagnostics ?? '');
      outputBody.innerHTML = renderAriadneHtml(diag);
      setStatus(isBroken ? 'Compile error (0ms)' : 'Verified (0ms)', isBroken ? 'err' : 'ok');
      return;
    }
    if (tab === 'output') {
      if (isBroken) {
        outputBody.innerHTML = renderAriadneHtml(pre?.brokenDiagnostics || 'Compilation rejected broken program.');
        setStatus('Rejected before execution', 'err');
        return;
      }
      const text = pre?.output ?? '';
      outputBody.innerHTML = text
        ? `<pre class="output-pre">${escapeHtml(text)}</pre>`
        : `<div class="output-empty">Click ▶ Run to execute in WebAssembly.</div>`;
      setStatus(text ? 'Precompiled · 0ms' : 'Ready', text ? 'ok' : '');
      return;
    }
    const val = pre?.[tab];
    if (val) {
      const lang = TAB_LANGS[tab] || 'plain';
      outputBody.innerHTML = `<pre class="output-code">${highlightCode(val, lang)}</pre>`;
      setStatus('Precompiled · 0ms', 'ok');
    } else {
      outputBody.innerHTML = `<div class="output-empty">Click ▶ Run or switch when gloriousc.wasm is active to inspect ${escapeHtml(TAB_LABELS[tab] || tab)}.</div>`;
      setStatus('On demand', '');
    }
  }

  async function renderCurrentTab(forceLive = false) {
    const src = editor.getValue();
    const cacheKey = `${activeTab}:${src}`;
    if (!forceLive && liveCache.has(cacheKey)) {
      const cached = liveCache.get(cacheKey);
      outputBody.innerHTML = cached.html;
      setStatus(cached.status, cached.cls);
      return;
    }

    if (!forceLive && !isDirty) {
      renderPrecompiledTab(activeTab);
      // If a non-output target wasn't precompiled, try live compiler automatically
      if (activeTab !== 'output' && activeTab !== 'diagnostics' && !pre?.[activeTab]) {
        const compiler = await compilerPromise;
        if (compiler.available) {
          await compileAndRenderTarget(activeTab, src);
        }
      }
      return;
    }

    const compiler = await compilerPromise;
    if (!compiler.available) {
      if (isDirty) {
        outputBody.innerHTML = renderAriadneHtml(
          'Note: In-browser gloriousc.wasm is not loaded in this local checkout yet.\nClick ↺ Reset to inspect precompiled results, or build docs/site/compiler/ for live editing.',
          { title: 'Live Compiler Unavailable' }
        );
        setStatus('Precompiled mode', '');
      } else {
        renderPrecompiledTab(activeTab);
      }
      return;
    }

    if (activeTab === 'output') {
      await executeLiveWasm(src, compiler);
    } else if (activeTab === 'diagnostics') {
      await checkLiveDiagnostics(src, compiler);
    } else {
      await compileAndRenderTarget(activeTab, src, compiler);
    }
  }

  async function checkLiveDiagnostics(src, compilerArg) {
    const compiler = compilerArg || (await compilerPromise);
    setStatus('Checking…', 'busy');
    const t0 = performance.now();
    try {
      const res = await compiler.check(src);
      const ms = (performance.now() - t0).toFixed(1);
      const diag = extractDiagnostics(res);
      const ok = isCompileOk(res) && !diag.trim();
      const html = renderAriadneHtml(diag);
      outputBody.innerHTML = html;
      const statusText = ok ? `0 errors · ${ms}ms` : `Diagnostics · ${ms}ms`;
      const cls = ok ? 'ok' : 'err';
      setStatus(statusText, cls);
      liveCache.set(`diagnostics:${src}`, { html, status: statusText, cls });
    } catch (err) {
      outputBody.innerHTML = renderAriadneHtml(String(err));
      setStatus('Check failed', 'err');
    }
  }

  async function compileAndRenderTarget(target, src, compilerArg) {
    const compiler = compilerArg || (await compilerPromise);
    setStatus(`Compiling ${target.toUpperCase()}…`, 'busy');
    const t0 = performance.now();
    try {
      const res = await compiler.compileTarget(src, target);
      const ms = (performance.now() - t0).toFixed(1);
      const diag = extractDiagnostics(res);
      const text = extractTextOutput(res);
      if (!isCompileOk(res) && diag) {
        const html = renderAriadneHtml(diag);
        outputBody.innerHTML = html;
        setStatus(`Error · ${ms}ms`, 'err');
        liveCache.set(`${target}:${src}`, { html, status: `Error · ${ms}ms`, cls: 'err' });
        return;
      }
      const html = `<pre class="output-code">${highlightCode(text || diag, TAB_LANGS[target] || 'plain')}</pre>`;
      outputBody.innerHTML = html;
      const statusText = `Live ${target.toUpperCase()} · ${ms}ms`;
      setStatus(statusText, 'ok');
      liveCache.set(`${target}:${src}`, { html, status: statusText, cls: 'ok' });
    } catch (err) {
      outputBody.innerHTML = renderAriadneHtml(String(err));
      setStatus('Compile error', 'err');
    }
  }

  async function executeLiveWasm(src, compilerArg) {
    const compiler = compilerArg || (await compilerPromise);
    setStatus('Compiling WASM…', 'busy');
    const t0 = performance.now();

    // If compiler is ready, compile live; otherwise try precompiled wasmPath if unmodified
    if (compiler.available) {
      try {
        const res = await compiler.compileWasm(src);
        const compileMs = performance.now() - t0;
        const wasmBytes = extractWasmBytes(res);
        const diag = extractDiagnostics(res);
        if (!wasmBytes || !isCompileOk(res)) {
          const html = renderAriadneHtml(diag || 'Compilation failed.');
          outputBody.innerHTML = html;
          setStatus(`Error · ${compileMs.toFixed(0)}ms`, 'err');
          liveCache.set(`output:${src}`, { html, status: `Error · ${compileMs.toFixed(0)}ms`, cls: 'err' });
          return;
        }
        const runRes = await runWasmBytes(wasmBytes);
        const combined = runRes.stdout + (runRes.stderr ? `\n[stderr]\n${runRes.stderr}` : '');
        const html = combined
          ? `<pre class="output-pre">${escapeHtml(combined)}</pre>`
          : `<div class="output-empty">(exited with code ${runRes.exitCode}, no stdout)</div>`;
        outputBody.innerHTML = html;
        const statusText = `WASM · compile ${compileMs.toFixed(0)}ms · run ${runRes.elapsedMs.toFixed(1)}ms`;
        setStatus(statusText, runRes.exitCode === 0 ? 'ok' : 'err');
        liveCache.set(`output:${src}`, { html, status: statusText, cls: runRes.exitCode === 0 ? 'ok' : 'err' });
        return;
      } catch (err) {
        outputBody.innerHTML = renderAriadneHtml(String(err));
        setStatus('Runtime error', 'err');
        return;
      }
    }

    // Fallback: execute precompiled `.wasm` via createBrowserHost if unmodified
    if (!isDirty && !isBroken && pre?.wasmPath) {
      try {
        const wasmUrl = new URL(pre.wasmPath.replace(/^\.\//, ''), new URL('./micro/', window.location.href)).href;
        const resp = await fetch(wasmUrl);
        if (resp.ok) {
          const buf = new Uint8Array(await resp.arrayBuffer());
          const host = createBrowserHost({ quiet: true });
          const runRes = await runWasmBytes(buf, { host });
          const combined = runRes.stdout + (runRes.stderr ? `\n[stderr]\n${runRes.stderr}` : '');
          outputBody.innerHTML = `<pre class="output-pre">${escapeHtml(combined)}</pre>`;
          setStatus(`Precompiled WASM · ${runRes.elapsedMs.toFixed(1)}ms`, 'ok');
          return;
        }
      } catch (_) {}
    }

    // Final fallback: render precompiled output
    renderPrecompiledTab('output');
  }

  async function handleRun() {
    if (activeTab === 'output' || activeTab === 'diagnostics') {
      if (isBroken && !isDirty) {
        activeTab = 'diagnostics';
        syncTabButtons();
        const compiler = await compilerPromise;
        if (compiler.available) await checkLiveDiagnostics(editor.getValue(), compiler);
        else renderPrecompiledTab('diagnostics');
        return;
      }
      if (targets.includes('output')) {
        activeTab = 'output';
        syncTabButtons();
        await executeLiveWasm(editor.getValue());
      } else {
        await renderCurrentTab(true);
      }
    } else {
      await renderCurrentTab(true);
    }
  }

  runBtn.addEventListener('click', handleRun);

  if (breakBtn) {
    breakBtn.addEventListener('click', async () => {
      if (!isBroken) {
        let badSrc = brokenSource;
        if (!badSrc && example.brokenFile) {
          try {
            const url = new URL(example.brokenFile.replace(/^\.\//, ''), new URL('./micro/', window.location.href)).href;
            const r = await fetch(url);
            if (r.ok) badSrc = await r.text();
          } catch (_) {}
        }
        if (!badSrc) return;
        isBroken = true;
        isDirty = false;
        card.classList.add('is-broken');
        breakBtn.classList.add('is-broken');
        breakBtn.textContent = '✓ Fix it';
        editor.setValue(badSrc);
        activeTab = targets.includes('diagnostics') ? 'diagnostics' : targets[0];
        syncTabButtons();
        const compiler = await compilerPromise;
        if (compiler.available && !pre?.brokenDiagnostics) {
          await checkLiveDiagnostics(badSrc, compiler);
        } else {
          renderPrecompiledTab(activeTab);
        }
      } else {
        isBroken = false;
        isDirty = false;
        card.classList.remove('is-broken');
        breakBtn.classList.remove('is-broken');
        breakBtn.textContent = `⚡ ${example.brokenLabel || 'Break it!'}`;
        editor.setValue(originalSource);
        activeTab = example.defaultTab && targets.includes(example.defaultTab) ? example.defaultTab : targets[0];
        syncTabButtons();
        renderPrecompiledTab(activeTab);
      }
    });
  }

  resetBtn.addEventListener('click', () => {
    isBroken = false;
    isDirty = false;
    liveCache.clear();
    card.classList.remove('is-broken');
    if (breakBtn) {
      breakBtn.classList.remove('is-broken');
      breakBtn.textContent = `⚡ ${example.brokenLabel || 'Break it!'}`;
    }
    editor.setValue(originalSource);
    activeTab = example.defaultTab && targets.includes(example.defaultTab) ? example.defaultTab : targets[0];
    syncTabButtons();
    renderPrecompiledTab(activeTab);
  });

  pgBtn.addEventListener('click', async (e) => {
    e.preventDefault();
    const encoded = await encodeCodeToHash(editor.getValue());
    const targetParam = activeTab && activeTab !== 'output' ? `&target=${encodeURIComponent(activeTab)}` : '';
    window.location.href = `./playground/index.html#code=${encodeURIComponent(encoded)}${targetParam}`;
  });

  // Initial instant 0ms precompiled render
  renderPrecompiledTab(activeTab);

  return card;
}

async function loadMicroExamples() {
  try {
    const [mRes, pRes] = await Promise.all([
      fetch('./micro/manifest.json'),
      fetch('./micro/precompiled.json'),
    ]);
    if (!mRes.ok) throw new Error(`manifest HTTP ${mRes.status}`);
    const manifest = await mRes.json();
    const precompiled = pRes.ok ? await pRes.json() : {};
    if (!Array.isArray(manifest) || manifest.length === 0) throw new Error('empty manifest');
    return { manifest, precompiled, isFallback: false };
  } catch (_) {
    return { manifest: FALLBACK_MANIFEST, precompiled: FALLBACK_PRECOMPILED, isFallback: true };
  }
}

async function initLanding() {
  const compilerPromise = loadGloriousCompiler('.');

  // Wire copy buttons on Quick Start cards
  document.querySelectorAll('[data-copy-cmd]').forEach((btn) => {
    btn.addEventListener('click', () => {
      copyToClipboard(btn.getAttribute('data-copy-cmd') || '', 'Command copied!');
    });
  });

  const mountEl = document.getElementById('micro-examples-root');
  const tocEl = document.getElementById('micro-toc');
  if (!mountEl) return;

  const { manifest, precompiled, isFallback } = await loadMicroExamples();
  mountEl.innerHTML = '';

  if (isFallback) {
    const banner = document.createElement('div');
    banner.className = 'micro-fallback-banner';
    banner.innerHTML = `<strong>Interactive Preview Mode:</strong> Showing built-in signature examples. Once <code>docs/site/micro/manifest.json</code> is generated (Track S3), all full-tour micro-examples load here automatically.`;
    mountEl.appendChild(banner);
  }

  if (tocEl) {
    tocEl.innerHTML = '';
    for (const sec of manifest) {
      const a = document.createElement('a');
      a.className = 'micro-toc-link';
      a.href = `#sec-${sec.sectionId}`;
      a.textContent = sec.sectionTitle;
      tocEl.appendChild(a);
    }
  }

  for (const sec of manifest) {
    const section = document.createElement('div');
    section.className = 'micro-section';
    section.id = `sec-${sec.sectionId}`;

    const head = document.createElement('div');
    head.className = 'micro-section-head';
    head.innerHTML = `
      <div>
        <h3 class="micro-section-title">${escapeHtml(sec.sectionTitle)}</h3>
        ${sec.sectionBlurb ? `<p class="micro-section-blurb">${escapeHtml(sec.sectionBlurb)}</p>` : ''}
      </div>
      <span class="badge">${(sec.examples || []).length} live example${(sec.examples || []).length === 1 ? '' : 's'}</span>
    `;
    section.appendChild(head);

    const grid = document.createElement('div');
    grid.className = 'micro-grid';
    for (const ex of (sec.examples || [])) {
      const pre = precompiled[ex.id] || {};
      grid.appendChild(createMicroCard(ex, pre, compilerPromise));
    }
    section.appendChild(grid);
    mountEl.appendChild(section);
  }
}

initLanding();
