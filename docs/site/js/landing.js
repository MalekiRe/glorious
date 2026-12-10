// Glorious Landing Page Controller
// Fetches `./micro/manifest.json` + `./micro/precompiled.json`, dynamically loads
// `./micro-visuals.js` (when present), and renders ALL 22 micro-examples inline
// as already-open, calm, live-editable cards with built-in canvas visuals.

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
  wgsl: 'WGSL',
  ptx: 'PTX',
  ssa: 'SSA',
  core: 'Core',
  diagnostics: 'Diagnostics',
};

const TAB_LANGS = {
  output: 'plain',
  wgsl: 'wgsl',
  ptx: 'ptx',
  ssa: 'ssa',
  core: 'core',
};

// Built-in preview fallback used only if `./micro/manifest.json` is unavailable
const FALLBACK_MANIFEST = [
  {
    sectionId: 'ownership',
    sectionTitle: 'Ownership & Library Control Flow',
    sectionBlurb: 'True linear types (Use<[1, 1]>) combine with library if/else/when so leaking a transaction is a compile error.',
    examples: [
      {
        id: 'preview-linear-tx',
        title: 'Leak-Proof Linear Transaction',
        subtitle: 'Click "Break it" to omit rollback(tx) on the early exit and inspect the Ariadne linear-ownership error.',
        brokenLabel: 'Break it',
        defaultTab: 'output',
        targets: ['output', 'diagnostics', 'ssa', 'core'],
      },
    ],
  },
  {
    sectionId: 'effects',
    sectionTitle: 'Algebraic Effects',
    sectionBlurb: 'Write effect-polymorphic functions once with / E and swap handlers at the edge.',
    examples: [
      {
        id: 'preview-effects',
        title: 'Composable Effect Handler',
        subtitle: 'Direct-resuming handlers compile to plain function calls with zero async coloring.',
        defaultTab: 'output',
        targets: ['output', 'ssa'],
      },
    ],
  },
  {
    sectionId: 'systems',
    sectionTitle: 'GPU, SIMD & Systems',
    sectionBlurb: 'Write #[gpu_kernel] functions once and emit WebGPU WGSL, NVIDIA PTX, and SPIR-V directly from SSA.',
    examples: [
      {
        id: 'preview-gpu-saxpy',
        title: 'SAXPY Kernel → WGSL & PTX',
        subtitle: 'Inspect WebGPU WGSL and NVIDIA PTX generated straight from Glorious SSA.',
        defaultTab: 'wgsl',
        targets: ['wgsl', 'ptx', 'ssa'],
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
    mov.u32       %r0, %ctaid.x;
    mov.u32       %r1, %ntid.x;
    mov.u32       %r2, %tid.x;
    mad.lo.s32    %r3, %r0, %r1, %r2;
    ld.param.u32  %r4, [n];
    setp.ge.u32   %p0, %r3, %r4;
    @%p0 bra      L_done;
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

// Only include tabs that actually have content for this example (hide noisy empty tabs!)
function buildTargetList(example, pre) {
  const rawTargets = Array.isArray(example.targets) ? example.targets : [];
  const tabs = [];

  const hasOutput = Boolean(
    pre?.output ||
    example.defaultTab === 'output' ||
    rawTargets.includes('output') ||
    rawTargets.includes('wasm') ||
    rawTargets.includes('native')
  );
  if (hasOutput) tabs.push('output');

  if (pre?.wgsl || rawTargets.includes('wgsl')) tabs.push('wgsl');
  if (pre?.ptx || rawTargets.includes('ptx')) tabs.push('ptx');
  if (pre?.ssa) tabs.push('ssa');
  if (pre?.core) tabs.push('core');

  const hasDiag = Boolean(
    example.brokenFile ||
    pre?.brokenSource ||
    pre?.diagnostics ||
    pre?.brokenDiagnostics ||
    rawTargets.includes('diagnostics')
  );
  if (hasDiag) tabs.push('diagnostics');

  if (tabs.length === 0) tabs.push('output');
  return tabs;
}

function createMicroCard(example, pre, compilerPromise, microVisuals) {
  const originalSource = pre?.source || `// ${example.id}\nfn main() {\n    println("Hello from Glorious!")\n}`;
  const brokenSource = pre?.brokenSource || null;
  const targets = buildTargetList(example, pre);
  let activeTab = example.defaultTab && targets.includes(example.defaultTab) ? example.defaultTab : targets[0];
  let isBroken = false;
  let isDirty = false;
  let runSeq = 0;
  const liveCache = new Map();

  let currentOutput = pre?.output ?? '';
  let currentDiagnostics = pre?.diagnostics ?? '';
  let currentWgsl = pre?.wgsl ?? '';
  let currentPtx = pre?.ptx ?? '';

  const card = document.createElement('article');
  card.className = 'micro-card';
  card.id = `example-${example.id}`;

  // Clean Top Row: Title + 1-line Subtitle on left, flat buttons on right
  const header = document.createElement('div');
  header.className = 'micro-card-header';

  const meta = document.createElement('div');
  meta.className = 'micro-card-meta';

  const h4 = document.createElement('h4');
  h4.className = 'micro-card-title';
  h4.textContent = example.title || example.id;
  meta.appendChild(h4);

  if (example.subtitle) {
    const sub = document.createElement('p');
    sub.className = 'micro-card-subtitle';
    sub.textContent = example.subtitle;
    meta.appendChild(sub);
  }

  const actions = document.createElement('div');
  actions.className = 'micro-card-actions';

  const runBtn = document.createElement('button');
  runBtn.type = 'button';
  runBtn.className = 'btn btn-primary btn-xs';
  runBtn.textContent = 'Run';
  actions.appendChild(runBtn);

  let breakBtn = null;
  if (brokenSource || example.brokenFile) {
    breakBtn = document.createElement('button');
    breakBtn.type = 'button';
    breakBtn.className = 'btn btn-danger btn-xs';
    breakBtn.textContent = 'Break it';
    if (example.brokenLabel) breakBtn.title = example.brokenLabel;
    actions.appendChild(breakBtn);
  }

  const resetBtn = document.createElement('button');
  resetBtn.type = 'button';
  resetBtn.className = 'btn btn-xs';
  resetBtn.textContent = 'Reset';
  actions.appendChild(resetBtn);

  const pgBtn = document.createElement('a');
  pgBtn.className = 'btn btn-ghost btn-xs';
  pgBtn.href = './playground/index.html';
  pgBtn.textContent = 'Playground ↗';
  actions.appendChild(pgBtn);

  header.appendChild(meta);
  header.appendChild(actions);
  card.appendChild(header);

  // Clean 55/45 Split Body
  const body = document.createElement('div');
  body.className = 'micro-card-body';

  // Left Pane: Syntax-Highlighted Live Editable Code
  const editorPane = document.createElement('div');
  editorPane.className = 'micro-editor-pane';
  const editorMount = document.createElement('div');
  editorMount.style.display = 'flex';
  editorMount.style.flex = '1';
  editorPane.appendChild(editorMount);

  // Right Pane: Subtle Flat Tabs + Live Canvas Visual + Output / Diagnostics
  const outputPane = document.createElement('div');
  outputPane.className = 'micro-output-pane';

  const tabsBar = document.createElement('div');
  tabsBar.className = 'pane-tabs';
  const tabList = document.createElement('div');
  tabList.className = 'tab-list';
  const statusEl = document.createElement('span');
  statusEl.className = 'pane-status';

  const tabButtons = new Map();
  function ensureTabButton(t) {
    if (tabButtons.has(t)) return tabButtons.get(t);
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
    return btn;
  }

  for (const t of targets) {
    ensureTabButton(t);
  }

  tabsBar.appendChild(tabList);
  tabsBar.appendChild(statusEl);

  // Built-in 2D/3D live canvas visual (driven by `./micro-visuals.js` when available)
  const visualWrap = document.createElement('div');
  visualWrap.className = 'micro-visual-wrap';
  const visualCanvas = document.createElement('canvas');
  visualCanvas.className = 'micro-canvas';
  visualCanvas.width = 460;
  visualCanvas.height = 190;
  visualWrap.appendChild(visualCanvas);

  const outputBody = document.createElement('div');
  outputBody.className = 'output-body';

  outputPane.appendChild(tabsBar);
  outputPane.appendChild(visualWrap);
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
      if (isDirty) setStatus('Modified', '');
    },
    onRunShortcut() {
      handleRun();
    },
  });

  function getVisualState() {
    return {
      source: editor.getValue(),
      output: currentOutput,
      diagnostics: currentDiagnostics,
      isBroken,
      wgsl: currentWgsl,
      ptx: currentPtx,
    };
  }

  // Mount companion visual if `./micro-visuals.js` is available
  let visualHandle = null;
  if (microVisuals && typeof microVisuals.mountMicroVisual === 'function') {
    try {
      visualHandle = microVisuals.mountMicroVisual(example.id, visualCanvas, getVisualState()) || null;
    } catch (_) {
      visualHandle = null;
    }
  }
  if (!visualHandle) {
    visualWrap.classList.add('is-empty');
  }

  function updateVisual() {
    if (visualHandle && typeof visualHandle.update === 'function') {
      try {
        visualHandle.update(getVisualState());
      } catch (_) {}
    }
  }

  function renderPrecompiledTab(tab) {
    if (tab === 'diagnostics') {
      const diag = isBroken ? (pre?.brokenDiagnostics ?? '') : (pre?.diagnostics ?? '');
      currentDiagnostics = diag;
      outputBody.innerHTML = renderAriadneHtml(diag);
      setStatus(isBroken ? 'Error' : 'OK', isBroken ? 'err' : 'ok');
      return;
    }
    if (tab === 'output') {
      if (isBroken) {
        const diag = pre?.brokenDiagnostics || 'Compilation rejected broken program.';
        currentDiagnostics = diag;
        outputBody.innerHTML = renderAriadneHtml(diag);
        setStatus('Rejected', 'err');
        return;
      }
      const text = pre?.output ?? '';
      currentOutput = text;
      outputBody.innerHTML = text
        ? `<pre class="output-pre">${escapeHtml(text)}</pre>`
        : `<div class="output-empty">Click Run to execute in WebAssembly.</div>`;
      setStatus(text ? 'Ready' : '', text ? 'ok' : '');
      return;
    }
    const val = pre?.[tab];
    if (val) {
      const lang = TAB_LANGS[tab] || 'plain';
      if (tab === 'wgsl') currentWgsl = val;
      if (tab === 'ptx') currentPtx = val;
      outputBody.innerHTML = `<pre class="output-code">${highlightCode(val, lang)}</pre>`;
      setStatus(TAB_LABELS[tab] || tab.toUpperCase(), 'ok');
    } else {
      outputBody.innerHTML = `<div class="output-empty">Click Run to inspect ${escapeHtml(TAB_LABELS[tab] || tab)}.</div>`;
      setStatus('', '');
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
      if (activeTab !== 'output' && activeTab !== 'diagnostics' && !pre?.[activeTab]) {
        const compiler = await compilerPromise;
        if (compiler.available) {
          await compileAndRenderTarget(activeTab, src, compiler);
        }
      }
      return;
    }

    const compiler = await compilerPromise;
    if (!compiler.available) {
      if (isDirty) {
        const note = 'Note: In-browser gloriousc.wasm is not loaded yet.\nClick Reset to view precompiled output.';
        currentDiagnostics = note;
        outputBody.innerHTML = renderAriadneHtml(note, { title: 'Live Compiler Unavailable' });
        setStatus('Precompiled', '');
      } else {
        renderPrecompiledTab(activeTab);
      }
      updateVisual();
      return;
    }

    if (activeTab === 'output') {
      await executeLiveWasm(src, compiler);
    } else if (activeTab === 'diagnostics') {
      await checkLiveDiagnostics(src, compiler);
    } else {
      await compileAndRenderTarget(activeTab, src, compiler);
    }
    updateVisual();
  }

  async function checkLiveDiagnostics(src, compilerArg, seq = runSeq) {
    setStatus('Checking…', 'busy');
    const compiler = compilerArg || (await compilerPromise);
    if (seq !== runSeq) return;
    const t0 = performance.now();
    try {
      const res = await compiler.check(src);
      if (seq !== runSeq) return;
      const ms = (performance.now() - t0).toFixed(1);
      const diag = extractDiagnostics(res);
      currentDiagnostics = diag;
      const ok = isCompileOk(res) && !diag.trim();
      const html = renderAriadneHtml(diag);
      outputBody.innerHTML = html;
      const statusText = ok ? `0 errors · ${ms}ms` : `Error · ${ms}ms`;
      const cls = ok ? 'ok' : 'err';
      setStatus(statusText, cls);
      liveCache.set(`diagnostics:${src}`, { html, status: statusText, cls });
    } catch (err) {
      if (seq !== runSeq) return;
      currentDiagnostics = String(err);
      outputBody.innerHTML = renderAriadneHtml(currentDiagnostics);
      setStatus('Error', 'err');
    }
  }

  async function compileAndRenderTarget(target, src, compilerArg, seq = runSeq) {
    setStatus(`Compiling…`, 'busy');
    const compiler = compilerArg || (await compilerPromise);
    if (seq !== runSeq) return;
    const t0 = performance.now();
    try {
      const res = await compiler.compileTarget(src, target);
      if (seq !== runSeq) return;
      const ms = (performance.now() - t0).toFixed(1);
      const diag = extractDiagnostics(res);
      const text = extractTextOutput(res);
      if (!isCompileOk(res) && diag) {
        currentDiagnostics = diag;
        const html = renderAriadneHtml(diag);
        outputBody.innerHTML = html;
        setStatus(`Error · ${ms}ms`, 'err');
        liveCache.set(`${target}:${src}`, { html, status: `Error · ${ms}ms`, cls: 'err' });
        return;
      }
      if (target === 'wgsl') currentWgsl = text;
      if (target === 'ptx') currentPtx = text;
      const html = `<pre class="output-code">${highlightCode(text || diag, TAB_LANGS[target] || 'plain')}</pre>`;
      outputBody.innerHTML = html;
      const statusText = `${ms}ms`;
      setStatus(statusText, 'ok');
      liveCache.set(`${target}:${src}`, { html, status: statusText, cls: 'ok' });
    } catch (err) {
      if (seq !== runSeq) return;
      currentDiagnostics = String(err);
      outputBody.innerHTML = renderAriadneHtml(currentDiagnostics);
      setStatus('Error', 'err');
    }
  }

  async function executeLiveWasm(src, compilerArg, seq = runSeq) {
    setStatus('Running…', 'busy');
    const compiler = compilerArg || (await compilerPromise);
    if (seq !== runSeq) return;
    const t0 = performance.now();

    if (compiler.available) {
      try {
        const res = await compiler.compileWasm(src);
        if (seq !== runSeq) return;
        const compileMs = performance.now() - t0;
        const wasmBytes = extractWasmBytes(res);
        const diag = extractDiagnostics(res);
        if (!wasmBytes || !isCompileOk(res)) {
          currentDiagnostics = diag || 'Compilation failed.';
          const html = renderAriadneHtml(currentDiagnostics);
          outputBody.innerHTML = html;
          setStatus(`Error · ${compileMs.toFixed(0)}ms`, 'err');
          liveCache.set(`output:${src}`, { html, status: `Error · ${compileMs.toFixed(0)}ms`, cls: 'err' });
          return;
        }
        currentDiagnostics = '';
        const runRes = await runWasmBytes(wasmBytes);
        if (seq !== runSeq) return;
        const combined = runRes.stdout + (runRes.stderr ? `\n[stderr]\n${runRes.stderr}` : '');
        currentOutput = combined;
        const html = combined
          ? `<pre class="output-pre">${escapeHtml(combined)}</pre>`
          : `<div class="output-empty">(exited with code ${runRes.exitCode}, no stdout)</div>`;
        outputBody.innerHTML = html;
        const statusText = `${compileMs.toFixed(0)}ms`;
        setStatus(statusText, runRes.exitCode === 0 ? 'ok' : 'err');
        liveCache.set(`output:${src}`, { html, status: statusText, cls: runRes.exitCode === 0 ? 'ok' : 'err' });
        return;
      } catch (err) {
        if (seq !== runSeq) return;
        currentDiagnostics = String(err);
        outputBody.innerHTML = renderAriadneHtml(currentDiagnostics);
        setStatus('Runtime error', 'err');
        return;
      }
    }

    if (!isDirty && !isBroken && pre?.wasmPath) {
      try {
        const wasmUrl = new URL(pre.wasmPath.replace(/^\.\//, ''), new URL('./micro/', window.location.href)).href;
        const resp = await fetch(wasmUrl);
        if (resp.ok) {
          const buf = new Uint8Array(await resp.arrayBuffer());
          const host = createBrowserHost({ quiet: true });
          const runRes = await runWasmBytes(buf, { host });
          const combined = runRes.stdout + (runRes.stderr ? `\n[stderr]\n${runRes.stderr}` : '');
          currentOutput = combined;
          outputBody.innerHTML = `<pre class="output-pre">${escapeHtml(combined)}</pre>`;
          setStatus(`${runRes.elapsedMs.toFixed(1)}ms`, 'ok');
          return;
        }
      } catch (_) {}
    }

    renderPrecompiledTab('output');
  }

  async function handleRun() {
    const seq = ++runSeq;
    runBtn.disabled = true;
    setStatus('Running…', 'busy');
    try {
      if (activeTab === 'output' || activeTab === 'diagnostics') {
        if (isBroken && !isDirty) {
          ensureTabButton('diagnostics');
          activeTab = 'diagnostics';
          syncTabButtons();
          const compiler = await compilerPromise;
          if (seq !== runSeq) return;
          if (compiler.available) await checkLiveDiagnostics(editor.getValue(), compiler, seq);
          else renderPrecompiledTab('diagnostics');
          if (seq === runSeq) updateVisual();
          return;
        }
        if (targets.includes('output')) {
          activeTab = 'output';
          syncTabButtons();
          await executeLiveWasm(editor.getValue(), null, seq);
          if (seq === runSeq) updateVisual();
        } else {
          await renderCurrentTab(true);
        }
      } else {
        await renderCurrentTab(true);
      }
    } finally {
      if (seq === runSeq) runBtn.disabled = false;
    }
  }

  runBtn.addEventListener('click', handleRun);

  if (breakBtn) {
    breakBtn.addEventListener('click', async () => {
      const seq = ++runSeq;
      runBtn.disabled = false;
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
        breakBtn.textContent = 'Fix it';
        editor.setValue(badSrc);
        ensureTabButton('diagnostics');
        activeTab = 'diagnostics';
        syncTabButtons();
        const compiler = await compilerPromise;
        if (compiler.available && !pre?.brokenDiagnostics) {
          await checkLiveDiagnostics(badSrc, compiler);
        } else {
          renderPrecompiledTab('diagnostics');
        }
        updateVisual();
      } else {
        isBroken = false;
        isDirty = false;
        currentDiagnostics = pre?.diagnostics ?? '';
        currentOutput = pre?.output ?? '';
        card.classList.remove('is-broken');
        breakBtn.classList.remove('is-broken');
        breakBtn.textContent = 'Break it';
        editor.setValue(originalSource);
        activeTab = example.defaultTab && targets.includes(example.defaultTab) ? example.defaultTab : targets[0];
        syncTabButtons();
        renderPrecompiledTab(activeTab);
        updateVisual();
      }
    });
  }

  resetBtn.addEventListener('click', () => {
    runSeq++;
    runBtn.disabled = false;
    isBroken = false;
    isDirty = false;
    liveCache.clear();
    currentOutput = pre?.output ?? '';
    currentDiagnostics = pre?.diagnostics ?? '';
    currentWgsl = pre?.wgsl ?? '';
    currentPtx = pre?.ptx ?? '';
    card.classList.remove('is-broken');
    if (breakBtn) {
      breakBtn.classList.remove('is-broken');
      breakBtn.textContent = 'Break it';
    }
    editor.setValue(originalSource);
    activeTab = example.defaultTab && targets.includes(example.defaultTab) ? example.defaultTab : targets[0];
    syncTabButtons();
    renderPrecompiledTab(activeTab);
    updateVisual();
  });

  pgBtn.addEventListener('click', async (e) => {
    e.preventDefault();
    const encoded = await encodeCodeToHash(editor.getValue());
    const targetParam = activeTab && activeTab !== 'output' ? `&target=${encodeURIComponent(activeTab)}` : '';
    window.location.href = `./playground/index.html#code=${encodeURIComponent(encoded)}${targetParam}`;
  });

  // Initial instant precompiled render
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

async function loadMicroVisuals() {
  try {
    return await import('./micro-visuals.js');
  } catch (_) {
    return null;
  }
}

async function initLanding() {
  const compilerPromise = loadGloriousCompiler('.');

  document.querySelectorAll('[data-copy-cmd]').forEach((btn) => {
    btn.addEventListener('click', () => {
      copyToClipboard(btn.getAttribute('data-copy-cmd') || '', 'Command copied');
    });
  });

  const mountEl = document.getElementById('micro-examples-root');
  const tocEl = document.getElementById('micro-toc');
  if (!mountEl) return;

  const [{ manifest, precompiled, isFallback }, microVisuals] = await Promise.all([
    loadMicroExamples(),
    loadMicroVisuals(),
  ]);

  mountEl.innerHTML = '';

  if (isFallback) {
    const banner = document.createElement('div');
    banner.className = 'micro-fallback-banner';
    banner.textContent = 'Preview mode: showing built-in signature examples.';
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
      <h3 class="micro-section-title">${escapeHtml(sec.sectionTitle)}</h3>
      ${sec.sectionBlurb ? `<p class="micro-section-blurb">${escapeHtml(sec.sectionBlurb)}</p>` : ''}
    `;
    section.appendChild(head);

    const grid = document.createElement('div');
    grid.className = 'micro-grid';
    for (const ex of (sec.examples || [])) {
      const pre = precompiled[ex.id] || {};
      grid.appendChild(createMicroCard(ex, pre, compilerPromise, microVisuals));
    }
    section.appendChild(grid);
    mountEl.appendChild(section);
  }
}

function initInstallStrip() {
  const cmdEl = document.getElementById('install-cmd-code');
  const copyBtn = document.getElementById('install-copy-btn');
  const tabs = Array.from(document.querySelectorAll('[data-install-os]'));
  if (!cmdEl || !tabs.length) return;

  const COMMANDS = {
    unix: 'curl -sSf https://malekire.github.io/glorious/install.sh | sh',
    win: 'irm https://malekire.github.io/glorious/install.ps1 | iex',
  };

  for (const tab of tabs) {
    tab.addEventListener('click', () => {
      const os = tab.dataset.installOs || 'unix';
      cmdEl.textContent = COMMANDS[os] || COMMANDS.unix;
      for (const t of tabs) {
        const active = t === tab;
        t.classList.toggle('active', active);
        t.setAttribute('aria-selected', active ? 'true' : 'false');
      }
    });
  }

  if (copyBtn) {
    copyBtn.addEventListener('click', async () => {
      const text = cmdEl.textContent || '';
      try {
        await navigator.clipboard.writeText(text);
        const orig = copyBtn.textContent;
        copyBtn.textContent = 'Copied!';
        setTimeout(() => { copyBtn.textContent = orig; }, 1600);
      } catch (_) {}
    });
  }
}

initInstallStrip();
initLanding();
