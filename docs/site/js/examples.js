// Glorious Examples Gallery Controller (`docs/site/examples/index.html`)
// Bevy-style clean left sidebar + centered scrollable canvas stage + source/IR panel below.
// Maintains 100% compatibility with all 20 flagship `view.js` modules:
//   mount(stageContainer, ctx) -> { destroy, onRecompile }

import { createBrowserHost } from './browser-host.js';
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
  copyToClipboard,
  showToast,
} from './share.js';

const MANIFEST_SOURCES = [
  { dir: 'shaders', label: 'Graphics & WebGPU', url: './shaders/manifest.json' },
  { dir: 'sim', label: 'Physics & Simulation', url: './sim/manifest.json' },
  { dir: 'covey', label: 'Covey ECS & UI', url: './covey/manifest.json' },
  { dir: 'science', label: 'Audio & Science', url: './science/manifest.json' },
  { dir: 'net', label: 'Networking & Systems', url: './net/manifest.json' },
  { dir: 'lab', label: 'GPU & Compiler Lab', url: './lab/manifest.json' },
];

const DRAWER_LANGS = {
  wgsl: 'wgsl',
  ptx: 'ptx',
  ssa: 'ssa',
  core: 'core',
  diagnostics: 'plain',
};

function resolveAssetUrl(rawPath, manifestDir) {
  if (!rawPath) return null;
  const trimmed = String(rawPath).trim();
  if (!trimmed) return null;
  if (/^(https?:|data:|blob:|\/)/.test(trimmed)) return trimmed;
  const noDot = trimmed.replace(/^\.\//, '');
  const rel = noDot.includes('/') ? `./${noDot}` : `./${manifestDir}/${noDot}`;
  return new URL(rel, window.location.href).href;
}

async function importDemoEntry(entryJs, manifestDir) {
  const cleaned = String(entryJs || '').replace(/^\.\//, '');
  const primary = new URL(`./${cleaned}`, window.location.href).href;
  try {
    return await import(primary);
  } catch (primaryErr) {
    if (!cleaned.startsWith(`${manifestDir}/`)) {
      const fallback = new URL(`./${manifestDir}/${cleaned}`, window.location.href).href;
      return await import(fallback);
    }
    throw primaryErr;
  }
}

async function fetchBytes(url) {
  const res = await fetch(url);
  if (!res.ok) throw new Error(`HTTP ${res.status} fetching ${url}`);
  return new Uint8Array(await res.arrayBuffer());
}

async function fetchText(url) {
  const res = await fetch(url);
  if (!res.ok) throw new Error(`HTTP ${res.status} fetching ${url}`);
  return await res.text();
}

async function loadAllManifests() {
  const settled = await Promise.allSettled(
    MANIFEST_SOURCES.map(async (src) => {
      const res = await fetch(src.url);
      if (!res.ok) return [];
      const raw = await res.json();
      const arr = Array.isArray(raw) ? raw : (Array.isArray(raw?.examples) ? raw.examples : []);
      return arr.map((item) => ({
        ...item,
        _dir: src.dir,
        category: item.category || raw?.category || src.label,
        tagline: item.tagline || item.subtitle || item.summary || item.description || '',
        badges: Array.isArray(item.badges) ? item.badges : (Array.isArray(item.tags) ? item.tags : []),
      }));
    })
  );

  const demos = [];
  for (const r of settled) {
    if (r.status === 'fulfilled' && Array.isArray(r.value)) {
      demos.push(...r.value);
    }
  }
  return demos;
}

async function initGallery() {
  const compilerPromise = loadGloriousCompiler('..');

  const shellEl = document.getElementById('gallery-shell');
  const sidebarToggleBtn = document.getElementById('toggle-sidebar-btn');
  const searchInput = document.getElementById('demo-search');
  const sidebarListEl = document.getElementById('sidebar-list');

  const stageTitleEl = document.getElementById('stage-demo-title');
  const stageTaglineEl = document.getElementById('stage-demo-tagline');
  const stageMetaEl = document.getElementById('stage-demo-meta');
  const stageContainerEl = document.getElementById('stage-container');
  const controlsEl = document.getElementById('stage-controls');
  const consoleEl = document.getElementById('stage-console');
  const gpuPillEl = document.getElementById('hud-gpu-pill');
  const fpsPillEl = document.getElementById('hud-fps-pill');

  const paneSourceEl = document.getElementById('pane-source');
  const paneOutputEl = document.getElementById('pane-output');
  const paneConsoleEl = document.getElementById('pane-console');
  const drawerEditorMount = document.getElementById('drawer-editor-mount');
  const drawerOutputEl = document.getElementById('drawer-output');
  const drawerStatusEl = document.getElementById('drawer-status');
  const recompileBtn = document.getElementById('recompile-btn');
  const shareDemoBtn = document.getElementById('share-demo-btn');
  const openPlaygroundBtn = document.getElementById('open-playground-btn');
  const drawerTabBtns = Array.from(document.querySelectorAll('[data-drawer-tab]'));

  // WebGPU availability readout
  const hasWebGpu = Boolean(navigator.gpu);
  if (gpuPillEl) {
    gpuPillEl.textContent = hasWebGpu ? 'WebGPU' : 'Canvas / WASM';
    gpuPillEl.className = 'hud-item ' + (hasWebGpu ? 'gpu-on' : 'gpu-off');
  }

  // Lightweight FPS indicator
  let frames = 0;
  let lastFpsTick = performance.now();
  function tickFps(now) {
    frames++;
    if (now - lastFpsTick >= 500) {
      const fps = Math.round((frames * 1000) / (now - lastFpsTick));
      if (fpsPillEl) fpsPillEl.textContent = `${fps} FPS`;
      frames = 0;
      lastFpsTick = now;
    }
    requestAnimationFrame(tickFps);
  }
  requestAnimationFrame(tickFps);

  // State
  let allDemos = [];
  let searchQuery = '';
  let activeDemo = null;
  let activeHandle = null;
  let activeTab = 'source';
  let cachedPreArtifacts = { wgsl: '', ptx: '' };
  let isEditorDirty = false;
  let mountSeq = 0;
  let drawerSeq = 0;

  const editor = createCodeEditor(drawerEditorMount, {
    value: '// Select an example to inspect and edit its Glorious source.\n',
    lang: 'glorious',
    fill: true,
    ariaLabel: 'Example Glorious source code',
    onChange() {
      isEditorDirty = true;
    },
    onRunShortcut() {
      handleRecompile();
    },
  });

  function setDrawerStatus(text, cls = '') {
    if (!drawerStatusEl) return;
    drawerStatusEl.textContent = text;
    drawerStatusEl.className = 'pane-status' + (cls ? ' ' + cls : '');
  }

  function log(msg) {
    if (!consoleEl) return;
    const text = typeof msg === 'string' ? msg : JSON.stringify(msg);
    consoleEl.textContent += (consoleEl.textContent && !consoleEl.textContent.endsWith('\n') ? '\n' : '') + text;
    consoleEl.scrollTop = consoleEl.scrollHeight;
  }

  function clearLog() {
    if (consoleEl) consoleEl.textContent = '';
  }

  function selectPanelTab(tab) {
    activeTab = tab;
    drawerTabBtns.forEach((b) => b.classList.toggle('active', b.dataset.drawerTab === tab));
    paneSourceEl?.classList.toggle('active', tab === 'source');
    paneConsoleEl?.classList.toggle('active', tab === 'console');
    paneOutputEl?.classList.toggle('active', tab !== 'source' && tab !== 'console');

    if (tab !== 'source' && tab !== 'console') {
      refreshDrawerTarget();
    } else if (tab === 'source') {
      setDrawerStatus('', '');
    }
  }

  sidebarToggleBtn?.addEventListener('click', () => {
    shellEl?.classList.toggle('sidebar-collapsed');
  });

  for (const btn of drawerTabBtns) {
    btn.addEventListener('click', () => {
      selectPanelTab(btn.dataset.drawerTab || 'source');
    });
  }

  async function refreshDrawerTarget() {
    if (!drawerOutputEl || activeTab === 'source' || activeTab === 'console') return;
    const seq = ++drawerSeq;
    const tab = activeTab;
    const src = editor.getValue();

    // Use precompiled WGSL / PTX artifacts directly when source has not been edited.
    if (!isEditorDirty) {
      if (tab === 'wgsl' && cachedPreArtifacts.wgsl) {
        drawerOutputEl.innerHTML = `<pre class="output-code">${highlightCode(cachedPreArtifacts.wgsl, 'wgsl')}</pre>`;
        setDrawerStatus('WGSL', 'ok');
        return;
      }
      if (tab === 'ptx' && cachedPreArtifacts.ptx) {
        drawerOutputEl.innerHTML = `<pre class="output-code">${highlightCode(cachedPreArtifacts.ptx, 'ptx')}</pre>`;
        setDrawerStatus('PTX', 'ok');
        return;
      }
    }

    if (tab === 'wgsl' && cachedPreArtifacts.wgsl) {
      drawerOutputEl.innerHTML = `<pre class="output-code">${highlightCode(cachedPreArtifacts.wgsl, 'wgsl')}</pre>`;
      setDrawerStatus('WGSL', 'ok');
    } else if (tab === 'ptx' && cachedPreArtifacts.ptx) {
      drawerOutputEl.innerHTML = `<pre class="output-code">${highlightCode(cachedPreArtifacts.ptx, 'ptx')}</pre>`;
      setDrawerStatus('PTX', 'ok');
    }

    const compiler = await compilerPromise;
    if (seq !== drawerSeq) return;
    if (!compiler.available) {
      if ((tab === 'wgsl' && cachedPreArtifacts.wgsl) || (tab === 'ptx' && cachedPreArtifacts.ptx)) {
        return;
      }
      drawerOutputEl.innerHTML = renderAriadneHtml(
        `Note: In-browser gloriousc.wasm is not loaded yet.\nTarget "${tab.toUpperCase()}" compiles live once gloriousc.wasm is available.`,
        { title: 'Compiler Output' }
      );
      setDrawerStatus('Precompiled', '');
      return;
    }

    setDrawerStatus(`Compiling…`, 'busy');
    const t0 = performance.now();
    try {
      if (tab === 'diagnostics') {
        const res = await compiler.check(src);
        if (seq !== drawerSeq) return;
        const ms = (performance.now() - t0).toFixed(1);
        const diag = extractDiagnostics(res);
        drawerOutputEl.innerHTML = renderAriadneHtml(diag);
        setDrawerStatus(diag.trim() ? `Error · ${ms}ms` : `0 errors · ${ms}ms`, diag.trim() ? 'err' : 'ok');
      } else {
        const res = await compiler.compileTarget(src, tab);
        if (seq !== drawerSeq) return;
        const ms = (performance.now() - t0).toFixed(1);
        const diag = extractDiagnostics(res);
        const out = extractTextOutput(res);
        if (!isCompileOk(res) && diag) {
          drawerOutputEl.innerHTML = renderAriadneHtml(diag);
          setDrawerStatus(`Error · ${ms}ms`, 'err');
        } else {
          drawerOutputEl.innerHTML = `<pre class="output-code">${highlightCode(out || diag, DRAWER_LANGS[tab] || 'plain')}</pre>`;
          setDrawerStatus(`${ms}ms`, 'ok');
        }
      }
    } catch (err) {
      if (seq !== drawerSeq) return;
      drawerOutputEl.innerHTML = renderAriadneHtml(String(err));
      setDrawerStatus('Error', 'err');
    }
  }

  async function handleRecompile() {
    if (!activeDemo) return;
    const compiler = await compilerPromise;
    if (!compiler.available) {
      showToast('In-browser gloriousc.wasm is not available yet');
      return;
    }
    const src = editor.getValue();
    recompileBtn.disabled = true;
    setDrawerStatus('Recompiling…', 'busy');
    const t0 = performance.now();

    try {
      const wasmRes = await compiler.compileWasm(src);
      const wasmBytes = extractWasmBytes(wasmRes);
      const diag = extractDiagnostics(wasmRes);

      if (!wasmBytes || !isCompileOk(wasmRes)) {
        selectPanelTab('diagnostics');
        drawerOutputEl.innerHTML = renderAriadneHtml(diag || 'Recompile failed.');
        setDrawerStatus('Compile error', 'err');
        return;
      }

      let wgslText = null;
      if (activeDemo.wgsl || src.includes('#[gpu_kernel]')) {
        try {
          const wgslRes = await compiler.compileTarget(src, 'wgsl');
          if (isCompileOk(wgslRes)) {
            wgslText = extractTextOutput(wgslRes);
            cachedPreArtifacts.wgsl = wgslText;
          }
        } catch (_) {}
      }

      const ms = (performance.now() - t0).toFixed(0);
      if (activeHandle && typeof activeHandle.onRecompile === 'function') {
        await activeHandle.onRecompile(wasmBytes, wgslText);
        setDrawerStatus(`Hot-swapped · ${ms}ms`, 'ok');
        showToast(`Recompiled ${activeDemo.title} (${ms}ms)`);
      } else {
        setDrawerStatus(`Compiled · ${ms}ms`, 'ok');
        showToast(`Compiled (${wasmBytes.length} B)`);
      }
      if (activeTab !== 'source' && activeTab !== 'console') {
        refreshDrawerTarget();
      }
    } catch (err) {
      selectPanelTab('diagnostics');
      drawerOutputEl.innerHTML = renderAriadneHtml(String(err));
      setDrawerStatus('Error', 'err');
    } finally {
      recompileBtn.disabled = false;
    }
  }

  recompileBtn?.addEventListener('click', handleRecompile);

  shareDemoBtn?.addEventListener('click', async () => {
    if (!activeDemo) return;
    const encoded = await encodeCodeToHash(editor.getValue());
    const hash = `#id=${encodeURIComponent(activeDemo.id)}&code=${encodeURIComponent(encoded)}`;
    const url = window.location.origin + window.location.pathname + hash;
    setHashParams({ id: activeDemo.id, code: encoded }, true);
    copyToClipboard(url, 'Shareable URL copied');
  });

  openPlaygroundBtn?.addEventListener('click', async (e) => {
    e.preventDefault();
    const encoded = await encodeCodeToHash(editor.getValue());
    window.location.href = `../playground/index.html#code=${encodeURIComponent(encoded)}`;
  });

  async function mountDemo(demo, overrideCode = null) {
    const seq = ++mountSeq;
    drawerSeq++;
    isEditorDirty = Boolean(overrideCode);
    window.scrollTo({ top: 0, behavior: 'instant' });

    if (activeHandle && typeof activeHandle.destroy === 'function') {
      try { await activeHandle.destroy(); } catch (err) { console.warn('destroy error:', err); }
    }
    activeHandle = null;
    activeDemo = demo;
    cachedPreArtifacts = { wgsl: '', ptx: '' };

    sidebarListEl.querySelectorAll('.demo-item').forEach((el) => {
      el.classList.toggle('active', el.dataset.demoId === demo.id);
    });

    stageTitleEl.textContent = demo.title || demo.id;
    stageTaglineEl.textContent = demo.tagline || '';
    if (stageMetaEl) {
      stageMetaEl.textContent = (demo.badges && demo.badges.length)
        ? demo.badges.join(' · ')
        : '';
    }

    clearLog();
    controlsEl.innerHTML = '';
    stageContainerEl.innerHTML = '';
    const canvas = document.createElement('canvas');
    canvas.className = 'stage-canvas';
    canvas.width = 960;
    canvas.height = 540;
    stageContainerEl.appendChild(canvas);

    const wasmUrl = resolveAssetUrl(demo.wasm, demo._dir);
    const wgslUrl = resolveAssetUrl(demo.wgsl, demo._dir);
    const ptxUrl = resolveAssetUrl(demo.ptx, demo._dir);
    const sourceUrl = resolveAssetUrl(demo.source, demo._dir);

    if (!overrideCode) {
      setHashParams({ id: demo.id }, true);
    }

    const loadAssetsPromise = Promise.all([
      overrideCode !== null
        ? Promise.resolve(overrideCode)
        : (sourceUrl ? fetchText(sourceUrl).catch(() => `// Could not load ${demo.source}\n`) : Promise.resolve('// No source file listed.\n')),
      wgslUrl ? fetchText(wgslUrl).catch(() => '') : Promise.resolve(''),
      ptxUrl ? fetchText(ptxUrl).catch(() => '') : Promise.resolve(''),
    ]);

    loadAssetsPromise.then(([srcText, wgslText, ptxText]) => {
      if (seq !== mountSeq) return;
      editor.setValue(srcText);
      isEditorDirty = Boolean(overrideCode);
      cachedPreArtifacts.wgsl = wgslText;
      cachedPreArtifacts.ptx = ptxText;
      if (activeTab !== 'source' && activeTab !== 'console') {
        refreshDrawerTarget();
      }
    });

    const compiler = await compilerPromise;
    if (seq !== mountSeq) return;

    try {
      const mod = await importDemoEntry(demo.entryJs, demo._dir);
      if (seq !== mountSeq) return;
      const mountFn = mod.mount || mod.default;
      if (typeof mountFn !== 'function') {
        throw new Error(`Module ${demo.entryJs} does not export mount(stageContainer, ctx)`);
      }

      const ctx = {
        canvas,
        consoleEl,
        controlsEl,
        wasmUrl,
        wgslUrl,
        ptxUrl,
        log,
        clearLog,
        fetchBytes,
        fetchText,
        createBrowserHost,
        compiler: compiler.raw || compiler,
      };

      const handle = await mountFn(stageContainerEl, ctx);
      if (seq !== mountSeq) {
        if (handle && typeof handle.destroy === 'function') handle.destroy();
        return;
      }
      activeHandle = handle || {};

      if (overrideCode && compiler.available && typeof activeHandle.onRecompile === 'function') {
        await handleRecompile();
      }
    } catch (err) {
      if (seq !== mountSeq) return;
      log(`Mount error for ${demo.id}: ${err && err.message ? err.message : err}`);
      stageContainerEl.innerHTML = `
        <div class="stage-empty">
          <h2>Could not load "${escapeHtml(demo.title || demo.id)}"</h2>
          <p>${escapeHtml(err && err.message ? err.message : String(err))}</p>
        </div>
      `;
    }
  }

  function renderSidebar() {
    const q = searchQuery.trim().toLowerCase();
    const filtered = allDemos.filter((d) => {
      if (!q) return true;
      const hay = [d.id, d.title, d.tagline, d.category, ...(d.badges || [])].join(' ').toLowerCase();
      return hay.includes(q);
    });

    sidebarListEl.innerHTML = '';
    if (filtered.length === 0) {
      sidebarListEl.innerHTML = `<div style="padding:16px 14px;color:var(--text-3);font-size:0.82rem;">No matching examples.</div>`;
      return;
    }

    const groups = new Map();
    for (const d of filtered) {
      const cat = d.category || 'Other';
      if (!groups.has(cat)) groups.set(cat, []);
      groups.get(cat).push(d);
    }

    for (const [cat, items] of groups.entries()) {
      const group = document.createElement('div');
      group.className = 'sidebar-group';

      const heading = document.createElement('div');
      heading.className = 'sidebar-group-title';
      heading.textContent = cat;
      group.appendChild(heading);

      for (const demo of items) {
        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = 'demo-item' + (activeDemo && activeDemo.id === demo.id ? ' active' : '');
        btn.dataset.demoId = demo.id;
        btn.textContent = demo.title || demo.id;
        btn.title = demo.title || demo.id;
        btn.addEventListener('click', () => mountDemo(demo));
        group.appendChild(btn);
      }

      sidebarListEl.appendChild(group);
    }
  }

  searchInput?.addEventListener('input', () => {
    searchQuery = searchInput.value;
    renderSidebar();
  });

  allDemos = await loadAllManifests();
  renderSidebar();

  if (allDemos.length === 0) {
    stageTitleEl.textContent = 'Examples';
    stageTaglineEl.textContent = 'No example manifests found.';
    stageContainerEl.innerHTML = `
      <div class="stage-empty">
        <h2>No examples loaded</h2>
        <p>Build the site example manifests with <code>docs/site/build-site.sh</code>.</p>
      </div>
    `;
    return;
  }

  const params = parseHashParams();
  const initialDemo = (params.id && allDemos.find((d) => d.id === params.id)) || allDemos[0];
  const sharedCode = params.code ? await decodeCodeFromHash(params.code) : null;
  await mountDemo(initialDemo, sharedCode);
}

initGallery();
