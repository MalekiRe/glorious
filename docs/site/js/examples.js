// Glorious Heavy Flagships Gallery Controller (`docs/site/examples/index.html`)
// Discovers all 6 flagship manifests in parallel, mounts each demo's `mount(stageContainer, ctx)`
// with `{ destroy, onRecompile }`, and provides a collapsible live Godbolt & Hot-Swap drawer.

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
  { dir: 'shaders', label: 'Shaders & GPU', url: './shaders/manifest.json' },
  { dir: 'sim', label: 'Simulation', url: './sim/manifest.json' },
  { dir: 'science', label: 'Science & ML', url: './science/manifest.json' },
  { dir: 'covey', label: 'Covey ECS', url: './covey/manifest.json' },
  { dir: 'net', label: 'Networking', url: './net/manifest.json' },
  { dir: 'lab', label: 'Compiler Lab', url: './lab/manifest.json' },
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
  // If path already includes the subdir or another folder, resolve from examples/ root;
  // otherwise resolve relative to the manifest's subdirectory.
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

function badgeClass(label) {
  const s = String(label || '').toLowerCase();
  if (s.includes('webgpu') || s.includes('wgsl') || s.includes('gpu') || s.includes('ptx')) return 'badge badge-cyan';
  if (s.includes('linear') || s.includes('ecs') || s.includes('covey')) return 'badge badge-gold';
  if (s.includes('wasm') || s.includes('effect') || s.includes('quic') || s.includes('iroh')) return 'badge badge-emerald';
  if (s.includes('simd') || s.includes('soa') || s.includes('comptime')) return 'badge badge-violet';
  return 'badge';
}

async function loadAllManifests() {
  const settled = await Promise.allSettled(
    MANIFEST_SOURCES.map(async (src) => {
      const res = await fetch(src.url);
      if (!res.ok) return [];
      const arr = await res.json();
      if (!Array.isArray(arr)) return [];
      return arr.map((item) => ({
        ...item,
        _dir: src.dir,
        category: item.category || src.label,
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
  const catPillsEl = document.getElementById('category-pills');
  const sidebarListEl = document.getElementById('sidebar-list');

  const stageTitleEl = document.getElementById('stage-demo-title');
  const stageTaglineEl = document.getElementById('stage-demo-tagline');
  const stageBadgesEl = document.getElementById('stage-demo-badges');
  const stageContainerEl = document.getElementById('stage-container');
  const controlsEl = document.getElementById('stage-controls');
  const consoleEl = document.getElementById('stage-console');
  const gpuPillEl = document.getElementById('hud-gpu-pill');
  const fpsPillEl = document.getElementById('hud-fps-pill');

  const drawerEl = document.getElementById('code-drawer');
  const drawerToggleBtn = document.getElementById('toggle-drawer-btn');
  const drawerEditorMount = document.getElementById('drawer-editor-mount');
  const drawerOutputEl = document.getElementById('drawer-output');
  const drawerStatusEl = document.getElementById('drawer-status');
  const recompileBtn = document.getElementById('recompile-btn');
  const shareDemoBtn = document.getElementById('share-demo-btn');
  const openPlaygroundBtn = document.getElementById('open-playground-btn');
  const drawerTabBtns = Array.from(document.querySelectorAll('[data-drawer-tab]'));

  // Detect WebGPU availability
  const hasWebGpu = Boolean(navigator.gpu);
  if (gpuPillEl) {
    gpuPillEl.textContent = hasWebGpu ? 'WebGPU Ready' : 'Canvas 2D / WASM';
    gpuPillEl.className = 'hud-pill ' + (hasWebGpu ? 'gpu-on' : 'gpu-off');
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
  let activeCategory = 'All';
  let searchQuery = '';
  let activeDemo = null;
  let activeHandle = null;
  let activeDrawerTab = 'wgsl';
  let cachedPreArtifacts = { wgsl: '', ptx: '' };
  let mountSeq = 0;

  const editor = createCodeEditor(drawerEditorMount, {
    value: '// Select a flagship demo to inspect & live-edit its Glorious source.\n',
    lang: 'glorious',
    fill: true,
    ariaLabel: 'Flagship demo Glorious source code',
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

  sidebarToggleBtn?.addEventListener('click', () => {
    shellEl?.classList.toggle('sidebar-collapsed');
  });

  drawerToggleBtn?.addEventListener('click', () => {
    const collapsed = drawerEl?.classList.toggle('collapsed');
    drawerToggleBtn.textContent = collapsed ? '▲ Code & Godbolt' : '▼ Code & Godbolt';
  });

  for (const btn of drawerTabBtns) {
    btn.addEventListener('click', () => {
      activeDrawerTab = btn.dataset.drawerTab || 'wgsl';
      drawerTabBtns.forEach((b) => b.classList.toggle('active', b === btn));
      refreshDrawerTarget();
    });
  }

  async function refreshDrawerTarget() {
    if (!drawerOutputEl) return;
    const src = editor.getValue();

    // Instant precompiled WGSL/PTX if available and user hasn't requested live compile yet
    if (activeDrawerTab === 'wgsl' && cachedPreArtifacts.wgsl) {
      drawerOutputEl.innerHTML = `<pre class="output-code">${highlightCode(cachedPreArtifacts.wgsl, 'wgsl')}</pre>`;
      setDrawerStatus('WGSL', 'ok');
    } else if (activeDrawerTab === 'ptx' && cachedPreArtifacts.ptx) {
      drawerOutputEl.innerHTML = `<pre class="output-code">${highlightCode(cachedPreArtifacts.ptx, 'ptx')}</pre>`;
      setDrawerStatus('PTX', 'ok');
    }

    const compiler = await compilerPromise;
    if (!compiler.available) {
      if ((activeDrawerTab === 'wgsl' && cachedPreArtifacts.wgsl) || (activeDrawerTab === 'ptx' && cachedPreArtifacts.ptx)) {
        return;
      }
      drawerOutputEl.innerHTML = renderAriadneHtml(
        `Note: In-browser gloriousc.wasm is not loaded yet.\nTarget "${activeDrawerTab.toUpperCase()}" compiles live once docs/site/compiler/ is built.`,
        { title: 'Godbolt Drawer' }
      );
      setDrawerStatus('Precompiled mode', '');
      return;
    }

    setDrawerStatus(`Compiling ${activeDrawerTab.toUpperCase()}…`, 'busy');
    const t0 = performance.now();
    try {
      if (activeDrawerTab === 'diagnostics') {
        const res = await compiler.check(src);
        const ms = (performance.now() - t0).toFixed(1);
        const diag = extractDiagnostics(res);
        drawerOutputEl.innerHTML = renderAriadneHtml(diag);
        setDrawerStatus(diag.trim() ? `Diagnostics · ${ms}ms` : `0 errors · ${ms}ms`, diag.trim() ? 'err' : 'ok');
      } else {
        const res = await compiler.compileTarget(src, activeDrawerTab);
        const ms = (performance.now() - t0).toFixed(1);
        const diag = extractDiagnostics(res);
        const out = extractTextOutput(res);
        if (!isCompileOk(res) && diag) {
          drawerOutputEl.innerHTML = renderAriadneHtml(diag);
          setDrawerStatus(`Error · ${ms}ms`, 'err');
        } else {
          drawerOutputEl.innerHTML = `<pre class="output-code">${highlightCode(out || diag, DRAWER_LANGS[activeDrawerTab] || 'plain')}</pre>`;
          setDrawerStatus(`${activeDrawerTab.toUpperCase()} · ${ms}ms`, 'ok');
        }
      }
    } catch (err) {
      drawerOutputEl.innerHTML = renderAriadneHtml(String(err));
      setDrawerStatus('Compile error', 'err');
    }
  }

  async function handleRecompile() {
    if (!activeDemo) return;
    const compiler = await compilerPromise;
    if (!compiler.available) {
      showToast('In-browser gloriousc.wasm not available yet');
      return;
    }
    const src = editor.getValue();
    recompileBtn.disabled = true;
    setDrawerStatus('Recompiling & hot-swapping…', 'busy');
    const t0 = performance.now();

    try {
      const wasmRes = await compiler.compileWasm(src);
      const wasmBytes = extractWasmBytes(wasmRes);
      const diag = extractDiagnostics(wasmRes);

      if (!wasmBytes || !isCompileOk(wasmRes)) {
        activeDrawerTab = 'diagnostics';
        drawerTabBtns.forEach((b) => b.classList.toggle('active', b.dataset.drawerTab === 'diagnostics'));
        drawerOutputEl.innerHTML = renderAriadneHtml(diag || 'Recompile failed.');
        setDrawerStatus('Compile error', 'err');
        if (drawerEl?.classList.contains('collapsed')) {
          drawerEl.classList.remove('collapsed');
          drawerToggleBtn.textContent = '▼ Code & Godbolt';
        }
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
        setDrawerStatus(`Hot-swapped in ${ms}ms`, 'ok');
        showToast(`Hot-swapped ${activeDemo.title} in ${ms}ms`);
      } else {
        setDrawerStatus(`Compiled (${wasmBytes.length} B) in ${ms}ms`, 'ok');
        showToast(`Compiled (${wasmBytes.length} B) — demo has no onRecompile hook`);
      }
      refreshDrawerTarget();
    } catch (err) {
      drawerOutputEl.innerHTML = renderAriadneHtml(String(err));
      setDrawerStatus('Hot-swap failed', 'err');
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
    copyToClipboard(url, 'Shareable demo URL copied!');
  });

  openPlaygroundBtn?.addEventListener('click', async (e) => {
    e.preventDefault();
    const encoded = await encodeCodeToHash(editor.getValue());
    window.location.href = `../playground/index.html#code=${encodeURIComponent(encoded)}`;
  });

  async function mountDemo(demo, overrideCode = null) {
    const seq = ++mountSeq;

    // Destroy previous demo cleanly
    if (activeHandle && typeof activeHandle.destroy === 'function') {
      try { await activeHandle.destroy(); } catch (err) { console.warn('destroy error:', err); }
    }
    activeHandle = null;
    activeDemo = demo;
    cachedPreArtifacts = { wgsl: '', ptx: '' };

    // Highlight active item in sidebar
    sidebarListEl.querySelectorAll('.demo-item').forEach((el) => {
      el.classList.toggle('active', el.dataset.demoId === demo.id);
    });

    // Update header
    stageTitleEl.textContent = demo.title || demo.id;
    stageTaglineEl.textContent = demo.tagline || '';
    stageBadgesEl.innerHTML = '';
    for (const b of (demo.badges || [])) {
      const span = document.createElement('span');
      span.className = badgeClass(b);
      span.textContent = b;
      stageBadgesEl.appendChild(span);
    }

    // Reset stage, controls, console
    clearLog();
    controlsEl.innerHTML = '';
    stageContainerEl.innerHTML = '';
    const canvas = document.createElement('canvas');
    canvas.className = 'stage-canvas';
    canvas.width = 960;
    canvas.height = 540;
    stageContainerEl.appendChild(canvas);

    // Resolve URLs
    const wasmUrl = resolveAssetUrl(demo.wasm, demo._dir);
    const wgslUrl = resolveAssetUrl(demo.wgsl, demo._dir);
    const ptxUrl = resolveAssetUrl(demo.ptx, demo._dir);
    const sourceUrl = resolveAssetUrl(demo.source, demo._dir);

    // Update hash (preserve code if overridden)
    if (!overrideCode) {
      setHashParams({ id: demo.id }, true);
    }

    // Load source + precompiled WGSL/PTX in parallel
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
      cachedPreArtifacts.wgsl = wgslText;
      cachedPreArtifacts.ptx = ptxText;
      refreshDrawerTarget();
    });

    // Mount demo entry module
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
          <h2>Could not mount "${escapeHtml(demo.title || demo.id)}"</h2>
          <p>${escapeHtml(err && err.message ? err.message : String(err))}</p>
        </div>
      `;
    }
  }

  function renderSidebar() {
    const q = searchQuery.trim().toLowerCase();
    const filtered = allDemos.filter((d) => {
      if (activeCategory !== 'All' && d.category !== activeCategory) return false;
      if (!q) return true;
      const hay = [d.id, d.title, d.tagline, d.category, ...(d.badges || [])].join(' ').toLowerCase();
      return hay.includes(q);
    });

    sidebarListEl.innerHTML = '';
    if (filtered.length === 0) {
      sidebarListEl.innerHTML = `<div style="padding:18px 10px;color:var(--text-3);font-size:0.82rem;text-align:center;">No flagship demos match your filter.</div>`;
      return;
    }

    // Group by category
    const groups = new Map();
    for (const d of filtered) {
      const cat = d.category || 'Other';
      if (!groups.has(cat)) groups.set(cat, []);
      groups.get(cat).push(d);
    }

    for (const [cat, items] of groups.entries()) {
      const group = document.createElement('div');
      group.className = 'sidebar-group';
      group.innerHTML = `<div class="sidebar-group-title"><span>${escapeHtml(cat)}</span><span>${items.length}</span></div>`;

      for (const demo of items) {
        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = 'demo-item' + (activeDemo && activeDemo.id === demo.id ? ' active' : '');
        btn.dataset.demoId = demo.id;
        btn.innerHTML = `
          <div class="demo-item-title">${escapeHtml(demo.title || demo.id)}</div>
          ${demo.tagline ? `<div class="demo-item-tagline">${escapeHtml(demo.tagline)}</div>` : ''}
          ${(demo.badges && demo.badges.length)
            ? `<div class="demo-item-badges">${demo.badges.map((b) => `<span class="${badgeClass(b)}">${escapeHtml(b)}</span>`).join('')}</div>`
            : ''}
        `;
        btn.addEventListener('click', () => mountDemo(demo));
        group.appendChild(btn);
      }

      sidebarListEl.appendChild(group);
    }
  }

  function renderCategories() {
    const cats = ['All', ...Array.from(new Set(allDemos.map((d) => d.category)))];
    catPillsEl.innerHTML = '';
    for (const c of cats) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'cat-pill' + (c === activeCategory ? ' active' : '');
      btn.textContent = c;
      btn.addEventListener('click', () => {
        activeCategory = c;
        renderCategories();
        renderSidebar();
      });
      catPillsEl.appendChild(btn);
    }
  }

  searchInput?.addEventListener('input', () => {
    searchQuery = searchInput.value;
    renderSidebar();
  });

  // Load manifests
  allDemos = await loadAllManifests();
  renderCategories();
  renderSidebar();

  if (allDemos.length === 0) {
    stageTitleEl.textContent = 'Flagship Examples Gallery';
    stageTaglineEl.textContent = 'Waiting for flagship demo manifests to be built or merged.';
    stageContainerEl.innerHTML = `
      <div class="stage-empty">
        <h2>Ready for 60 FPS WebGPU &amp; WASM Flagships</h2>
        <p>This gallery dynamically discovers all flagship demo packs from the 6 category manifests below. Run <code>docs/site/build-site.sh</code> or merge Tracks S4–S9 to populate live demos.</p>
        <div class="stage-empty-paths">
          ${MANIFEST_SOURCES.map((m) => `<span class="badge badge-cyan">${escapeHtml(m.url)}</span>`).join('')}
        </div>
      </div>
    `;
    return;
  }

  // Deep-link via `#id=...&code=...`
  const params = parseHashParams();
  const initialDemo = (params.id && allDemos.find((d) => d.id === params.id)) || allDemos[0];
  const sharedCode = params.code ? await decodeCodeFromHash(params.code) : null;
  await mountDemo(initialDemo, sharedCode);
}

initGallery();
