#!/usr/bin/env node
/**
 * Comprehensive Headless Chromium CDP QA Suite for the Glorious Static Site.
 *
 * Tests all 4 pages at BOTH 1920x1080 and 3840x1900 (4K):
 *   1. Landing page (/) — all 22 inline micro-example cards, canvas rendering,
 *      live Run, live code editing + re-run, "Break it!" Ariadne diagnostics,
 *      comparison table Compiler size (LOC) row, zero overflow/errors.
 *   2. Examples gallery (/examples/) — ALL 20 flagship demos, canvas/DOM render,
 *      control interaction, source pane scrolling (scrollTop + wheel), compiler tabs.
 *   3. Playground (/playground/) — ALL 5 presets execution, ALL 10 targets on
 *      gpu-kernel, Compare panel + Load into Editor, scrolling, deliberate
 *      linear leak Ariadne Error[E0302].
 *   4. Book (/book/index.html) — chapter navigation, zero 404s, layout/scaling.
 *
 * Uses pure CPU software rendering (--disable-gpu + SwiftShader WebGL) — zero host GPU usage.
 */

import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import net from 'node:net';
import { spawn, execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '../..');
const SITE_DIR = path.join(REPO_ROOT, 'docs/site');
const BOOK_SRC_DIR = path.join(REPO_ROOT, 'docs/book');
const SHOTS_DIR = process.env.SITE_QA_SHOTS || '/tmp/site-qa-shots';
const SAVE_SHOTS = process.env.SITE_QA_NO_SHOTS !== '1';
const CHROMIUM_BIN = process.env.CHROMIUM_BIN || '/usr/bin/chromium';

const MIME_TYPES = {
  '.html': 'text/html; charset=utf-8',
  '.htm': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.mjs': 'application/javascript; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.wasm': 'application/wasm',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.jpeg': 'image/jpeg',
  '.gif': 'image/gif',
  '.ico': 'image/x-icon',
  '.woff': 'font/woff',
  '.woff2': 'font/woff2',
  '.ttf': 'font/ttf',
  '.eot': 'application/vnd.ms-fontobject',
  '.glorious': 'text/plain; charset=utf-8',
  '.wgsl': 'text/plain; charset=utf-8',
  '.ptx': 'text/plain; charset=utf-8',
  '.txt': 'text/plain; charset=utf-8',
  '.md': 'text/markdown; charset=utf-8',
  '.toml': 'text/plain; charset=utf-8',
};

const ALL_20_DEMOS = [
  'raymarch_sdf',
  'gaussian_splat',
  'path_tracer',
  'boids_galaxy',
  'falling_sand',
  'verlet_cloth',
  'fm_synth',
  'feynman_lab',
  'procedural_terrain',
  'covey_arena',
  'covey_timetravel',
  'covey_relations',
  'covey_ui',
  'iroh_quic',
  'crypto_workbench',
  'effects_matrix',
  'gpu_profiler_lab',
  'soa_warp_lab',
  'hotpatch_sim',
  'escape_room',
];

const KEY_DEMO_SHOTS = new Set([
  'raymarch_sdf',
  'boids_galaxy',
  'falling_sand',
  'covey_arena',
  'covey_ui',
  'feynman_lab',
  'crypto_workbench',
  'gpu_profiler_lab',
  'escape_room',
]);

const ALL_5_PRESETS = [
  'linear-tx',
  'effects',
  'library-control-flow',
  'gpu-kernel',
  'comptime-spread',
];

const ALL_10_TARGETS = [
  'wasm',
  'diagnostics',
  'wgsl',
  'ptx-sm86',
  'ptx-sm120a',
  'spirv',
  'ssa',
  'core',
  'c99',
  'gpu-inspect',
];

function sleep(ms) {
  return new Promise((r) => setTimeout(r, ms));
}

function getFreePort() {
  return new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.unref();
    srv.on('error', reject);
    srv.listen(0, '127.0.0.1', () => {
      const { port } = srv.address();
      srv.close(() => resolve(port));
    });
  });
}

function ensureBookBuilt() {
  const siteBookIndex = path.join(SITE_DIR, 'book', 'index.html');
  if (fs.existsSync(siteBookIndex)) {
    return { bookDir: path.join(SITE_DIR, 'book'), tempDir: null };
  }
  const tempBook = fs.mkdtempSync(path.join(os.tmpdir(), 'site-qa-book-'));
  execFileSync('mdbook', ['build', BOOK_SRC_DIR, '--dest-dir', tempBook], {
    stdio: 'pipe',
  });
  return { bookDir: tempBook, tempDir: tempBook };
}

function startStaticServer(port, bookDir) {
  return new Promise((resolve, reject) => {
    const server = http.createServer((req, res) => {
      try {
        const parsed = new URL(req.url, `http://127.0.0.1:${port}`);
        let reqPath = decodeURIComponent(parsed.pathname);
        if (reqPath.endsWith('/')) reqPath += 'index.html';

        let filePath;
        if (reqPath.startsWith('/book/') && bookDir !== path.join(SITE_DIR, 'book')) {
          const relBook = reqPath.slice('/book/'.length);
          filePath = path.resolve(bookDir, relBook);
          if (!filePath.startsWith(path.resolve(bookDir))) {
            res.writeHead(403);
            res.end('Forbidden');
            return;
          }
        } else {
          const rel = reqPath.replace(/^\/+/, '');
          filePath = path.resolve(SITE_DIR, rel);
          if (!filePath.startsWith(path.resolve(SITE_DIR))) {
            res.writeHead(403);
            res.end('Forbidden');
            return;
          }
        }

        if (fs.existsSync(filePath) && fs.statSync(filePath).isDirectory()) {
          filePath = path.join(filePath, 'index.html');
        }

        if (!fs.existsSync(filePath)) {
          res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
          res.end(`Not Found: ${reqPath}`);
          return;
        }

        const ext = path.extname(filePath).toLowerCase();
        const mime = MIME_TYPES[ext] || 'application/octet-stream';
        const stat = fs.statSync(filePath);
        res.writeHead(200, {
          'Content-Type': mime,
          'Content-Length': stat.size,
          'Cache-Control': 'no-cache',
        });
        fs.createReadStream(filePath).pipe(res);
      } catch (err) {
        res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' });
        res.end(String(err));
      }
    });
    server.on('error', reject);
    server.listen(port, '127.0.0.1', () => resolve(server));
  });
}

class CDPClient {
  constructor(wsUrl) {
    this.wsUrl = wsUrl;
    this.ws = null;
    this.nextId = 1;
    this.pending = new Map();
    this.listeners = new Map();
  }

  async connect() {
    await new Promise((resolve, reject) => {
      const ws = new WebSocket(this.wsUrl);
      this.ws = ws;
      ws.addEventListener('open', () => resolve());
      ws.addEventListener('error', (err) => reject(err));
      ws.addEventListener('message', (ev) => {
        const msg = JSON.parse(typeof ev.data === 'string' ? ev.data : ev.data.toString());
        if (msg.id) {
          const p = this.pending.get(msg.id);
          if (p) {
            this.pending.delete(msg.id);
            if (msg.error) p.reject(new Error(`CDP ${msg.error.code}: ${msg.error.message}`));
            else p.resolve(msg.result);
          }
        } else if (msg.method) {
          const set = this.listeners.get(msg.method);
          if (set) {
            for (const fn of set) {
              try { fn(msg.params); } catch (_) {}
            }
          }
        }
      });
      ws.addEventListener('close', () => {
        for (const [, p] of this.pending) p.reject(new Error('CDP WebSocket closed'));
        this.pending.clear();
      });
    });
  }

  on(method, fn) {
    if (!this.listeners.has(method)) this.listeners.set(method, new Set());
    this.listeners.get(method).add(fn);
    return () => this.listeners.get(method)?.delete(fn);
  }

  send(method, params = {}) {
    return new Promise((resolve, reject) => {
      const id = this.nextId++;
      this.pending.set(id, { resolve, reject });
      this.ws.send(JSON.stringify({ id, method, params }));
    });
  }

  async eval(expression, { awaitPromise = true, timeoutMs = 45000 } = {}) {
    const res = await Promise.race([
      this.send('Runtime.evaluate', {
        expression,
        returnByValue: true,
        awaitPromise,
        userGesture: true,
      }),
      new Promise((_, rej) => setTimeout(() => rej(new Error(`eval timed out (${timeoutMs}ms)`)), timeoutMs)),
    ]);
    if (res.exceptionDetails) {
      const desc = res.exceptionDetails.exception?.description || res.exceptionDetails.text || 'Runtime exception';
      throw new Error(`Page eval exception: ${desc}`);
    }
    return res.result?.value;
  }

  async setViewport(width, height, deviceScaleFactor = 1) {
    await this.send('Emulation.setDeviceMetricsOverride', {
      width,
      height,
      deviceScaleFactor,
      mobile: false,
    });
  }

  async screenshot(outPath, { fullPage = false } = {}) {
    if (!SAVE_SHOTS) return;
    fs.mkdirSync(path.dirname(outPath), { recursive: true });
    const params = { format: 'png' };
    if (fullPage) {
      const metrics = await this.send('Page.getLayoutMetrics');
      const contentSize = metrics.cssContentSize || metrics.contentSize;
      params.clip = {
        x: 0,
        y: 0,
        width: Math.ceil(contentSize.width),
        height: Math.min(Math.ceil(contentSize.height), 14000),
        scale: 1,
      };
      params.captureBeyondViewport = true;
    }
    const { data } = await this.send('Page.captureScreenshot', params);
    fs.writeFileSync(outPath, Buffer.from(data, 'base64'));
  }

  async waitFor(fnExpr, timeoutMs = 30000, pollMs = 200) {
    const deadline = Date.now() + timeoutMs;
    while (Date.now() < deadline) {
      const ok = await this.eval(`Boolean(${fnExpr})`);
      if (ok) return true;
      await sleep(pollMs);
    }
    return false;
  }

  async dispatchWheel(x, y, deltaY = 300) {
    await this.send('Input.dispatchMouseEvent', {
      type: 'mouseWheel',
      x,
      y,
      deltaX: 0,
      deltaY,
    });
  }

  close() {
    try { this.ws?.close(); } catch (_) {}
  }
}

async function launchChromium(debugPort, userDataDir) {
  const args = [
    '--headless=new',
    '--disable-gpu',
    '--use-gl=angle',
    '--use-angle=swiftshader-webgl',
    '--enable-unsafe-swiftshader',
    '--no-sandbox',
    '--disable-dev-shm-usage',
    '--disable-background-networking',
    '--disable-default-apps',
    '--disable-sync',
    '--metrics-recording-only',
    '--mute-audio',
    '--window-size=1920,1080',
    `--user-data-dir=${userDataDir}`,
    `--remote-debugging-port=${debugPort}`,
    'about:blank',
  ];

  const proc = spawn(CHROMIUM_BIN, args, {
    stdio: ['ignore', 'pipe', 'pipe'],
    env: { ...process.env },
  });

  let stderrBuf = '';
  proc.stderr.on('data', (d) => { stderrBuf += d.toString(); });

  const deadline = Date.now() + 20000;
  while (Date.now() < deadline) {
    try {
      const resp = await fetch(`http://127.0.0.1:${debugPort}/json/list`);
      if (resp.ok) {
        const targets = await resp.json();
        const page = targets.find((t) => t.type === 'page' && t.webSocketDebuggerUrl);
        if (page) {
          return { proc, wsUrl: page.webSocketDebuggerUrl };
        }
      }
    } catch (_) {}
    if (proc.exitCode !== null) {
      throw new Error(`Chromium exited early (${proc.exitCode}): ${stderrBuf.slice(0, 800)}`);
    }
    await sleep(150);
  }
  proc.kill('SIGKILL');
  throw new Error(`Timed out waiting for Chromium CDP on port ${debugPort}: ${stderrBuf.slice(0, 800)}`);
}

function createEventCollector(cdp, baseOrigin) {
  const state = {
    consoleErrors: [],
    pageExceptions: [],
    localHttpErrors: [],
    localFailedReqs: [],
    externalFailedReqs: [],
    requests: new Map(),
  };

  cdp.on('Network.requestWillBeSent', (p) => {
    state.requests.set(p.requestId, p.request.url);
  });

  cdp.on('Network.responseReceived', (p) => {
    const url = p.response.url;
    if (p.response.status >= 400) {
      if (url.startsWith(baseOrigin)) {
        state.localHttpErrors.push({ status: p.response.status, url });
      } else {
        state.externalFailedReqs.push({ status: p.response.status, url });
      }
    }
  });

  cdp.on('Network.loadingFailed', (p) => {
    if (p.canceled) return;
    const url = state.requests.get(p.requestId) || p.requestId;
    if (url.startsWith(baseOrigin)) {
      state.localFailedReqs.push({ errorText: p.errorText, url });
    } else {
      state.externalFailedReqs.push({ errorText: p.errorText, url });
    }
  });

  cdp.on('Runtime.exceptionThrown', (p) => {
    const desc = p.exceptionDetails?.exception?.description || p.exceptionDetails?.text || 'Unknown exception';
    state.pageExceptions.push(desc);
  });

  cdp.on('Runtime.consoleAPICalled', (p) => {
    if (p.type === 'error') {
      const text = (p.args || []).map((a) => a.value ?? a.description ?? a.type).join(' ');
      state.consoleErrors.push(text);
    }
  });

  return {
    snapshot() {
      return {
        consoleErrors: [...state.consoleErrors],
        pageExceptions: [...state.pageExceptions],
        localHttpErrors: [...state.localHttpErrors],
        localFailedReqs: [...state.localFailedReqs],
        externalFailedReqs: [...state.externalFailedReqs],
      };
    },
    clear() {
      state.consoleErrors.length = 0;
      state.pageExceptions.length = 0;
      state.localHttpErrors.length = 0;
      state.localFailedReqs.length = 0;
      state.externalFailedReqs.length = 0;
    },
  };
}

async function navigateAndWait(cdp, url) {
  let loaded = false;
  const off = cdp.on('Page.loadEventFired', () => { loaded = true; });
  await cdp.send('Page.navigate', { url });
  const deadline = Date.now() + 20000;
  while (!loaded && Date.now() < deadline) {
    await sleep(100);
  }
  off();
  await sleep(300);
}

// ---------------------------------------------------------------------------
// SUITE 1: LANDING PAGE
// ---------------------------------------------------------------------------
async function testLanding(cdp, events, baseUrl) {
  const report = {
    page: '/',
    viewports: {},
    comparisonTable: null,
    microCardsCount: 0,
    microCards: [],
    compilerReady: false,
    runTests: [],
    liveEditTest: null,
    breakItTests: [],
    errors: null,
    pass: true,
  };

  events.clear();
  await cdp.setViewport(1920, 1080);
  await navigateAndWait(cdp, `${baseUrl}/index.html`);

  // Wait for all 22 micro cards to render
  await cdp.waitFor(`document.querySelectorAll('.micro-card').length >= 22`, 20000);
  // Wait for compiler ready
  report.compilerReady = await cdp.waitFor(
    `Boolean(document.querySelector('[data-compiler-pill][data-state="ready"]'))`,
    45000
  );
  // Give micro-visual canvases time to draw frames
  await sleep(1200);

  // Check overflow at 1920x1080
  const vp1080 = await cdp.eval(`({
    innerWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    overflow: document.documentElement.scrollWidth > window.innerWidth,
    rootFontSize: getComputedStyle(document.documentElement).fontSize,
  })`);
  report.viewports['1920x1080'] = vp1080;
  await cdp.screenshot(path.join(SHOTS_DIR, 'landing-1920x1080-top.png'));

  // Check comparison table & Compiler size (LOC) row
  report.comparisonTable = await cdp.eval(`(() => {
    const tbl = document.querySelector('.matrix-table');
    if (!tbl) return { found: false };
    const headers = Array.from(tbl.querySelectorAll('thead th')).map(th => th.textContent.trim());
    const rows = Array.from(tbl.querySelectorAll('tbody tr')).map(tr =>
      Array.from(tr.querySelectorAll('td')).map(td => td.textContent.trim())
    );
    const locRow = rows.find(r => /compiler size/i.test(r[0] || ''));
    return {
      found: true,
      headers,
      rowCount: rows.length,
      locRow: locRow || null,
      locRowHasAll5: Boolean(locRow && locRow.length === 6 && locRow.slice(1).every(v => v.length > 0)),
    };
  })()`);

  // Scroll through every micro-card so IntersectionObserver triggers visuals if lazy, then check all 22 cards + canvas pixel variance
  const cardsInfo = await cdp.eval(`(async () => {
    const cards = Array.from(document.querySelectorAll('.micro-card'));
    const results = [];
    for (const card of cards) {
      card.scrollIntoView({ block: 'center', behavior: 'instant' });
      await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));
    }
    await new Promise(r => setTimeout(r, 400));

    for (const card of cards) {
      const id = card.id.replace(/^example-/, '');
      const ta = card.querySelector('textarea');
      const codeLen = ta ? ta.value.trim().length : 0;
      const canvas = card.querySelector('canvas.micro-canvas');
      let canvasOk = false;
      let uniqueColors = 0;
      let variance = 0;
      let dims = null;
      if (canvas && canvas.width > 0 && canvas.height > 0) {
        dims = { w: canvas.width, h: canvas.height, cw: Math.round(canvas.clientWidth), ch: Math.round(canvas.clientHeight) };
        try {
          const ctx = canvas.getContext('2d');
          const img = ctx.getImageData(0, 0, canvas.width, canvas.height).data;
          const colors = new Set();
          let sum = 0, sumSq = 0, count = 0;
          const step = Math.max(1, Math.floor((canvas.width * canvas.height) / 4000));
          for (let i = 0; i < img.length; i += 4 * step) {
            const lum = img[i] * 0.299 + img[i+1] * 0.587 + img[i+2] * 0.114;
            sum += lum;
            sumSq += lum * lum;
            count++;
            if (colors.size < 32) colors.add((img[i] >> 3) + ',' + (img[i+1] >> 3) + ',' + (img[i+2] >> 3) + ',' + (img[i+3] >> 4));
          }
          const mean = sum / Math.max(1, count);
          variance = Math.round((sumSq / Math.max(1, count) - mean * mean) * 100) / 100;
          uniqueColors = colors.size;
          canvasOk = variance > 1 && uniqueColors >= 3;
        } catch (e) {
          canvasOk = false;
        }
      }
      const hasBreakBtn = Array.from(card.querySelectorAll('button')).some(b => /break it/i.test(b.textContent));
      results.push({ id, codeLen, canvasOk, uniqueColors, variance, dims, hasBreakBtn });
    }
    return results;
  })()`);
  report.microCardsCount = cardsInfo.length;
  report.microCards = cardsInfo;

  // Capture a mid-page screenshot showing micro-example cards + comparison table
  await cdp.eval(`document.querySelector('#example-01_linear_resource')?.scrollIntoView({ block: 'start', behavior: 'instant' })`);
  await sleep(250);
  await cdp.screenshot(path.join(SHOTS_DIR, 'landing-1920x1080-micro.png'));

  await cdp.eval(`document.querySelector('#compare')?.scrollIntoView({ block: 'start', behavior: 'instant' })`);
  await sleep(250);
  await cdp.screenshot(path.join(SHOTS_DIR, 'landing-1920x1080-compare.png'));

  // Test clicking "Run" on 5 micro-examples: #1 linear, #8 effects, #12 spread, #15 GPU, #20 crypto
  const runIds = [
    '01_linear_resource',
    '08_swap_handler',
    '12_spread_tuples',
    '15_gpu_kernel_saxpy',
    '20_pure_crypto_sha256',
  ];
  for (const id of runIds) {
    const res = await cdp.eval(`(async () => {
      const card = document.getElementById('example-${id}');
      if (!card) return { id: '${id}', found: false };
      card.scrollIntoView({ block: 'center', behavior: 'instant' });
      const runBtn = Array.from(card.querySelectorAll('.micro-card-actions button')).find(b => b.textContent.trim() === 'Run');
      if (!runBtn) return { id: '${id}', found: true, runBtnFound: false };
      const statusEl = card.querySelector('.pane-status');
      runBtn.click();
      const deadline = Date.now() + 25000;
      while (Date.now() < deadline) {
        const st = statusEl?.textContent?.trim() || '';
        const cls = statusEl?.className || '';
        if (!runBtn.disabled && st && !/compiling|running/i.test(st)) {
          break;
        }
        await new Promise(r => setTimeout(r, 150));
      }
      const outText = card.querySelector('.output-body')?.textContent?.trim() || '';
      const status = statusEl?.textContent?.trim() || '';
      const statusCls = statusEl?.className || '';
      const failed = /wasm compilation failed|compilation failed|error\\[/i.test(outText) || /\\berr\\b/.test(statusCls);
      return {
        id: '${id}',
        found: true,
        status,
        statusCls,
        outputSnippet: outText.slice(0, 220),
        ok: outText.length > 0 && !failed,
      };
    })()`);
    report.runTests.push(res);
  }

  // Test LIVE CODE EDIT + RE-RUN on card #1 (01_linear_resource)
  report.liveEditTest = await cdp.eval(`(async () => {
    const card = document.getElementById('example-01_linear_resource');
    if (!card) return { ok: false, reason: 'card not found' };
    card.scrollIntoView({ block: 'center', behavior: 'instant' });
    const ta = card.querySelector('textarea');
    const runBtn = Array.from(card.querySelectorAll('.micro-card-actions button')).find(b => b.textContent.trim() === 'Run');
    const resetBtn = Array.from(card.querySelectorAll('.micro-card-actions button')).find(b => b.textContent.trim() === 'Reset');
    const statusEl = card.querySelector('.pane-status');
    const orig = ta.value;
    // Inject a visible marker into a printed string or add a say() line before final brace of main
    let edited = orig;
    if (orig.includes('say(')) {
      edited = orig.replace('say(', 'say("QA_LIVE_EDIT_OK"); say(');
    } else {
      const idx = orig.lastIndexOf('}');
      edited = orig.slice(0, idx) + '\\n    say("QA_LIVE_EDIT_OK");\\n' + orig.slice(idx);
    }
    ta.value = edited;
    ta.dispatchEvent(new Event('input', { bubbles: true }));
    runBtn.click();
    const deadline = Date.now() + 25000;
    while (Date.now() < deadline) {
      const st = statusEl?.textContent?.trim() || '';
      if (!runBtn.disabled && st && !/compiling|running|modified/i.test(st)) break;
      await new Promise(r => setTimeout(r, 150));
    }
    const outText = card.querySelector('.output-body')?.textContent?.trim() || '';
    const status = statusEl?.textContent?.trim() || '';
    const ok = outText.includes('QA_LIVE_EDIT_OK');
    // Restore via Reset button
    if (resetBtn) resetBtn.click();
    await new Promise(r => setTimeout(r, 150));
    return { ok, status, outputSnippet: outText.slice(0, 220) };
  })()`);

  // Test "Break it" on 3 cards (#1, #2, #7)
  const breakIds = ['01_linear_resource', '02_library_if_else', '07_pure_vs_effects'];
  for (const id of breakIds) {
    const res = await cdp.eval(`(async () => {
      const card = document.getElementById('example-${id}');
      if (!card) return { id: '${id}', ok: false, reason: 'not found' };
      card.scrollIntoView({ block: 'center', behavior: 'instant' });
      const breakBtn = Array.from(card.querySelectorAll('.micro-card-actions button')).find(b => /break it/i.test(b.textContent));
      if (!breakBtn) return { id: '${id}', ok: false, reason: 'no break btn' };
      const statusEl = card.querySelector('.pane-status');
      breakBtn.click();
      const deadline = Date.now() + 25000;
      while (Date.now() < deadline) {
        const outText = card.querySelector('.output-body')?.textContent?.trim() || '';
        const st = statusEl?.textContent?.trim() || '';
        if (outText.length > 0 && !/checking|compiling/i.test(st)) break;
        await new Promise(r => setTimeout(r, 150));
      }
      await new Promise(r => setTimeout(r, 250));
      const outHtml = card.querySelector('.output-body')?.innerHTML || '';
      const outText = card.querySelector('.output-body')?.textContent?.trim() || '';
      const hasAriadne = /ariadne/i.test(outHtml) || /error\\[e\\d+\\]|error:/i.test(outText);
      return {
        id: '${id}',
        ok: hasAriadne,
        status: statusEl?.textContent?.trim() || '',
        snippet: outText.slice(0, 220),
      };
    })()`);
    report.breakItTests.push(res);
  }

  // Screenshot a Break It Ariadne diagnostic
  await cdp.eval(`document.getElementById('example-01_linear_resource')?.scrollIntoView({ block: 'center', behavior: 'instant' })`);
  await sleep(200);
  await cdp.screenshot(path.join(SHOTS_DIR, 'landing-1920x1080-breakit.png'));

  // Test 4K viewport (3840x1900)
  await cdp.setViewport(3840, 1900);
  await cdp.eval(`window.scrollTo(0, 0)`);
  await sleep(400);
  const vp4k = await cdp.eval(`({
    innerWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    overflow: document.documentElement.scrollWidth > window.innerWidth,
    rootFontSize: getComputedStyle(document.documentElement).fontSize,
  })`);
  report.viewports['3840x1900'] = vp4k;
  await cdp.screenshot(path.join(SHOTS_DIR, 'landing-3840x1900-top.png'));

  await cdp.eval(`document.querySelector('#example-01_linear_resource')?.scrollIntoView({ block: 'start', behavior: 'instant' })`);
  await sleep(300);
  await cdp.screenshot(path.join(SHOTS_DIR, 'landing-3840x1900-micro.png'));

  report.errors = events.snapshot();

  // Compute pass
  const badCards = report.microCards.filter((c) => c.codeLen === 0 || !c.canvasOk);
  const badRuns = report.runTests.filter((r) => !r.ok);
  const badBreaks = report.breakItTests.filter((b) => !b.ok);
  if (
    report.errors.consoleErrors.length > 0 ||
    report.errors.pageExceptions.length > 0 ||
    report.errors.localHttpErrors.length > 0 ||
    report.errors.localFailedReqs.length > 0 ||
    vp1080.overflow ||
    vp4k.overflow ||
    !report.comparisonTable?.locRowHasAll5 ||
    report.microCardsCount !== 22 ||
    badCards.length > 0 ||
    !report.compilerReady ||
    badRuns.length > 0 ||
    !report.liveEditTest?.ok ||
    badBreaks.length > 0
  ) {
    report.pass = false;
  }

  return report;
}

// ---------------------------------------------------------------------------
// SUITE 2: EXAMPLES GALLERY
// ---------------------------------------------------------------------------
async function testExamples(cdp, events, baseUrl) {
  const report = {
    page: '/examples/',
    viewports: {},
    compilerReady: false,
    demosCount: 0,
    demos: [],
    errors: null,
    pass: true,
  };

  events.clear();
  await cdp.setViewport(1920, 1080);
  await navigateAndWait(cdp, `${baseUrl}/examples/index.html`);

  await cdp.waitFor(`document.querySelectorAll('.demo-item').length >= 20`, 20000);
  report.compilerReady = await cdp.waitFor(
    `Boolean(document.querySelector('[data-compiler-pill][data-state="ready"]'))`,
    45000
  );
  await sleep(600);

  report.demosCount = await cdp.eval(`document.querySelectorAll('.demo-item').length`);

  report.viewports['1920x1080'] = await cdp.eval(`({
    innerWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    overflow: document.documentElement.scrollWidth > window.innerWidth,
    rootFontSize: getComputedStyle(document.documentElement).fontSize,
  })`);

  for (const demoId of ALL_20_DEMOS) {
    const beforeErrs = {
      c: events.snapshot().consoleErrors.length,
      e: events.snapshot().pageExceptions.length,
      h: events.snapshot().localHttpErrors.length,
      f: events.snapshot().localFailedReqs.length,
    };

    // Click sidebar item for demoId
    const clicked = await cdp.eval(`(() => {
      const btn = document.querySelector('.demo-item[data-demo-id="${demoId}"]');
      if (!btn) return false;
      btn.scrollIntoView({ block: 'nearest', behavior: 'instant' });
      btn.click();
      return true;
    })()`);

    if (!clicked) {
      report.demos.push({ id: demoId, ok: false, reason: 'sidebar item not found' });
      continue;
    }

    // Wait for source to populate & stage to mount and render frames
    await cdp.waitFor(`document.querySelector('#drawer-editor-mount textarea')?.value?.length > 40`, 15000);
    await sleep(1100);

    // Inspect stage visual (canvas or rich DOM), source length, scrollability
    const stageCheck = await cdp.eval(`(async () => {
      const stage = document.getElementById('stage-container');
      const title = document.getElementById('stage-demo-title')?.textContent?.trim() || '';
      const hasMountError = Boolean(stage.querySelector('.stage-empty'));
      const canvases = Array.from(stage.querySelectorAll('canvas'));
      let canvasStats = [];
      let anyCanvasNonBlank = false;
      for (const c of canvases) {
        const rect = c.getBoundingClientRect();
        let nonBlank = false;
        let variance = 0;
        let uniqueColors = 0;
        let mode = 'unknown';
        if (c.width > 0 && c.height > 0) {
          // Try 2D context first
          try {
            const ctx2d = c.getContext('2d');
            if (ctx2d) {
              mode = '2d';
              const data = ctx2d.getImageData(0, 0, c.width, c.height).data;
              const colors = new Set();
              let sum = 0, sumSq = 0, cnt = 0;
              const step = Math.max(1, Math.floor((c.width * c.height) / 5000));
              for (let i = 0; i < data.length; i += 4 * step) {
                const lum = data[i]*0.299 + data[i+1]*0.587 + data[i+2]*0.114;
                sum += lum; sumSq += lum * lum; cnt++;
                if (colors.size < 32) colors.add((data[i]>>3)+','+(data[i+1]>>3)+','+(data[i+2]>>3)+','+(data[i+3]>>4));
              }
              const mean = sum / Math.max(1, cnt);
              variance = Math.round((sumSq / Math.max(1, cnt) - mean * mean) * 100) / 100;
              uniqueColors = colors.size;
              nonBlank = variance > 0.5 && uniqueColors >= 2;
            }
          } catch (_) {}

          if (mode === 'unknown') {
            // Possibly WebGL / WebGPU canvas — draw onto offscreen 2D canvas to read pixels
            try {
              const tmp = document.createElement('canvas');
              tmp.width = Math.min(c.width, 256);
              tmp.height = Math.min(c.height, 144);
              const tctx = tmp.getContext('2d');
              tctx.drawImage(c, 0, 0, tmp.width, tmp.height);
              const data = tctx.getImageData(0, 0, tmp.width, tmp.height).data;
              const colors = new Set();
              let sum = 0, sumSq = 0, cnt = 0;
              for (let i = 0; i < data.length; i += 4) {
                const lum = data[i]*0.299 + data[i+1]*0.587 + data[i+2]*0.114;
                sum += lum; sumSq += lum * lum; cnt++;
                if (colors.size < 32) colors.add((data[i]>>3)+','+(data[i+1]>>3)+','+(data[i+2]>>3)+','+(data[i+3]>>4));
              }
              const mean = sum / Math.max(1, cnt);
              variance = Math.round((sumSq / Math.max(1, cnt) - mean * mean) * 100) / 100;
              uniqueColors = colors.size;
              mode = 'webgl/gpu';
              nonBlank = variance > 0.5 && uniqueColors >= 2;
            } catch (_) {}
          }
        }
        if (nonBlank) anyCanvasNonBlank = true;
        canvasStats.push({ w: c.width, h: c.height, rw: Math.round(rect.width), rh: Math.round(rect.height), mode, variance, uniqueColors, nonBlank });
      }
      const domTextLen = (stage.innerText || '').trim().length;
      const domRect = stage.getBoundingClientRect();
      const stageNonBlank = !hasMountError && (anyCanvasNonBlank || (domTextLen > 20 && domRect.height > 100));
      return { title, hasMountError, canvasStats, anyCanvasNonBlank, domTextLen, stageH: Math.round(domRect.height), stageNonBlank };
    })()`);

    // Interact with controls (buttons, selects, range inputs) in #stage-controls & inside #stage-container (safely)
    const controlsCheck = await cdp.eval(`(async () => {
      const bar = document.getElementById('stage-controls');
      const stage = document.getElementById('stage-container');
      let interacted = 0;
      const buttons = Array.from(bar.querySelectorAll('button:not(:disabled)')).slice(0, 3);
      for (const b of buttons) {
        if (/download|export|fullscreen/i.test(b.textContent || '')) continue;
        b.click();
        interacted++;
        await new Promise(r => setTimeout(r, 80));
      }
      const selects = Array.from(bar.querySelectorAll('select:not(:disabled)')).slice(0, 2);
      for (const s of selects) {
        if (s.options.length > 1) {
          s.selectedIndex = (s.selectedIndex + 1) % s.options.length;
          s.dispatchEvent(new Event('change', { bubbles: true }));
          interacted++;
          await new Promise(r => setTimeout(r, 80));
        }
      }
      const ranges = Array.from(bar.querySelectorAll('input[type="range"]:not(:disabled)')).slice(0, 2);
      for (const r of ranges) {
        const min = parseFloat(r.min || '0');
        const max = parseFloat(r.max || '100');
        r.value = String((min + max) / 2);
        r.dispatchEvent(new Event('input', { bubbles: true }));
        r.dispatchEvent(new Event('change', { bubbles: true }));
        interacted++;
        await new Promise(r => setTimeout(r, 60));
      }
      // If no controls in bar, try safe buttons inside stage-container
      if (interacted === 0) {
        const innerBtns = Array.from(stage.querySelectorAll('button:not(:disabled)')).slice(0, 2);
        for (const b of innerBtns) {
          if (/download|export|fullscreen/i.test(b.textContent || '')) continue;
          b.click();
          interacted++;
          await new Promise(r => setTimeout(r, 80));
        }
      }
      return {
        barButtons: bar.querySelectorAll('button').length,
        barInputs: bar.querySelectorAll('input,select').length,
        interacted,
      };
    })()`);

    // Screenshot key demos (or any failing demo) before scrolling down to source panel
    if (KEY_DEMO_SHOTS.has(demoId) || !stageCheck.stageNonBlank) {
      await cdp.eval(`window.scrollTo(0, 0)`);
      await sleep(250);
      await cdp.screenshot(path.join(SHOTS_DIR, `demo-${demoId}-1920x1080.png`));
    }

    // Test scrolling the Source code pane (.source-editor-mount > .gl-editor)
    await cdp.eval(`document.querySelector('[data-drawer-tab="source"]')?.click()`);
    await sleep(120);
    await cdp.eval(`document.getElementById('source-panel')?.scrollIntoView({ block: 'start', behavior: 'instant' })`);
    await sleep(150);

    const scrollMeta = await cdp.eval(`(() => {
      const ed = document.querySelector('#drawer-editor-mount > .gl-editor');
      const ta = ed?.querySelector('textarea');
      if (!ed) return { found: false };
      ed.scrollTop = 0;
      const sh = ed.scrollHeight;
      const ch = ed.clientHeight;
      const lines = (ta?.value || '').split('\\n').length;
      ed.scrollTop = 300;
      const afterProp = ed.scrollTop;
      ed.scrollTop = 0;
      const rect = ed.getBoundingClientRect();
      return { found: true, scrollHeight: sh, clientHeight: ch, lines, afterProp, cx: Math.round(rect.left + rect.width / 2), cy: Math.round(rect.top + rect.height / 2) };
    })()`);

    let afterWheel = 0;
    if (scrollMeta.found && scrollMeta.scrollHeight > scrollMeta.clientHeight) {
      await cdp.dispatchWheel(scrollMeta.cx, scrollMeta.cy, 300);
      await sleep(200);
      afterWheel = await cdp.eval(`document.querySelector('#drawer-editor-mount > .gl-editor')?.scrollTop || 0`);
    }

    const scrollOk =
      scrollMeta.found &&
      (scrollMeta.scrollHeight <= scrollMeta.clientHeight
        ? scrollMeta.lines < 25 // short demo doesn't need scroll
        : scrollMeta.afterProp > 0 && afterWheel > 0);

    // Check compiler tabs on representative demos (Console on all, WGSL/PTX on shader/gpu demos, SSA on a couple)
    const tabChecks = {};
    // Always click Console tab
    await cdp.eval(`document.querySelector('[data-drawer-tab="console"]')?.click()`);
    await sleep(120);
    tabChecks.console = await cdp.eval(`({
      active: document.getElementById('pane-console')?.classList.contains('active'),
      len: (document.getElementById('stage-console')?.textContent || '').length,
    })`);

    if (['raymarch_sdf', 'gaussian_splat', 'path_tracer', 'boids_galaxy', 'falling_sand', 'verlet_cloth'].includes(demoId)) {
      for (const tab of ['wgsl', 'ptx']) {
        await cdp.eval(`document.querySelector('[data-drawer-tab="${tab}"]')?.click()`);
        await sleep(200);
        await cdp.waitFor(`!(document.getElementById('drawer-status')?.textContent || '').includes('Compiling')`, 20000);
        await sleep(150);
        tabChecks[tab] = await cdp.eval(`(() => {
          const box = document.getElementById('drawer-output');
          const txt = (box?.textContent || '').trim();
          const st = document.getElementById('drawer-status')?.textContent?.trim() || '';
          const stCls = document.getElementById('drawer-status')?.className || '';
          const sh = box?.scrollHeight || 0;
          const ch = box?.clientHeight || 0;
          let scrolled = false;
          if (sh > ch && box) {
            box.scrollTop = 200;
            scrolled = box.scrollTop > 0;
            box.scrollTop = 0;
          }
          const expectOk = '${tab}' === 'wgsl'
            ? (/@compute|fn\\s+\\w+/.test(txt) && !/\\berr\\b/.test(stCls))
            : (/\\.version|\\.entry/.test(txt) && !/\\berr\\b/.test(stCls));
          return {
            len: txt.length,
            status: st,
            scrollable: sh > ch ? scrolled : true,
            ok: expectOk && (sh > ch ? scrolled : true),
            snippet: txt.slice(0, 120),
          };
        })()`);
      }
    }

    // Return to Source tab for next demo
    await cdp.eval(`document.querySelector('[data-drawer-tab="source"]')?.click()`);

    const snap = events.snapshot();
    const demoErrs = {
      consoleErrors: snap.consoleErrors.slice(beforeErrs.c),
      pageExceptions: snap.pageExceptions.slice(beforeErrs.e),
      localHttpErrors: snap.localHttpErrors.slice(beforeErrs.h),
      localFailedReqs: snap.localFailedReqs.slice(beforeErrs.f),
    };

    const tabsOk = Object.entries(tabChecks)
      .filter(([k]) => k !== 'console')
      .every(([, v]) => v && v.ok);

    const ok =
      stageCheck.stageNonBlank &&
      scrollOk &&
      tabsOk &&
      demoErrs.consoleErrors.length === 0 &&
      demoErrs.pageExceptions.length === 0 &&
      demoErrs.localHttpErrors.length === 0 &&
      demoErrs.localFailedReqs.length === 0;

    report.demos.push({
      id: demoId,
      ok,
      stageCheck,
      controlsCheck,
      scroll: { ...scrollMeta, afterWheel, scrollOk },
      tabChecks,
      demoErrs,
    });
  }

  // Test 4K viewport on /examples/ (with raymarch_sdf)
  await cdp.setViewport(3840, 1900);
  await cdp.eval(`document.querySelector('.demo-item[data-demo-id="raymarch_sdf"]')?.click()`);
  await sleep(900);
  await cdp.eval(`window.scrollTo(0, 0)`);
  await sleep(250);
  report.viewports['3840x1900'] = await cdp.eval(`({
    innerWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    overflow: document.documentElement.scrollWidth > window.innerWidth,
    rootFontSize: getComputedStyle(document.documentElement).fontSize,
  })`);
  await cdp.screenshot(path.join(SHOTS_DIR, 'examples-3840x1900-raymarch.png'));

  report.errors = events.snapshot();
  if (
    report.demosCount < 20 ||
    report.demos.some((d) => !d.ok) ||
    report.viewports['1920x1080']?.overflow ||
    report.viewports['3840x1900']?.overflow
  ) {
    report.pass = false;
  }

  return report;
}

// ---------------------------------------------------------------------------
// SUITE 3: PLAYGROUND
// ---------------------------------------------------------------------------
async function testPlayground(cdp, events, baseUrl) {
  const report = {
    page: '/playground/',
    viewports: {},
    compilerReady: false,
    presets: [],
    gpuKernelTargets: [],
    compareTest: null,
    scrollTest: null,
    linearLeakTest: null,
    errors: null,
    pass: true,
  };

  events.clear();
  await cdp.setViewport(1920, 1080);
  await navigateAndWait(cdp, `${baseUrl}/playground/index.html`);

  report.compilerReady = await cdp.waitFor(
    `Boolean(document.querySelector('[data-compiler-pill][data-state="ready"]'))`,
    45000
  );
  await sleep(500);

  report.viewports['1920x1080'] = await cdp.eval(`({
    innerWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    overflow: document.documentElement.scrollWidth > window.innerWidth,
    rootFontSize: getComputedStyle(document.documentElement).fontSize,
  })`);

  // Helper to run active target and wait cleanly for runBtn to finish
  async function waitPgDone() {
    await sleep(100);
    await cdp.waitFor(
      `!document.getElementById('pg-run-btn')?.disabled && !/compiling|running/i.test(document.getElementById('pg-status')?.textContent || '')`,
      45000,
      150
    );
    await sleep(100);
  }

  // Test ALL 5 presets on WASM run with exact expected stdout checks
  const PRESET_EXPECTED = {
    'linear-tx': 'committed tx #101',
    'effects': '[PROD] t=1700000000',
    'library-control-flow': 'result: connected',
    'gpu-kernel': 'Switch target tabs above',
    'comptime-spread': '%0 = add i64 %1, %2',
  };
  for (const presetId of ALL_5_PRESETS) {
    await cdp.eval(`(() => {
      const sel = document.getElementById('preset-select');
      sel.value = '${presetId}';
      sel.dispatchEvent(new Event('change', { bubbles: true }));
    })()`);
    // Select wasm target explicitly (will supersede defaultTarget run via runSeq!)
    await cdp.eval(`(() => {
      const btn = document.querySelector('[data-pg-target="wasm"]');
      if (btn) btn.click();
    })()`);
    await waitPgDone();

    const expected = PRESET_EXPECTED[presetId];
    const res = await cdp.eval(`(() => {
      const out = (document.getElementById('pg-output-wrap')?.textContent || '').trim();
      const status = (document.getElementById('pg-status')?.textContent || '').trim();
      const statusCls = document.getElementById('pg-status')?.className || '';
      const failed = /wasm compilation failed|compilation failed|runtime error|error\\[e/i.test(out) || /\\berr\\b/.test(statusCls);
      const matched = out.includes(${JSON.stringify(expected)});
      return {
        preset: '${presetId}',
        status,
        statusCls,
        len: out.length,
        matched,
        snippet: out.slice(0, 220),
        ok: out.length > 0 && !failed && matched,
      };
    })()`);
    report.presets.push(res);
  }

  await cdp.screenshot(path.join(SHOTS_DIR, 'playground-1920x1080-run.png'));

  // Test ALL 10 target tabs on gpu-kernel with target-specific content validation
  await cdp.eval(`(() => {
    const sel = document.getElementById('preset-select');
    sel.value = 'gpu-kernel';
    sel.dispatchEvent(new Event('change', { bubbles: true }));
  })()`);
  await waitPgDone();

  const TARGET_PATTERNS = {
    'wasm': 'Switch target tabs above',
    'diagnostics': '0 errors',
    'wgsl': '@compute',
    'ptx-sm86': '.target sm_86',
    'ptx-sm120a': '.target sm_120',
    'spirv': 'SPIR-V',
    'ssa': 'fn @',
    'core': 'core 1',
    'c99': 'main(',
    'gpu-inspect': 'GPU Inspect',
  };

  for (const target of ALL_10_TARGETS) {
    await cdp.eval(`(() => {
      const btn = document.querySelector('[data-pg-target="${target}"]');
      if (btn) btn.click();
    })()`);
    await waitPgDone();

    const needle = TARGET_PATTERNS[target] || '';
    const res = await cdp.eval(`(() => {
      const out = (document.getElementById('pg-output-wrap')?.textContent || '').trim();
      const status = (document.getElementById('pg-status')?.textContent || '').trim();
      const statusCls = document.getElementById('pg-status')?.className || '';
      const failed = /compilation failed|wasm compilation failed|not available|exception/i.test(out) || /\\berr\\b/.test(statusCls);
      const matched = !${JSON.stringify(needle)} || out.includes(${JSON.stringify(needle)});
      return {
        target: '${target}',
        status,
        statusCls,
        len: out.length,
        matched,
        snippet: out.slice(0, 180),
        ok: out.length > 0 && !failed && matched,
      };
    })()`);
    report.gpuKernelTargets.push(res);

    if (target === 'wgsl' || target === 'gpu-inspect') {
      await cdp.screenshot(path.join(SHOTS_DIR, `playground-1920x1080-${target}.png`));
    }
  }

  // Test scrolling on Editor & Output panes (PTX or SSA is typically long)
  await cdp.eval(`document.querySelector('[data-pg-target="ptx-sm86"]')?.click()`);
  await waitPgDone();
  // Put long content or test existing scrolling
  const scrollBefore = await cdp.eval(`(() => {
    const ed = document.querySelector('#pg-editor-mount > .gl-editor');
    const out = document.getElementById('pg-output-wrap');
    // Also check with longer code if needed by loading effects preset (43 lines)
    return {
      edSh: ed?.scrollHeight || 0,
      edCh: ed?.clientHeight || 0,
      outSh: out?.scrollHeight || 0,
      outCh: out?.clientHeight || 0,
    };
  })()`);

  // Temporarily add 40 comment lines to editor to guarantee editor overflow, test scrollTop + wheel
  report.scrollTest = await cdp.eval(`(() => {
    const ed = document.querySelector('#pg-editor-mount > .gl-editor');
    const ta = ed?.querySelector('textarea');
    const out = document.getElementById('pg-output-wrap');
    const saved = ta?.value || '';
    if (ta) {
      ta.value = saved + '\\n' + Array.from({ length: 60 }, (_, i) => '// scroll test line ' + i).join('\\n');
      ta.dispatchEvent(new Event('input', { bubbles: true }));
    }
    const edSh = ed?.scrollHeight || 0;
    const edCh = ed?.clientHeight || 0;
    let edScrolled = false;
    if (ed && edSh > edCh) {
      ed.scrollTop = 250;
      edScrolled = ed.scrollTop > 0;
      ed.scrollTop = 0;
    }
    const outSh = out?.scrollHeight || 0;
    const outCh = out?.clientHeight || 0;
    let outScrolled = true;
    if (out && outSh > outCh) {
      out.scrollTop = 250;
      outScrolled = out.scrollTop > 0;
      out.scrollTop = 0;
    }
    if (ta) {
      ta.value = saved;
      ta.dispatchEvent(new Event('input', { bubbles: true }));
    }
    return { edSh, edCh, edScrolled, outSh, outCh, outScrolled, ok: edScrolled && outScrolled };
  })()`);

  // Test Compare panel: open, click through all compare tabs, click Load into Editor, close
  report.compareTest = await cdp.eval(`(async () => {
    const openBtn = document.getElementById('pg-compare-btn');
    const panel = document.getElementById('compare-panel');
    openBtn.click();
    await new Promise(r => setTimeout(r, 150));
    const opened = panel.classList.contains('open') || getComputedStyle(panel).display !== 'none';
    const tabs = Array.from(document.querySelectorAll('#compare-tabs button'));
    const tabResults = [];
    for (const t of tabs) {
      t.click();
      await new Promise(r => setTimeout(r, 80));
      tabResults.push({
        label: t.textContent.trim(),
        glLen: (document.getElementById('compare-glorious-code')?.textContent || '').trim().length,
        otherLen: (document.getElementById('compare-other-code')?.textContent || '').trim().length,
      });
    }
    // Click Load into Editor
    const loadBtn = document.getElementById('compare-load-btn');
    const expectedCode = (document.getElementById('compare-glorious-code')?.textContent || '').trim().slice(0, 30);
    loadBtn.click();
    await new Promise(r => setTimeout(r, 150));
    const editorVal = (document.querySelector('#pg-editor-mount textarea')?.value || '').trim();
    const loadedOk = editorVal.length > 20 && editorVal.includes(expectedCode.slice(0, 15));
    const closeBtn = document.getElementById('compare-close-btn');
    if (closeBtn && panel.classList.contains('open')) closeBtn.click();
    return {
      opened,
      tabCount: tabs.length,
      tabResults,
      loadedOk,
      ok: opened && tabs.length >= 2 && tabResults.every(r => r.glLen > 20 && r.otherLen > 20) && loadedOk,
    };
  })()`);

  // Deliberate linear leak -> verify Ariadne Error[E0302]
  await cdp.eval(`(() => {
    const ta = document.querySelector('#pg-editor-mount textarea');
    ta.value = [
      'struct TxToken { id: i64 }',
      'impl Use<[1, 1]> for TxToken {}',
      'fn main() / {Console} {',
      '    let tx = TxToken { id: 99 };',
      '    say("forgot to consume tx")',
      '}',
    ].join('\\n');
    ta.dispatchEvent(new Event('input', { bubbles: true }));
    document.querySelector('[data-pg-target="diagnostics"]')?.click();
  })()`);
  await waitPgDone();
  report.linearLeakTest = await cdp.eval(`(() => {
    const wrap = document.getElementById('pg-output-wrap');
    const html = wrap?.innerHTML || '';
    const txt = (wrap?.textContent || '').trim();
    const hasE0302 = /E0302|E0301|linear/i.test(txt);
    const hasAriadne = /ariadne/i.test(html);
    return { ok: hasE0302 && hasAriadne, hasE0302, hasAriadne, snippet: txt.slice(0, 260) };
  })()`);
  await cdp.screenshot(path.join(SHOTS_DIR, 'playground-1920x1080-ariadne.png'));

  // 4K viewport test
  await cdp.setViewport(3840, 1900);
  await cdp.eval(`(() => {
    const sel = document.getElementById('preset-select');
    sel.value = 'gpu-kernel';
    sel.dispatchEvent(new Event('change', { bubbles: true }));
    document.querySelector('[data-pg-target="wgsl"]')?.click();
  })()`);
  await waitPgDone();
  report.viewports['3840x1900'] = await cdp.eval(`({
    innerWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    overflow: document.documentElement.scrollWidth > window.innerWidth,
    rootFontSize: getComputedStyle(document.documentElement).fontSize,
  })`);
  await cdp.screenshot(path.join(SHOTS_DIR, 'playground-3840x1900-wgsl.png'));

  report.errors = events.snapshot();
  if (
    !report.compilerReady ||
    report.presets.some((p) => !p.ok) ||
    report.gpuKernelTargets.some((t) => !t.ok) ||
    !report.compareTest?.ok ||
    !report.scrollTest?.ok ||
    !report.linearLeakTest?.ok ||
    report.viewports['1920x1080']?.overflow ||
    report.viewports['3840x1900']?.overflow ||
    report.errors.consoleErrors.length > 0 ||
    report.errors.pageExceptions.length > 0 ||
    report.errors.localHttpErrors.length > 0 ||
    report.errors.localFailedReqs.length > 0
  ) {
    report.pass = false;
  }

  return report;
}

// ---------------------------------------------------------------------------
// SUITE 4: BOOK
// ---------------------------------------------------------------------------
async function testBook(cdp, events, baseUrl) {
  const report = {
    page: '/book/index.html',
    viewports: {},
    chaptersTested: [],
    errors: null,
    pass: true,
  };

  events.clear();
  await cdp.setViewport(1920, 1080);
  await navigateAndWait(cdp, `${baseUrl}/book/index.html`);
  await sleep(400);

  report.viewports['1920x1080'] = await cdp.eval(`({
    innerWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    overflow: document.documentElement.scrollWidth > window.innerWidth,
    title: document.title,
    h1: document.querySelector('main h1')?.textContent?.trim() || '',
    fontSize: getComputedStyle(document.querySelector('main') || document.body).fontSize,
  })`);
  await cdp.screenshot(path.join(SHOTS_DIR, 'book-1920x1080-home.png'));

  // Collect sidebar chapter links (works with mdBook 0.4 sidebar or iframe toc)
  const chapterHrefs = await cdp.eval(`(() => {
    const links = Array.from(document.querySelectorAll('#sidebar a[href], .sidebar a[href], nav.sidebar a[href]'))
      .map(a => ({ text: a.textContent.trim(), href: a.href }))
      .filter(l => l.href && l.href.endsWith('.html') && !l.href.includes('print.html'));
    const seen = new Set();
    const out = [];
    for (const l of links) {
      if (!seen.has(l.href)) { seen.add(l.href); out.push(l); }
    }
    return out.slice(0, 6);
  })()`);

  for (const ch of chapterHrefs) {
    await navigateAndWait(cdp, ch.href);
    await sleep(250);
    const info = await cdp.eval(`({
      url: location.pathname,
      h1: document.querySelector('main h1, .content h1')?.textContent?.trim() || '',
      textLen: (document.querySelector('main, .content')?.innerText || '').trim().length,
      overflow: document.documentElement.scrollWidth > window.innerWidth,
    })`);
    report.chaptersTested.push({ label: ch.text, ...info, ok: info.textLen > 100 && !info.overflow });
  }

  // Screenshot a real chapter at 1920x1080 and 3840x1900
  if (chapterHrefs.length >= 2) {
    await navigateAndWait(cdp, chapterHrefs[1].href);
    await sleep(300);
    await cdp.screenshot(path.join(SHOTS_DIR, 'book-1920x1080-chapter.png'));
    await cdp.setViewport(3840, 1900);
    await sleep(300);
    report.viewports['3840x1900'] = await cdp.eval(`({
      innerWidth: window.innerWidth,
      scrollWidth: document.documentElement.scrollWidth,
      overflow: document.documentElement.scrollWidth > window.innerWidth,
      fontSize: getComputedStyle(document.querySelector('main') || document.body).fontSize,
    })`);
    await cdp.screenshot(path.join(SHOTS_DIR, 'book-3840x1900-chapter.png'));
  }

  report.errors = events.snapshot();
  if (
    report.chaptersTested.length < 3 ||
    report.chaptersTested.some((c) => !c.ok) ||
    report.viewports['1920x1080']?.overflow ||
    report.viewports['3840x1900']?.overflow ||
    report.errors.consoleErrors.length > 0 ||
    report.errors.pageExceptions.length > 0 ||
    report.errors.localHttpErrors.length > 0 ||
    report.errors.localFailedReqs.length > 0
  ) {
    report.pass = false;
  }

  return report;
}

// ---------------------------------------------------------------------------
// MAIN
// ---------------------------------------------------------------------------
async function main() {
  const only = (process.env.SITE_QA_ONLY || '').split(',').map((s) => s.trim()).filter(Boolean);
  const runAll = only.length === 0;

  let server = null;
  let chromeProc = null;
  let cdp = null;
  let userDataDir = null;
  let tempBookDir = null;

  const cleanup = () => {
    try { cdp?.close(); } catch (_) {}
    try { server?.close(); } catch (_) {}
    if (chromeProc && chromeProc.exitCode === null) {
      try { chromeProc.kill('SIGTERM'); } catch (_) {}
      setTimeout(() => {
        try { if (chromeProc.exitCode === null) chromeProc.kill('SIGKILL'); } catch (_) {}
      }, 1500).unref();
    }
    if (userDataDir) {
      try { fs.rmSync(userDataDir, { recursive: true, force: true }); } catch (_) {}
    }
    if (tempBookDir) {
      try { fs.rmSync(tempBookDir, { recursive: true, force: true }); } catch (_) {}
    }
  };

  process.on('SIGINT', () => { cleanup(); process.exit(130); });
  process.on('SIGTERM', () => { cleanup(); process.exit(143); });
  process.on('exit', cleanup);

  try {
    const { bookDir, tempDir } = ensureBookBuilt();
    tempBookDir = tempDir;

    const httpPort = await getFreePort();
    const debugPort = await getFreePort();
    userDataDir = fs.mkdtempSync(path.join(os.tmpdir(), 'site-qa-chrome-'));

    server = await startStaticServer(httpPort, bookDir);
    const baseUrl = `http://127.0.0.1:${httpPort}`;

    const launched = await launchChromium(debugPort, userDataDir);
    chromeProc = launched.proc;

    cdp = new CDPClient(launched.wsUrl);
    await cdp.connect();
    await cdp.send('Page.enable');
    await cdp.send('Runtime.enable');
    await cdp.send('Network.enable');

    const events = createEventCollector(cdp, baseUrl);
    const fullReport = {
      timestamp: new Date().toISOString(),
      shotsDir: SAVE_SHOTS ? SHOTS_DIR : null,
      suites: {},
      overallPass: true,
    };

    if (runAll || only.includes('landing')) {
      console.error('==> [1/4] Testing Landing Page (/)...');
      fullReport.suites.landing = await testLanding(cdp, events, baseUrl);
      if (!fullReport.suites.landing.pass) fullReport.overallPass = false;
    }

    if (runAll || only.includes('examples')) {
      console.error('==> [2/4] Testing Examples Gallery (/examples/) — all 20 demos...');
      fullReport.suites.examples = await testExamples(cdp, events, baseUrl);
      if (!fullReport.suites.examples.pass) fullReport.overallPass = false;
    }

    if (runAll || only.includes('playground')) {
      console.error('==> [3/4] Testing Playground (/playground/) — 5 presets x 10 targets...');
      fullReport.suites.playground = await testPlayground(cdp, events, baseUrl);
      if (!fullReport.suites.playground.pass) fullReport.overallPass = false;
    }

    if (runAll || only.includes('book')) {
      console.error('==> [4/4] Testing Book (/book/index.html)...');
      fullReport.suites.book = await testBook(cdp, events, baseUrl);
      if (!fullReport.suites.book.pass) fullReport.overallPass = false;
    }

    console.log(JSON.stringify(fullReport, null, 2));
    cleanup();
    process.exit(fullReport.overallPass ? 0 : 1);
  } catch (err) {
    console.error('FATAL QA ERROR:', err);
    cleanup();
    process.exit(2);
  }
}

main();
