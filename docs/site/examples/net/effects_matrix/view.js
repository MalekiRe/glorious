// Algebraic Effects 4-Way Handler Matrix & Multi-Shot Backtracking Visualizer
// 100% real pure-Glorious algebraic effects compiled to WebAssembly (`app.wasm`).

const dec = new TextDecoder();

function createWasiShim(getMem) {
  return {
    wasi_snapshot_preview1: {
      fd_write(_fd, iovs, iovsLen, nwritten) {
        const dv = new DataView(getMem().buffer);
        let total = 0;
        for (let i = 0; i < iovsLen; i++) total += dv.getUint32(iovs + i * 8 + 4, true);
        dv.setUint32(nwritten, total, true);
        return 0;
      },
      fd_read() { return 0; },
      proc_exit(code) { throw new Error(`WASI proc_exit(${code})`); },
      clock_time_get(_id, _prec, out) {
        new DataView(getMem().buffer).setBigUint64(out, BigInt(Date.now()) * 1000000n, true);
        return 0;
      },
      random_get(buf, len) {
        const arr = new Uint8Array(getMem().buffer, buf, len);
        if (typeof crypto !== 'undefined' && crypto.getRandomValues) crypto.getRandomValues(arr);
        else arr.fill(0x21);
        return 0;
      },
      args_sizes_get(c, s) {
        const dv = new DataView(getMem().buffer);
        dv.setUint32(c, 0, true);
        dv.setUint32(s, 0, true);
        return 0;
      },
      args_get() { return 0; }
    }
  };
}

async function loadEffectsWasm(wasmBytesOrUrl) {
  let bytes;
  if (wasmBytesOrUrl instanceof Uint8Array) bytes = wasmBytesOrUrl;
  else if (wasmBytesOrUrl instanceof ArrayBuffer) bytes = new Uint8Array(wasmBytesOrUrl);
  else {
    const resp = await fetch(wasmBytesOrUrl);
    if (!resp.ok) throw new Error(`Failed to fetch WASM (${resp.status})`);
    bytes = new Uint8Array(await resp.arrayBuffer());
  }
  let mem = null;
  const { instance } = await WebAssembly.instantiate(bytes, createWasiShim(() => mem));
  mem = instance.exports.memory;
  const ex = instance.exports;
  const BUF_CAP = 262144;
  const outBuf = ex.alloc(BUF_CAP);

  return {
    raw: ex,
    runMatrix(hostTimeMs, hostRand, replaySeed, chaosPct, amountCents) {
      const n = ex.run_handler_matrix(
        BigInt(hostTimeMs), BigInt(hostRand), BigInt(replaySeed),
        chaosPct | 0, BigInt(amountCents), outBuf, BUF_CAP
      );
      return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
    },
    solveNQueens(nQueens, maxEvents = 1800) {
      const n = ex.solve_nqueens(nQueens | 0, maxEvents | 0, outBuf, BUF_CAP);
      return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
    },
    solveMaze(mazeId) {
      const n = ex.solve_maze(mazeId | 0, outBuf, BUF_CAP);
      return JSON.parse(dec.decode(new Uint8Array(mem.buffer, outBuf, n)));
    },
    dispose() { ex.dealloc(outBuf); }
  };
}

const EFF_COLOR = {
  Console: '#38bdf8',
  Clock: '#fbbf24',
  Random: '#c084fc',
  State: '#34d399',
  Fail: '#fb7185'
};

const STYLE = `
.em-root{font-family:Inter,ui-sans-serif,system-ui,-apple-system,sans-serif;background:#0a0f1e;color:#e6edf7;border:1px solid #1e2a45;border-radius:14px;overflow:hidden;box-shadow:0 16px 40px rgba(0,0,0,.45)}
.em-hdr{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:10px;padding:12px 16px;background:linear-gradient(135deg,#111a34,#0c1326);border-bottom:1px solid #1e2a45}
.em-title{font-size:15px;font-weight:700;display:flex;align-items:center;gap:8px}
.em-tabs{display:flex;gap:6px}
.em-tab{background:#15203b;color:#94a3b8;border:1px solid #25365e;border-radius:8px;padding:7px 12px;font-size:12px;font-weight:700;cursor:pointer}
.em-tab.active{background:#1d4ed8;color:#fff;border-color:#60a5fa}
.em-bar{display:flex;flex-wrap:wrap;align-items:center;gap:12px;padding:10px 16px;background:#0d1428;border-bottom:1px solid #1e2a45;font-size:12px;color:#cbd5e1}
.em-bar input[type="range"]{width:105px;accent-color:#38bdf8}
.em-bar input[type="number"],.em-bar select{background:#070c18;color:#e2e8f0;border:1px solid #243458;border-radius:6px;padding:4px 8px;font-size:12px}
.em-btn{background:#2563eb;color:#fff;border:none;border-radius:8px;padding:6px 11px;font-size:12px;font-weight:600;cursor:pointer}
.em-btn:hover{background:#3b82f6}
.em-btn.sec{background:#182442;color:#cbd5e1;border:1px solid #2b3d68}
.em-btn.sec:hover{background:#233560;color:#fff}
.em-body{padding:14px 16px;display:flex;flex-direction:column;gap:12px}
.em-sig{background:#060a14;border:1px solid #1b2847;border-radius:9px;padding:9px 12px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12px;color:#93c5fd;overflow-x:auto}
.em-grid4{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:12px}
@media(max-width:860px){.em-grid4{grid-template-columns:1fr}}
.em-card{background:#0e162b;border:1px solid #1f2e50;border-radius:11px;padding:12px;display:flex;flex-direction:column;gap:8px}
.em-card-h{display:flex;justify-content:space-between;align-items:center;gap:8px;font-size:13px;font-weight:700}
.em-pill{font-size:10px;font-weight:700;padding:2px 8px;border-radius:999px;background:#162544;color:#7dd3fc;border:1px solid #264373}
.em-pill.ok{background:#0f2e22;color:#34d399;border-color:#1c5e42}
.em-pill.bad{background:#3a141c;color:#fb7185;border-color:#7f1d1d}
.em-log{background:#060a14;border:1px solid #18233d;border-radius:8px;padding:8px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px;line-height:1.5;max-height:150px;overflow-y:auto;color:#cbd5e1}
.em-ev{display:flex;gap:6px;align-items:center;padding:3px 6px;border-radius:5px}
.em-ev.hi{background:#172554;outline:1px solid #60a5fa}
.em-tag{font-size:10px;font-weight:700;padding:1px 6px;border-radius:4px;color:#060a14}
.em-tree-ph{margin-top:4px;font-weight:700;color:#94a3b8;font-size:11px}
.em-tree-leaf{padding-left:14px;border-left:1px dashed #243558;margin-left:5px;padding-top:2px;padding-bottom:2px}
.em-sweep{height:10px;border-radius:999px;background:#3a141c;overflow:hidden;border:1px solid #2b3d68}
.em-sweep-fill{height:100%;background:linear-gradient(90deg,#10b981,#34d399)}
.em-bt-wrap{display:grid;grid-template-columns:minmax(280px,420px) 1fr;gap:14px;align-items:start}
@media(max-width:860px){.em-bt-wrap{grid-template-columns:1fr}}
.em-canvas{width:100%;aspect-ratio:1/1;display:block;border-radius:10px;background:#060a14;border:1px solid #1d2b4a}
.em-kpis{display:grid;grid-template-columns:repeat(auto-fit,minmax(105px,1fr));gap:8px}
.em-kpi{background:#0f172d;border:1px solid #1d2b4a;border-radius:9px;padding:8px 10px}
.em-kpi-k{font-size:10px;text-transform:uppercase;color:#94a3b8}
.em-kpi-v{font-size:15px;font-weight:700;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;margin-top:2px}
`;

export async function mount(container, ctx = {}) {
  let destroyed = false;
  const wasmSrc = ctx.wasmBytes || ctx.wasmUrl || new URL('./app.wasm', import.meta.url).href;
  let api = await loadEffectsWasm(wasmSrc);

  let mode = 'matrix'; // 'matrix' | 'backtrack'
  // Mode 1 state
  let replaySeed = 1337;
  let chaosPct = 40;
  let amountDollars = 45;
  let hostRand = Math.floor(Math.random() * 1000000);
  let matrixData = null;
  let scrubStep = 0;

  // Mode 2 state
  let btKind = 'nqueens'; // 'nqueens' | 'maze'
  let nQueens = 6;
  let mazeId = 0;
  let btData = null;
  let btCursor = 0;
  let btPlaying = true;
  let btSpeed = 24; // events per sec
  let rafId = 0;
  let lastTs = performance.now();
  let accum = 0;

  container.innerHTML = '';
  const styleEl = document.createElement('style');
  styleEl.textContent = STYLE;
  container.appendChild(styleEl);

  const root = document.createElement('div');
  root.className = 'em-root';
  container.appendChild(root);

  function computeMatrix() {
    matrixData = api.runMatrix(Date.now(), hostRand, replaySeed, chaosPct, amountDollars * 100);
    const maxStep = Math.max(0, (matrixData.replay.events || []).length - 1);
    if (scrubStep > maxStep) scrubStep = maxStep;
  }

  function computeBacktrack() {
    btData = btKind === 'nqueens' ? api.solveNQueens(nQueens, 1800) : api.solveMaze(mazeId);
    btCursor = 0;
    btPlaying = true;
  }

  computeMatrix();
  computeBacktrack();

  function renderMatrix(body) {
    const m = matrixData;
    const replayEvs = m.replay.events || [];
    const curEv = replayEvs[Math.min(scrubStep, Math.max(0, replayEvs.length - 1))];

    // Group trace tree by phase
    const phases = new Map();
    for (const ev of (m.trace.events || [])) {
      if (!phases.has(ev.phase)) phases.set(ev.phase, []);
      phases.get(ev.phase).push(ev);
    }

    let traceHtml = '';
    for (const [ph, list] of phases.entries()) {
      traceHtml += `<div class="em-tree-ph">▾ ${ph}</div>`;
      for (const ev of list) {
        const col = EFF_COLOR[ev.eff] || '#94a3b8';
        traceHtml += `<div class="em-tree-leaf"><span class="em-tag" style="background:${col}">${ev.eff}</span> <strong>${ev.op}</strong>(${ev.arg}) → <span style="color:#a5f3fc">${ev.ret}</span></div>`;
      }
    }

    const sweepPct = Math.round((m.chaos_sweep_ok / Math.max(1, m.chaos_sweep_total)) * 100);

    body.innerHTML = `
      <div class="em-sig">
        <span style="color:#c084fc">fn</span> <span style="color:#f8fafc">run_payment_workflow</span>(order_id: i64, amount: i64) -&gt; i64
        <span style="color:#34d399">/ {Console, Clock, Random, State, Fail}</span>
        <span style="color:#64748b"> // ONE pure Glorious function · 4 live WASM handlers</span>
      </div>
      <div class="em-grid4">
        <div class="em-card">
          <div class="em-card-h">
            <span>1. Real Host Handler</span>
            <span class="em-pill ${m.host.ok ? 'ok' : 'bad'}">${m.host.ok ? `COMMITTED #${m.host.receipt}` : 'ABORTED'}</span>
          </div>
          <div style="font-size:11px;color:#94a3b8">Browser wall clock + live entropy · Final Balance: <strong style="color:#f8fafc">$${(m.host.final_bal / 100).toFixed(2)}</strong></div>
          <div class="em-log">${(m.host.logs || []).map((l) => `<div>&gt; ${l}</div>`).join('')}${m.host.error ? `<div style="color:#fb7185">✗ ${m.host.error}</div>` : ''}</div>
        </div>

        <div class="em-card">
          <div class="em-card-h">
            <span>2. Deterministic Replay (Seed #${replaySeed})</span>
            <span class="em-pill ${m.replay.ok ? 'ok' : 'bad'}">${m.replay.ok ? `REPLAY #${m.replay.receipt}` : 'REPLAY ABORT'}</span>
          </div>
          <div style="display:flex;align-items:center;gap:8px;font-size:11px;color:#cbd5e1">
            <span>Scrubber: Step ${scrubStep + 1}/${Math.max(1, replayEvs.length)}</span>
            <input type="range" min="0" max="${Math.max(0, replayEvs.length - 1)}" value="${scrubStep}" data-el="scrub" style="flex:1;accent-color:#38bdf8">
            <span style="color:#34d399">Bal: $${curEv ? (curEv.bal / 100).toFixed(2) : '250.00'}</span>
          </div>
          <div class="em-log">
            ${replayEvs.map((ev, idx) => {
              const col = EFF_COLOR[ev.eff] || '#94a3b8';
              return `<div class="em-ev${idx === scrubStep ? ' hi' : ''}" style="opacity:${idx <= scrubStep ? 1 : 0.35}"><span style="color:#64748b">#${ev.step}</span><span class="em-tag" style="background:${col}">${ev.eff}</span><span>${ev.op} → ${ev.ret}</span></div>`;
            }).join('')}
          </div>
        </div>

        <div class="em-card">
          <div class="em-card-h">
            <span>3. Chaos Fault-Injector (${chaosPct}% Fail)</span>
            <span class="em-pill ${m.chaos.ok ? 'ok' : 'bad'}">${m.chaos.ok ? `SURVIVED #${m.chaos.receipt}` : 'UNWOUND BY Fail::abort_tx'}</span>
          </div>
          <div style="font-size:11px;color:#94a3b8">
            10-Trial Reliability Sweep: <strong style="color:#f8fafc">${m.chaos_sweep_ok}/${m.chaos_sweep_total} (${sweepPct}%)</strong> · Balance: <strong style="color:#34d399">$${(m.chaos.final_bal / 100).toFixed(2)}</strong>
          </div>
          <div class="em-sweep"><div class="em-sweep-fill" style="width:${sweepPct}%"></div></div>
          <div class="em-log">
            ${(m.chaos.events || []).map((ev) => {
              const col = EFF_COLOR[ev.eff] || '#94a3b8';
              return `<div class="em-ev" style="color:${ev.ok ? '#cbd5e1' : '#fda4af'}"><span class="em-tag" style="background:${col}">${ev.eff}</span><span>${ev.op} → ${ev.ret}</span></div>`;
            }).join('')}
          </div>
        </div>

        <div class="em-card">
          <div class="em-card-h">
            <span>4. Structured Effect Trace Tree</span>
            <span class="em-pill">${(m.trace.events || []).length} effect ops</span>
          </div>
          <div style="font-size:11px;color:#94a3b8">Zero-overhead structured span tree across all 5 algebraic effects:</div>
          <div class="em-log">${traceHtml}</div>
        </div>
      </div>
    `;

    const scrub = body.querySelector('[data-el="scrub"]');
    if (scrub) {
      scrub.oninput = () => { scrubStep = parseInt(scrub.value, 10); render(); };
    }
  }

  let btCanvas = null;
  let btMetaEl = null;
  let btScrubEl = null;

  function drawBacktrackCanvas() {
    if (!btCanvas || !btData) return;
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const size = btCanvas.clientWidth || 380;
    if (btCanvas.width !== Math.round(size * dpr) || btCanvas.height !== Math.round(size * dpr)) {
      btCanvas.width = Math.round(size * dpr);
      btCanvas.height = Math.round(size * dpr);
    }
    const g = btCanvas.getContext('2d');
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, size, size);

    const evs = btData.events || [];
    const lim = Math.min(btCursor, evs.length - 1);

    if (btKind === 'nqueens') {
      const n = btData.n;
      const cell = size / n;
      const board = new Array(n).fill(-1);
      let activeTry = null;
      let activeConflict = null;
      let activeBacktrack = null;
      let isSol = false;
      let solSeen = 0;

      for (let i = 0; i <= lim; i++) {
        const ev = evs[i];
        activeTry = null; activeConflict = null; activeBacktrack = null; isSol = false;
        if (ev[0] === 'P') board[ev[1]] = ev[2];
        else if (ev[0] === 'B') { board[ev[1]] = -1; activeBacktrack = [ev[1], ev[2]]; }
        else if (ev[0] === 'T') activeTry = [ev[1], ev[2]];
        else if (ev[0] === 'C') activeConflict = [ev[1], ev[2], ev[3], ev[4]];
        else if (ev[0] === 'S') {
          solSeen++;
          isSol = true;
          for (let r = 0; r < n; r++) board[r] = ev[r + 1];
        }
      }

      for (let r = 0; r < n; r++) {
        for (let c = 0; c < n; c++) {
          g.fillStyle = (r + c) % 2 === 0 ? '#111a31' : '#0a1021';
          g.fillRect(c * cell, r * cell, cell, cell);
        }
      }

      if (activeTry) {
        g.fillStyle = 'rgba(56,189,248,0.28)';
        g.fillRect(activeTry[1] * cell, activeTry[0] * cell, cell, cell);
      }
      if (activeBacktrack) {
        g.fillStyle = 'rgba(251,191,36,0.32)';
        g.fillRect(activeBacktrack[1] * cell, activeBacktrack[0] * cell, cell, cell);
      }
      if (activeConflict) {
        const [r, c, cr, cc] = activeConflict;
        g.fillStyle = 'rgba(244,63,94,0.36)';
        g.fillRect(c * cell, r * cell, cell, cell);
        g.strokeStyle = '#fb7185';
        g.lineWidth = 3;
        g.beginPath();
        g.moveTo((cc + 0.5) * cell, (cr + 0.5) * cell);
        g.lineTo((c + 0.5) * cell, (r + 0.5) * cell);
        g.stroke();
      }

      for (let r = 0; r < n; r++) {
        const c = board[r];
        if (c < 0) continue;
        const cx = (c + 0.5) * cell;
        const cy = (r + 0.5) * cell;
        g.fillStyle = isSol ? '#fbbf24' : '#34d399';
        g.beginPath();
        g.arc(cx, cy, cell * 0.34, 0, Math.PI * 2);
        g.fill();
        g.fillStyle = '#060a14';
        g.font = `700 ${Math.round(cell * 0.42)}px Inter,sans-serif`;
        g.textAlign = 'center';
        g.textBaseline = 'middle';
        g.fillText('♛', cx, cy + 1);
      }

      if (btMetaEl) {
        const cur = evs[lim] || ['—'];
        btMetaEl.textContent = `Step ${lim + 1}/${evs.length} · Event: ${cur.join(', ')} · Solutions seen: ${solSeen}/${btData.solutions}`;
      }
    } else {
      const sz = btData.size;
      const cell = size / sz;
      const grid = btData.grid;
      const stack = new Set();
      const dead = new Set();
      let activeTry = null;
      let activeConf = null;
      let solved = false;

      for (let i = 0; i <= lim; i++) {
        const ev = evs[i];
        activeTry = null; activeConf = null;
        const k = `${ev[1]},${ev[2]}`;
        if (ev[0] === 'P') stack.add(k);
        else if (ev[0] === 'B') { stack.delete(k); dead.add(k); }
        else if (ev[0] === 'T') activeTry = [ev[1], ev[2]];
        else if (ev[0] === 'C') activeConf = [ev[1], ev[2]];
        else if (ev[0] === 'S') solved = true;
      }

      for (let r = 0; r < sz; r++) {
        for (let c = 0; c < sz; c++) {
          const k = `${r},${c}`;
          if (grid[r * sz + c] === 1) g.fillStyle = '#1e293b';
          else if (stack.has(k)) g.fillStyle = solved ? '#10b981' : '#0284c7';
          else if (dead.has(k)) g.fillStyle = 'rgba(245,158,11,0.32)';
          else g.fillStyle = '#080e1c';
          g.fillRect(c * cell + 1, r * cell + 1, cell - 2, cell - 2);
        }
      }
      if (activeTry) {
        g.strokeStyle = '#38bdf8'; g.lineWidth = 2.5;
        g.strokeRect(activeTry[1] * cell + 2, activeTry[0] * cell + 2, cell - 4, cell - 4);
      }
      if (activeConf) {
        g.fillStyle = 'rgba(244,63,94,0.45)';
        g.fillRect(activeConf[1] * cell + 2, activeConf[0] * cell + 2, cell - 4, cell - 4);
      }
      // Start & Exit labels
      g.font = `700 ${Math.round(cell * 0.5)}px ui-monospace,monospace`;
      g.textAlign = 'center'; g.textBaseline = 'middle';
      g.fillStyle = '#fef08a'; g.fillText('S', 1.5 * cell, 1.5 * cell);
      g.fillStyle = '#6ee7b7'; g.fillText('E', 9.5 * cell, 9.5 * cell);

      if (btMetaEl) {
        const cur = evs[lim] || ['—'];
        btMetaEl.textContent = `Step ${lim + 1}/${evs.length} · ${solved ? 'EXIT REACHED ✓' : `Event: ${cur.join(', ')}`}`;
      }
    }
    if (btScrubEl) btScrubEl.value = String(lim);
  }

  function renderBacktrack(body) {
    const d = btData;
    const evs = d.events || [];
    body.innerHTML = `
      <div class="em-sig">
        <span style="color:#c084fc">effect</span> Choose { [1, 1] on_try / on_conflict / on_place / on_backtrack / on_solution } ·
        <span style="color:#c084fc">effect</span> Prune { [0, 0] prune() -&gt; ! }
      </div>
      <div class="em-bt-wrap">
        <canvas class="em-canvas" data-el="bt-canvas"></canvas>
        <div style="display:flex;flex-direction:column;gap:10px">
          <div class="em-kpis">
            ${btKind === 'nqueens'
              ? `<div class="em-kpi"><div class="em-kpi-k">Board Size</div><div class="em-kpi-v">${d.n}×${d.n}</div></div>
                 <div class="em-kpi"><div class="em-kpi-k">Total Solutions</div><div class="em-kpi-v" style="color:#fbbf24">${d.solutions}</div></div>`
              : `<div class="em-kpi"><div class="em-kpi-k">Maze Size</div><div class="em-kpi-v">11×11</div></div>
                 <div class="em-kpi"><div class="em-kpi-k">Exit Found</div><div class="em-kpi-v" style="color:${d.found ? '#34d399' : '#fb7185'}">${d.found ? 'YES ✓' : 'NO'}</div></div>`
            }
            <div class="em-kpi"><div class="em-kpi-k">Choice Tries</div><div class="em-kpi-v" style="color:#38bdf8">${d.tries}</div></div>
            <div class="em-kpi"><div class="em-kpi-k">Pruned Conflicts</div><div class="em-kpi-v" style="color:#fb7185">${d.conflicts}</div></div>
            <div class="em-kpi"><div class="em-kpi-k">Backtracks</div><div class="em-kpi-v" style="color:#fbbf24">${d.backtracks}</div></div>
          </div>
          <div class="em-card">
            <div class="em-card-h"><span>Timeline &amp; Step Controls</span><span class="em-pill" data-el="bt-meta"></span></div>
            <input type="range" min="0" max="${Math.max(0, evs.length - 1)}" value="${btCursor}" data-el="bt-scrub" style="width:100%;accent-color:#38bdf8">
            <div style="display:flex;flex-wrap:wrap;gap:6px">
              <button class="em-btn" data-act="play">${btPlaying ? 'Pause' : 'Play'}</button>
              <button class="em-btn sec" data-act="prev">◀ Step</button>
              <button class="em-btn sec" data-act="next">Step ▶</button>
              <button class="em-btn sec" data-act="next-sol">Jump to Next Solution ★</button>
              <button class="em-btn sec" data-act="restart">Restart</button>
            </div>
            <div style="font-size:11px;color:#94a3b8;line-height:1.5">
              Legend: <span style="color:#38bdf8">■ Try branch</span> · <span style="color:#fb7185">■ Prune conflict</span> · <span style="color:#34d399">■ Placed / Path</span> · <span style="color:#fbbf24">■ Backtrack / Solution</span>
            </div>
          </div>
        </div>
      </div>
    `;
    btCanvas = body.querySelector('[data-el="bt-canvas"]');
    btMetaEl = body.querySelector('[data-el="bt-meta"]');
    btScrubEl = body.querySelector('[data-el="bt-scrub"]');

    btScrubEl.oninput = () => { btPlaying = false; btCursor = parseInt(btScrubEl.value, 10); drawBacktrackCanvas(); };
    body.querySelector('[data-act="play"]').onclick = (e) => {
      btPlaying = !btPlaying;
      e.target.textContent = btPlaying ? 'Pause' : 'Play';
    };
    body.querySelector('[data-act="prev"]').onclick = () => { btPlaying = false; btCursor = Math.max(0, btCursor - 1); drawBacktrackCanvas(); };
    body.querySelector('[data-act="next"]').onclick = () => { btPlaying = false; btCursor = Math.min(evs.length - 1, btCursor + 1); drawBacktrackCanvas(); };
    body.querySelector('[data-act="restart"]').onclick = () => { btCursor = 0; btPlaying = true; drawBacktrackCanvas(); };
    body.querySelector('[data-act="next-sol"]').onclick = () => {
      btPlaying = false;
      for (let i = btCursor + 1; i < evs.length; i++) {
        if (evs[i][0] === 'S') { btCursor = i; drawBacktrackCanvas(); return; }
      }
      for (let i = 0; i <= btCursor; i++) {
        if (evs[i][0] === 'S') { btCursor = i; drawBacktrackCanvas(); return; }
      }
    };
    drawBacktrackCanvas();
  }

  function render() {
    if (destroyed) return;
    btCanvas = null;
    root.innerHTML = '';

    const hdr = document.createElement('div');
    hdr.className = 'em-hdr';
    hdr.innerHTML = `
      <div class="em-title"><span>Algebraic Effects Studio</span></div>
      <div class="em-tabs">
        <button class="em-tab${mode === 'matrix' ? ' active' : ''}" data-mode="matrix">Mode 1: 4-Way Handler Matrix</button>
        <button class="em-tab${mode === 'backtrack' ? ' active' : ''}" data-mode="backtrack">Mode 2: Multi-Shot Choose Backtracker</button>
      </div>
    `;
    hdr.querySelectorAll('[data-mode]').forEach((b) => {
      b.onclick = () => { mode = b.dataset.mode; render(); };
    });
    root.appendChild(hdr);

    const bar = document.createElement('div');
    bar.className = 'em-bar';
    if (mode === 'matrix') {
      bar.innerHTML = `
        <label>Replay Seed <input type="number" value="${replaySeed}" data-in="seed" style="width:78px"></label>
        <label>Chaos Fail % <input type="range" min="0" max="100" value="${chaosPct}" data-in="chaos"> <strong>${chaosPct}%</strong></label>
        <label>Order Amount <input type="range" min="10" max="300" step="5" value="${amountDollars}" data-in="amt"> <strong>$${amountDollars}</strong></label>
        <button class="em-btn" data-act="rerun">Run All 4 Handlers Live</button>
      `;
      bar.querySelector('[data-in="seed"]').oninput = (e) => { replaySeed = parseInt(e.target.value, 10) || 1; computeMatrix(); render(); };
      bar.querySelector('[data-in="chaos"]').oninput = (e) => { chaosPct = parseInt(e.target.value, 10); computeMatrix(); render(); };
      bar.querySelector('[data-in="amt"]').oninput = (e) => { amountDollars = parseInt(e.target.value, 10); computeMatrix(); render(); };
      bar.querySelector('[data-act="rerun"]').onclick = () => { hostRand = Math.floor(Math.random() * 1000000); computeMatrix(); render(); };
    } else {
      bar.innerHTML = `
        <label>Solver
          <select data-in="kind">
            <option value="nqueens"${btKind === 'nqueens' ? ' selected' : ''}>N-Queens (N=4..9)</option>
            <option value="maze"${btKind === 'maze' ? ' selected' : ''}>Maze Search (11×11)</option>
          </select>
        </label>
        ${btKind === 'nqueens'
          ? `<label>N <input type="range" min="4" max="9" value="${nQueens}" data-in="n"> <strong>${nQueens}×${nQueens}</strong></label>`
          : `<label>Maze <select data-in="maze">
               <option value="0"${mazeId === 0 ? ' selected' : ''}>Classic Labyrinth</option>
               <option value="1"${mazeId === 1 ? ' selected' : ''}>Spiral Dead-Ends</option>
               <option value="2"${mazeId === 2 ? ' selected' : ''}>Diamond Traps</option>
             </select></label>`
        }
        <label>Speed <input type="range" min="2" max="120" value="${btSpeed}" data-in="spd"> <strong>${btSpeed} ops/s</strong></label>
      `;
      bar.querySelector('[data-in="kind"]').onchange = (e) => { btKind = e.target.value; computeBacktrack(); render(); };
      const nIn = bar.querySelector('[data-in="n"]');
      if (nIn) nIn.oninput = (e) => { nQueens = parseInt(e.target.value, 10); computeBacktrack(); render(); };
      const mIn = bar.querySelector('[data-in="maze"]');
      if (mIn) mIn.onchange = (e) => { mazeId = parseInt(e.target.value, 10); computeBacktrack(); render(); };
      bar.querySelector('[data-in="spd"]').oninput = (e) => { btSpeed = parseInt(e.target.value, 10); e.target.nextElementSibling.textContent = `${btSpeed} ops/s`; };
    }
    root.appendChild(bar);

    const body = document.createElement('div');
    body.className = 'em-body';
    root.appendChild(body);
    if (mode === 'matrix') renderMatrix(body);
    else renderBacktrack(body);
  }

  function tick(ts) {
    if (destroyed) return;
    const dt = Math.min(0.1, (ts - lastTs) / 1000);
    lastTs = ts;
    if (mode === 'backtrack' && btPlaying && btData && btData.events && btData.events.length > 0) {
      accum += dt * btSpeed;
      const adv = Math.floor(accum);
      if (adv > 0) {
        accum -= adv;
        const maxIdx = btData.events.length - 1;
        btCursor = Math.min(maxIdx, btCursor + adv);
        if (btCursor >= maxIdx) btPlaying = false;
        drawBacktrackCanvas();
      }
    }
    rafId = requestAnimationFrame(tick);
  }

  render();
  rafId = requestAnimationFrame(tick);

  return {
    destroy() {
      destroyed = true;
      cancelAnimationFrame(rafId);
      api.dispose();
      container.innerHTML = '';
    },
    async onRecompile(wasmBytes) {
      if (!wasmBytes) return;
      api.dispose();
      api = await loadEffectsWasm(wasmBytes);
      computeMatrix();
      computeBacktrack();
      render();
    }
  };
}
