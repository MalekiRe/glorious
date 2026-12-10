// Covey ECS Flagship 3: Typed `OneToMany` Relation Graph & Compile-Time Safety Gauntlet — Gallery View
// Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const CANVAS_W = 520;
const CANVAS_H = 340;

const KIND_NAMES = ["None", "Fleet", "Flagship", "Fighter", "Target"];

// Real verbatim `glorious2-base check` Ariadne diagnostics for Covey's 6 compile-time safety gates
const GAUNTLET_CASES = [
  {
    id: "query_alias",
    title: "1. Query Alias Conflict",
    badge: "SameRow",
    bevyBehavior: "Bevy ECS: Runtime panic on schedule init",
    coveyBehavior: "Covey: Rejected at compile time (Error[E0200])",
    code: `// packages/covey/ui_query_alias.glorious
fn alias(q: &mut Query<(&mut Value, &Value), ()>) {
    // Writing and reading \`Value\` on the same entity row aliases!
    check_query<Write<Value>, Read<Value>>()
}`,
    error: `Error[E0200]: in \`alias\`: \`Write<Value>\` does not implement \`SameRow<Read<Value>>\`
   ╭─[covey_query_alias.glorious:38:5]
   │
37 │ fn alias(q: &mut Query<Write<Value>, Read<Value>>) {
38 │     check_query<Write<Value>, Read<Value>>()
   │     ─────┬─────
   │          ╰── \`Write<Value>\` does not implement \`SameRow<Read<Value>>\`
39 │ }
   ╰─`,
  },
  {
    id: "parallel_race",
    title: "2. Parallel Write/Read Race",
    badge: "ApartAcross",
    bevyBehavior: "Bevy ECS: Dynamic executor conflict / runtime panic",
    coveyBehavior: "Covey: Rejected across parallel(...) branches",
    code: `// packages/covey/ui_parallel_conflict.glorious
fn bump(v: &mut Single<(&mut Value,), ()>) { ... }
fn read(vs: &mut Query<(&Value,), ()>) { ... }

fn schedule_parallel() {
    // parallel((bump, read)) writes & reads \`Value\` without disjoint filters!
    check_parallel<Write<Value>, Read<Value>>()
}`,
    error: `Error[E0200]: in \`schedule_parallel\`: \`Write<Value>\` does not implement \`AComponentWrittenIsUsedOnceUnlessFiltersKeepItApart<Read<Value>>\`
   ╭─[covey_parallel_race.glorious:39:5]
   │
38 │     // parallel((bump(&mut Single<Write<Value>>), read(&mut Query<Read<Value>, ()>)))
39 │     check_parallel<Write<Value>, Read<Value>>()
   │     ───────┬──────
   │            ╰── \`Write<Value>\` does not implement \`AComponentWrittenIsUsedOnceUnlessFiltersKeepItApart<Read<Value>>\`
40 │ }
   ╰─`,
  },
  {
    id: "unregistered",
    title: "3. Unregistered Component",
    badge: "Get<Other>",
    bevyBehavior: "Bevy ECS: Runtime panic or lazy registration bug",
    coveyBehavior: "Covey: Missing column caught statically",
    code: `// packages/covey/ui_missing_component.glorious
fn main() -> i64 {
    let world: World<Value> = World { _p: 0 };
    // \`Other\` was never registered in \`World<Value>\`!
    spawn_bundle(&world, Other(1));
    0
}`,
    error: `Error[E0200]: in \`main\`: \`Value\` does not implement \`Get<Other>\`
   ╭─[covey_missing_component.glorious:8:5]
   │
 7 │     let world: World<Value> = World { _p: 0 };
 8 │     spawn_bundle(&world, Other(1));
   │     ──────┬─────
   │           ╰── \`Value\` does not implement \`Get<Other>\`
 9 │     0
   ╰─`,
  },
  {
    id: "immutable_write",
    title: "4. Immutable Write",
    badge: "InPlace",
    bevyBehavior: "Bevy ECS: Runtime wrapper / convention guard",
    coveyBehavior: "Covey: Immutable trait blocks &mut write",
    code: `// packages/covey/ui_immutable_write.glorious
struct Level(i64)
impl Mutability for Level { type Writes = Immutable; }

fn level_up(lvl: &mut Level) {
    // Attempting in-place mutation of an Immutable component!
    write_field(lvl)
}`,
    error: `Error[E0200]: in \`level_up\`: \`Immutable\` does not implement \`InPlace\`
   ╭─[covey_immutable_write.glorious:38:5]
   │
37 │ fn level_up(lvl: &mut Level) {
38 │     write_field(lvl)
   │     ─────┬─────
   │          ╰── \`Immutable\` does not implement \`InPlace\`
39 │ }
   ╰─`,
  },
  {
    id: "cyclic_cascade",
    title: "5. Cyclic Cascade",
    badge: "Acyclic",
    bevyBehavior: "Bevy ECS: Infinite loop or runtime cycle panic",
    coveyBehavior: "Covey: Cascade requires static impl Acyclic",
    code: `// packages/covey/ui_cascade_cyclic.glorious
struct ChildOf
impl Relation for ChildOf { type Kind = OneToMany; }
// Missing: impl Acyclic for ChildOf {}

fn propagate_hierarchy() {
    cascade<ChildOf>()
}`,
    error: `Error[E0200]: in \`propagate_hierarchy\`: \`ChildOf\` does not implement \`Acyclic\`
   ╭─[covey_cyclic_cascade.glorious:38:5]
   │
37 │ fn propagate_hierarchy() {
38 │     cascade<ChildOf>()
   │     ───┬───
   │        ╰── \`ChildOf\` does not implement \`Acyclic\`
39 │ }
   ╰─`,
  },
  {
    id: "one_of_conflict",
    title: "6. Conflicting OneOf",
    badge: "OneOf",
    bevyBehavior: "Bevy ECS: Not representable in type system",
    coveyBehavior: "Covey: Mutually exclusive states statically enforced",
    code: `// packages/covey/ui_one_of_bundle.glorious
impl OneOf for Walking { type Groups = (Locomotion, Life); }
impl OneOf for Dead    { type Groups = (Life,); }

fn main() -> i64 {
    // Both \`Walking\` and \`Dead\` occupy the \`Life\` OneOf group!
    spawn_one_of(Walking, Dead);
    0
}`,
    error: `Error[E0200]: in \`main\`: \`Walking\` does not implement \`ABundleHoldsOneMemberOfEachOneOfGroup<Dead>\`
   ╭─[covey_one_of_conflict.glorious:38:5]
   │
37 │ fn main() -> i64 {
38 │     spawn_one_of(Walking, Dead);
   │     ──────┬─────
   │           ╰── \`Walking\` does not implement \`ABundleHoldsOneMemberOfEachOneOfGroup<Dead>\`
39 │     0
   ╰─`,
  },
];

async function instantiateWasm(wasmBytesOrUrl) {
  let bytes;
  if (wasmBytesOrUrl instanceof Uint8Array || wasmBytesOrUrl instanceof ArrayBuffer) {
    bytes = wasmBytesOrUrl;
  } else {
    const resp = await fetch(wasmBytesOrUrl);
    if (!resp.ok) throw new Error(`Failed to fetch WASM (${resp.status})`);
    bytes = await resp.arrayBuffer();
  }
  let mem = null;
  const { instance } = await WebAssembly.instantiate(bytes, {
    wasi_snapshot_preview1: {
      fd_write(_fd, iovs, n, nwr) {
        const dv = new DataView(mem.buffer);
        let total = 0;
        for (let i = 0; i < n; i++) total += dv.getUint32(iovs + i * 8 + 4, true);
        dv.setUint32(nwr, total, true);
        return 0;
      },
      proc_exit(code) {
        throw new Error(`WASM proc_exit(${code})`);
      },
    },
  });
  mem = instance.exports.memory;
  return instance.exports;
}

export async function mount(container, ctx = {}) {
  const uid = `cr_${Math.random().toString(36).slice(2, 8)}`;
  container.innerHTML = "";
  const dec = new TextDecoder("utf-8");

  const root = document.createElement("div");
  root.className = `${uid}-wrap`;
  root.innerHTML = `
    <style>
      .${uid}-wrap {
        font-family: ui-sans-serif, system-ui, -apple-system, sans-serif;
        color: #e2e8f0;
        background: #070b14;
        border: 1px solid #1e293b;
        border-radius: 12px;
        overflow: hidden;
        display: flex;
        flex-direction: column;
      }
      .${uid}-hud {
        display: grid;
        grid-template-columns: repeat(5, minmax(0, 1fr));
        gap: 8px;
        padding: 10px 14px;
        background: linear-gradient(180deg, #0d1424 0%, #090e1a 100%);
        border-bottom: 1px solid #1e293b;
      }
      .${uid}-stat {
        background: #0f172a;
        border: 1px solid #1e293b;
        border-radius: 8px;
        padding: 6px 10px;
        display: flex;
        flex-direction: column;
        gap: 2px;
      }
      .${uid}-stat-label {
        font-size: 10px;
        text-transform: uppercase;
        letter-spacing: 0.07em;
        color: #64748b;
      }
      .${uid}-stat-val {
        font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
        font-size: 14px;
        font-weight: 700;
        color: #38bdf8;
      }
      .${uid}-stage {
        position: relative;
        background: #050811;
        display: flex;
        flex-direction: column;
        align-items: center;
        padding: 10px 14px 6px;
        gap: 8px;
      }
      .${uid}-canvas {
        width: 100%;
        max-width: 820px;
        aspect-ratio: 520 / 340;
        border-radius: 8px;
        border: 1px solid #1e293b;
        cursor: pointer;
        box-shadow: 0 0 32px rgba(167, 139, 250, 0.14);
      }
      .${uid}-legend {
        display: flex;
        flex-wrap: wrap;
        gap: 12px;
        font-size: 11px;
        color: #94a3b8;
      }
      .${uid}-swatch {
        display: inline-block;
        width: 12px;
        height: 3px;
        border-radius: 2px;
        margin-right: 5px;
        vertical-align: middle;
      }
      .${uid}-event {
        width: 100%;
        max-width: 820px;
        box-sizing: border-box;
        font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
        font-size: 11.5px;
        color: #a5f3fc;
        background: #0c1628;
        border: 1px solid #1e3a5f;
        border-radius: 7px;
        padding: 6px 10px;
      }
      .${uid}-bar {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
        padding: 10px 14px;
        background: #0b1120;
        border-top: 1px solid #1e293b;
      }
      .${uid}-group {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        gap: 6px;
      }
      .${uid}-btn {
        background: #131c31;
        color: #cbd5e1;
        border: 1px solid #334155;
        border-radius: 7px;
        padding: 6px 11px;
        font-size: 12px;
        font-weight: 600;
        cursor: pointer;
        transition: all 0.14s ease;
      }
      .${uid}-btn:hover {
        border-color: #38bdf8;
        color: #fff;
      }
      .${uid}-btn.danger {
        background: linear-gradient(135deg, #be123c 0%, #e11d48 100%);
        border-color: #fb7185;
        color: #fff;
        box-shadow: 0 0 12px rgba(244, 63, 94, 0.35);
      }
      .${uid}-btn.gauntlet-toggle {
        background: linear-gradient(135deg, #312e81 0%, #4f46e5 100%);
        border-color: #818cf8;
        color: #fff;
      }
      .${uid}-drawer {
        border-top: 1px solid #312e81;
        background: #080d1a;
        padding: 12px 14px;
        display: flex;
        flex-direction: column;
        gap: 10px;
      }
      .${uid}-drawer.hidden {
        display: none;
      }
      .${uid}-tabs {
        display: grid;
        grid-template-columns: repeat(3, minmax(0, 1fr));
        gap: 6px;
      }
      .${uid}-tab {
        text-align: left;
        background: #0f172a;
        color: #cbd5e1;
        border: 1px solid #1e293b;
        border-radius: 7px;
        padding: 7px 9px;
        font-size: 11.5px;
        font-weight: 600;
        cursor: pointer;
        display: flex;
        justify-content: space-between;
        align-items: center;
        gap: 6px;
      }
      .${uid}-tab:hover {
        border-color: #818cf8;
      }
      .${uid}-tab.active {
        background: #1e1b4b;
        border-color: #818cf8;
        color: #fff;
      }
      .${uid}-tab-tag {
        font-family: ui-monospace, monospace;
        font-size: 10px;
        padding: 2px 5px;
        border-radius: 4px;
        background: rgba(244, 63, 94, 0.18);
        color: #fda4af;
      }
      .${uid}-compare {
        display: flex;
        flex-wrap: wrap;
        gap: 8px;
        font-size: 11px;
      }
      .${uid}-pill-bevy {
        background: rgba(245, 158, 11, 0.14);
        border: 1px solid rgba(245, 158, 11, 0.35);
        color: #fcd34d;
        padding: 3px 8px;
        border-radius: 999px;
      }
      .${uid}-pill-covey {
        background: rgba(16, 185, 129, 0.14);
        border: 1px solid rgba(16, 185, 129, 0.38);
        color: #6ee7b7;
        padding: 3px 8px;
        border-radius: 999px;
      }
      .${uid}-pre-grid {
        display: grid;
        grid-template-columns: 1fr 1.25fr;
        gap: 10px;
      }
      @media (max-width: 720px) {
        .${uid}-pre-grid { grid-template-columns: 1fr; }
        .${uid}-tabs { grid-template-columns: repeat(2, minmax(0, 1fr)); }
      }
      .${uid}-pre {
        margin: 0;
        padding: 10px 12px;
        border-radius: 8px;
        font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
        font-size: 11.5px;
        line-height: 1.45;
        overflow-x: auto;
        white-space: pre;
      }
      .${uid}-pre.code {
        background: #0d1424;
        border: 1px solid #1e293b;
        color: #e2e8f0;
      }
      .${uid}-pre.ariadne {
        background: #160b12;
        border: 1px solid #7f1d1d;
        color: #fecdd3;
      }
    </style>
    <div class="${uid}-hud">
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Selected Node</span>
        <span class="${uid}-stat-val" data-k="sel">Flagship #9</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">CommandedBy</span>
        <span class="${uid}-stat-val" data-k="e0" style="color:#34d399">6</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">DockedAt</span>
        <span class="${uid}-stat-val" data-k="e1" style="color:#a78bfa">30</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Targeting</span>
        <span class="${uid}-stat-val" data-k="e2" style="color:#fb923c">30</span>
      </div>
      <div class="${uid}-stat">
        <span class="${uid}-stat-label">Auto-Cleaned</span>
        <span class="${uid}-stat-val" data-k="clean" style="color:#f472b6">0 / 0</span>
      </div>
    </div>
    <div class="${uid}-stage">
      <canvas class="${uid}-canvas" width="${CANVAS_W}" height="${CANVAS_H}"></canvas>
      <div class="${uid}-legend">
        <span><i class="${uid}-swatch" style="background:#34d399"></i>CommandedBy (OneToMany · Cascading)</span>
        <span><i class="${uid}-swatch" style="background:#a78bfa"></i>DockedAt (OneToMany · Cascading)</span>
        <span><i class="${uid}-swatch" style="background:#fb923c"></i>Targeting (OneToMany · Auto-Unlinks)</span>
      </div>
      <div class="${uid}-event" data-k="event">Click any Fleet, Flagship, or Target on canvas to inspect live typed relations.</div>
    </div>
    <div class="${uid}-bar">
      <div class="${uid}-group">
        <button class="${uid}-btn danger" data-action="destroy">Destroy Selected (Cascade!)</button>
        <button class="${uid}-btn" data-action="reset">Respawn Fleets</button>
      </div>
      <div class="${uid}-group">
        <button class="${uid}-btn gauntlet-toggle" data-action="gauntlet">Compile-Time ECS Safety Gauntlet (6 Cases)</button>
      </div>
    </div>
    <div class="${uid}-drawer" data-k="drawer">
      <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:6px;">
        <strong style="font-size:12.5px;color:#c7d2fe;">Compile-Time ECS Safety Gauntlet — Real <code>glorious2-base</code> Ariadne Diagnostics</strong>
        <div class="${uid}-compare">
          <span class="${uid}-pill-bevy" data-k="bevy-pill"></span>
          <span class="${uid}-pill-covey" data-k="covey-pill"></span>
        </div>
      </div>
      <div class="${uid}-tabs" data-k="tabs"></div>
      <div class="${uid}-pre-grid">
        <pre class="${uid}-pre code" data-k="code"></pre>
        <pre class="${uid}-pre ariadne" data-k="err"></pre>
      </div>
    </div>
  `;
  container.appendChild(root);

  const canvas = root.querySelector("canvas");
  const ctx2d = canvas.getContext("2d", { alpha: false });
  const elSel = root.querySelector('[data-k="sel"]');
  const elE0 = root.querySelector('[data-k="e0"]');
  const elE1 = root.querySelector('[data-k="e1"]');
  const elE2 = root.querySelector('[data-k="e2"]');
  const elClean = root.querySelector('[data-k="clean"]');
  const elEvent = root.querySelector('[data-k="event"]');
  const drawer = root.querySelector('[data-k="drawer"]');
  const tabsEl = root.querySelector('[data-k="tabs"]');
  const elCode = root.querySelector('[data-k="code"]');
  const elErr = root.querySelector('[data-k="err"]');
  const elBevy = root.querySelector('[data-k="bevy-pill"]');
  const elCovey = root.querySelector('[data-k="covey-pill"]');
  const btnDestroy = root.querySelector('[data-action="destroy"]');
  const btnReset = root.querySelector('[data-action="reset"]');
  const btnGauntlet = root.querySelector('[data-action="gauntlet"]');

  // Build 6 one-click Safety Gauntlet buttons
  let activeCase = 0;
  function selectGauntlet(idx) {
    activeCase = idx;
    const item = GAUNTLET_CASES[idx];
    elCode.textContent = item.code;
    elErr.textContent = item.error;
    elBevy.textContent = item.bevyBehavior;
    elCovey.textContent = item.coveyBehavior;
    Array.from(tabsEl.children).forEach((b, i) => b.classList.toggle("active", i === idx));
  }
  GAUNTLET_CASES.forEach((item, idx) => {
    const b = document.createElement("button");
    b.className = `${uid}-tab`;
    b.innerHTML = `<span>${item.title}</span><span class="${uid}-tab-tag">${item.badge}</span>`;
    b.addEventListener("click", () => selectGauntlet(idx));
    tabsEl.appendChild(b);
  });
  selectGauntlet(0);

  btnGauntlet.addEventListener("click", () => {
    drawer.classList.toggle("hidden");
  });

  let wasm = null;
  let worldPtr = 0;
  let rafId = 0;
  let destroyed = false;

  function syncHud() {
    if (!wasm || !worldPtr) return;
    const sid = wasm.get_selected_id(worldPtr);
    const skind = wasm.get_selected_kind(worldPtr);
    elSel.textContent = sid >= 0 ? `${KIND_NAMES[skind] || "Node"} #${sid}` : "None";
    elE0.textContent = String(wasm.get_edge_counts(worldPtr, 0));
    elE1.textContent = String(wasm.get_edge_counts(worldPtr, 1));
    elE2.textContent = String(wasm.get_edge_counts(worldPtr, 2));
    const cas = wasm.get_edge_counts(worldPtr, 3);
    const unl = wasm.get_edge_counts(worldPtr, 4);
    elClean.textContent = `${cas} ent · ${unl} edge`;
    const ep = wasm.get_last_event_ptr(worldPtr) >>> 0;
    const el = wasm.get_last_event_len(worldPtr) >>> 0;
    if (el > 0) {
      elEvent.textContent = dec.decode(new Uint8Array(wasm.memory.buffer, ep, el));
    }
  }

  async function boot(source) {
    const nextWasm = await instantiateWasm(source);
    const nextPtr = nextWasm.init(CANVAS_W, CANVAS_H);
    if (wasm && worldPtr) {
      try { wasm.destroy(worldPtr); } catch (_) {}
    }
    wasm = nextWasm;
    worldPtr = nextPtr;
    syncHud();
  }

  const initialSource = ctx.wasmBytes ?? ctx.wasmUrl ?? new URL("./app.wasm", import.meta.url);
  await boot(initialSource);

  canvas.addEventListener("click", (ev) => {
    if (!wasm || !worldPtr) return;
    const rect = canvas.getBoundingClientRect();
    const x = ((ev.clientX - rect.left) / rect.width) * CANVAS_W;
    const y = ((ev.clientY - rect.top) / rect.height) * CANVAS_H;
    wasm.select_at(worldPtr, x, y);
    syncHud();
  });

  btnDestroy.addEventListener("click", () => {
    if (!wasm || !worldPtr) return;
    wasm.destroy_selected(worldPtr);
    syncHud();
  });

  btnReset.addEventListener("click", () => {
    if (!wasm || !worldPtr) return;
    wasm.reset(worldPtr);
    syncHud();
  });

  let lastTs = performance.now();
  let hudAccum = 0;
  function frame(now) {
    if (destroyed) return;
    const dt = Math.min(0.05, Math.max(0.001, (now - lastTs) / 1000));
    lastTs = now;
    if (wasm && worldPtr) {
      wasm.step(worldPtr, dt);
      const ptr = wasm.fb_ptr(worldPtr) >>> 0;
      const rgbaBytes = new Uint8ClampedArray(wasm.memory.buffer, ptr, CANVAS_W * CANVAS_H * 4);
      ctx2d.putImageData(new ImageData(rgbaBytes, CANVAS_W, CANVAS_H), 0, 0);
      hudAccum += dt;
      if (hudAccum >= 0.15) {
        hudAccum = 0;
        syncHud();
      }
    }
    rafId = requestAnimationFrame(frame);
  }
  rafId = requestAnimationFrame(frame);

  return {
    destroy() {
      destroyed = true;
      cancelAnimationFrame(rafId);
      if (wasm && worldPtr) {
        try { wasm.destroy(worldPtr); } catch (_) {}
      }
      wasm = null;
      worldPtr = 0;
      container.innerHTML = "";
    },
    async onRecompile(wasmBytes, _wgslText) {
      if (wasmBytes) {
        await boot(wasmBytes);
      }
    },
  };
}
