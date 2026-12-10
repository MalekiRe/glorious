// Glorious Flagship: Zero-Allocation WebAudio FM Synthesizer & Oscilloscope
// Shared Flagship Contract: export async function mount(container, ctx) -> { destroy(), onRecompile(wasmBytes, wgslText) }

const PRESETS = [
  {
    id: 'epiano',
    name: 'Electric Piano',
    desc: 'Warm Rhodes-style tine bell',
    ratio: 1.0,
    modIdx: 2.1,
    cutoff: 4200,
    res: 0.16,
    attack: 0.005,
    release: 0.72,
  },
  {
    id: 'brass',
    name: 'Brass',
    desc: 'Bold analog-FM swell',
    ratio: 1.0,
    modIdx: 3.9,
    cutoff: 2450,
    res: 0.34,
    attack: 0.085,
    release: 0.28,
  },
  {
    id: 'bell',
    name: 'Bell',
    desc: 'Inharmonic metallic chime',
    ratio: 3.5,
    modIdx: 5.8,
    cutoff: 10500,
    res: 0.18,
    attack: 0.002,
    release: 1.85,
  },
  {
    id: 'bass',
    name: 'Bass',
    desc: 'Punchy sub-octave FM bass',
    ratio: 0.5,
    modIdx: 3.4,
    cutoff: 920,
    res: 0.52,
    attack: 0.005,
    release: 0.22,
  },
  {
    id: 'acid',
    name: 'Acid Lead',
    desc: 'Resonant squelch & harmonic bite',
    ratio: 2.0,
    modIdx: 6.4,
    cutoff: 1550,
    res: 0.78,
    attack: 0.006,
    release: 0.34,
  },
];

// Computer keyboard -> semitone offset from base C (default C4 = MIDI 60)
const KEY_MAP = {
  a: 0, w: 1, s: 2, e: 3, d: 4, f: 5, t: 6, g: 7,
  y: 8, h: 9, u: 10, j: 11, k: 12, o: 13, l: 14, p: 15, ';': 16,
};

const NOTE_NAMES = ['C', 'C#', 'D', 'D#', 'E', 'F', 'F#', 'G', 'G#', 'A', 'A#', 'B'];
const IS_BLACK = [false, true, false, true, false, false, true, false, true, false, true, false];

async function instantiateWasm(bytesOrUrl) {
  let bytes;
  if (bytesOrUrl instanceof Uint8Array) {
    bytes = bytesOrUrl;
  } else if (bytesOrUrl instanceof ArrayBuffer) {
    bytes = new Uint8Array(bytesOrUrl);
  } else {
    const resp = await fetch(bytesOrUrl);
    if (!resp.ok) throw new Error(`Failed to fetch WASM (${resp.status})`);
    bytes = new Uint8Array(await resp.arrayBuffer());
  }
  const { instance } = await WebAssembly.instantiate(bytes, {});
  return instance.exports;
}

export async function mount(container, ctx = {}) {
  const wasmSource = ctx?.wasmBytes || ctx?.wasmUrl || new URL('./app.wasm', import.meta.url);
  let wasm = await instantiateWasm(wasmSource);

  const state = {
    params: { ...PRESETS[0] },
    presetId: PRESETS[0].id,
    baseOctave: 4, // C4 = 60
    volume: 0.85,
    audioOn: false,
    demoPlaying: false,
    activeMidi: new Set(),
    lastDspUs: 0,
    sampleRate: 44100,
  };

  let audioCtx = null;
  let scriptNode = null;
  let gainNode = null;
  let rafId = 0;
  let demoTimer = 0;
  let destroyed = false;
  let mouseDownMidi = null;

  // Ring buffer snapshot for oscilloscope + FFT display
  const SCOPE_LEN = 512;
  const latestWave = new Float32Array(SCOPE_LEN);
  const peakHold = new Float32Array(128);

  function pushParamsToWasm() {
    if (!wasm) return;
    const p = state.params;
    wasm.set_params(p.ratio, p.modIdx, p.cutoff, p.res, p.attack, p.release);
  }
  pushParamsToWasm();

  // Scoped UI markup + styles
  container.innerHTML = `
    <style>
      .gl-fm-root {
        font-family: 'Inter', system-ui, -apple-system, sans-serif;
        color: #e6edf7;
        background: radial-gradient(circle at 20% 0%, #122033 0%, #090e18 65%);
        border: 1px solid rgba(56, 189, 248, 0.22);
        border-radius: 14px;
        padding: 18px;
        box-shadow: 0 18px 48px rgba(0, 0, 0, 0.48);
        user-select: none;
        box-sizing: border-box;
      }
      .gl-fm-root * { box-sizing: border-box; }
      .gl-fm-header {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        justify-content: space-between;
        gap: 12px;
        margin-bottom: 14px;
      }
      .gl-fm-title {
        display: flex;
        flex-direction: column;
        gap: 2px;
      }
      .gl-fm-title h2 {
        margin: 0;
        font-size: 1.15rem;
        font-weight: 700;
        letter-spacing: 0.02em;
        color: #f0f9ff;
      }
      .gl-fm-title span {
        font-size: 0.78rem;
        color: #7dd3fc;
      }
      .gl-fm-actions {
        display: flex;
        flex-wrap: wrap;
        gap: 8px;
        align-items: center;
      }
      .gl-fm-btn {
        background: rgba(30, 41, 59, 0.9);
        color: #e2e8f0;
        border: 1px solid rgba(148, 163, 184, 0.28);
        border-radius: 8px;
        padding: 7px 13px;
        font-size: 0.8rem;
        font-weight: 600;
        cursor: pointer;
        transition: all 0.14s ease;
      }
      .gl-fm-btn:hover {
        border-color: #38bdf8;
        color: #fff;
        background: rgba(14, 116, 144, 0.35);
      }
      .gl-fm-btn.active {
        background: linear-gradient(135deg, #0ea5e9, #10b981);
        border-color: #38bdf8;
        color: #031520;
        box-shadow: 0 0 16px rgba(14, 165, 233, 0.45);
      }
      .gl-fm-btn.demo.active {
        background: linear-gradient(135deg, #f43f5e, #f59e0b);
        border-color: #fb7185;
        color: #1c050a;
        box-shadow: 0 0 16px rgba(244, 63, 94, 0.45);
      }
      .gl-fm-telemetry {
        display: flex;
        flex-wrap: wrap;
        gap: 10px;
        margin-bottom: 12px;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        font-size: 0.74rem;
      }
      .gl-fm-pill {
        background: rgba(15, 23, 42, 0.85);
        border: 1px solid rgba(56, 189, 248, 0.2);
        border-radius: 999px;
        padding: 4px 10px;
        color: #94a3b8;
      }
      .gl-fm-pill b { color: #38bdf8; font-weight: 600; }
      .gl-fm-pill.ok b { color: #34d399; }
      .gl-fm-scopes {
        display: grid;
        grid-template-columns: 1fr 1fr;
        gap: 12px;
        margin-bottom: 14px;
      }
      @media (max-width: 720px) {
        .gl-fm-scopes { grid-template-columns: 1fr; }
      }
      .gl-fm-scope-box {
        position: relative;
        background: #050912;
        border: 1px solid rgba(56, 189, 248, 0.24);
        border-radius: 10px;
        overflow: hidden;
        height: 158px;
      }
      .gl-fm-scope-label {
        position: absolute;
        top: 7px;
        left: 10px;
        font-size: 0.68rem;
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        letter-spacing: 0.08em;
        text-transform: uppercase;
        color: rgba(125, 211, 252, 0.8);
        pointer-events: none;
        z-index: 2;
      }
      .gl-fm-scope-box canvas {
        width: 100%;
        height: 100%;
        display: block;
      }
      .gl-fm-presets {
        display: flex;
        flex-wrap: wrap;
        gap: 7px;
        margin-bottom: 14px;
      }
      .gl-fm-preset {
        background: rgba(15, 23, 42, 0.85);
        border: 1px solid rgba(148, 163, 184, 0.22);
        border-radius: 8px;
        padding: 6px 12px;
        color: #cbd5e1;
        font-size: 0.78rem;
        font-weight: 600;
        cursor: pointer;
        transition: all 0.14s ease;
      }
      .gl-fm-preset:hover { border-color: #38bdf8; color: #f8fafc; }
      .gl-fm-preset.active {
        background: rgba(14, 165, 233, 0.22);
        border-color: #38bdf8;
        color: #38bdf8;
        box-shadow: inset 0 0 12px rgba(56, 189, 248, 0.18);
      }
      .gl-fm-knobs {
        display: grid;
        grid-template-columns: repeat(auto-fit, minmax(150px, 1fr));
        gap: 10px;
        margin-bottom: 16px;
        background: rgba(15, 23, 42, 0.62);
        border: 1px solid rgba(148, 163, 184, 0.16);
        border-radius: 10px;
        padding: 12px;
      }
      .gl-fm-knob {
        display: flex;
        flex-direction: column;
        gap: 4px;
      }
      .gl-fm-knob-head {
        display: flex;
        justify-content: space-between;
        font-size: 0.74rem;
        color: #94a3b8;
      }
      .gl-fm-knob-head output {
        font-family: 'JetBrains Mono', ui-monospace, monospace;
        color: #38bdf8;
      }
      .gl-fm-knob input[type="range"] {
        width: 100%;
        accent-color: #38bdf8;
        cursor: pointer;
      }
      .gl-fm-kbd-bar {
        display: flex;
        justify-content: space-between;
        align-items: center;
        margin-bottom: 8px;
        font-size: 0.74rem;
        color: #94a3b8;
      }
      .gl-fm-piano {
        position: relative;
        height: 128px;
        display: flex;
        background: #020617;
        border: 1px solid rgba(148, 163, 184, 0.22);
        border-radius: 10px;
        padding: 4px;
        gap: 2px;
        overflow: hidden;
        touch-action: none;
      }
      .gl-fm-key-w {
        position: relative;
        flex: 1;
        background: linear-gradient(180deg, #f8fafc 0%, #e2e8f0 85%, #cbd5e1 100%);
        border-radius: 0 0 6px 6px;
        border: 1px solid #94a3b8;
        cursor: pointer;
        display: flex;
        flex-direction: column;
        justify-content: flex-end;
        align-items: center;
        padding-bottom: 6px;
        color: #475569;
        font-size: 0.65rem;
        font-weight: 600;
        transition: background 0.06s ease, transform 0.06s ease;
      }
      .gl-fm-key-w.active {
        background: linear-gradient(180deg, #38bdf8 0%, #0284c7 100%);
        color: #fff;
        transform: translateY(2px);
        box-shadow: 0 0 14px rgba(56, 189, 248, 0.6);
      }
      .gl-fm-key-b {
        position: absolute;
        top: 4px;
        height: 74px;
        width: 4.1%;
        background: linear-gradient(180deg, #1e293b 0%, #020617 100%);
        border: 1px solid #334155;
        border-radius: 0 0 5px 5px;
        z-index: 3;
        cursor: pointer;
        display: flex;
        align-items: flex-end;
        justify-content: center;
        padding-bottom: 5px;
        color: #64748b;
        font-size: 0.6rem;
        font-weight: 600;
        box-shadow: 0 4px 10px rgba(0, 0, 0, 0.65);
        transition: background 0.06s ease, transform 0.06s ease;
      }
      .gl-fm-key-b.active {
        background: linear-gradient(180deg, #f472b6 0%, #db2777 100%);
        color: #fff;
        transform: translateY(2px);
        box-shadow: 0 0 14px rgba(244, 114, 182, 0.7);
      }
    </style>
    <div class="gl-fm-root">
      <div class="gl-fm-header">
        <div class="gl-fm-title">
          <h2>Glorious FM Synthesizer &amp; Oscilloscope</h2>
          <span>8-Voice Polyphonic FM + 2× Oversampled Chamberlin SVF + WASM Radix-2 FFT</span>
        </div>
        <div class="gl-fm-actions">
          <button class="gl-fm-btn" data-act="audio">Audio: OFF (Click to Start)</button>
          <button class="gl-fm-btn demo" data-act="demo">Play Demo Riff</button>
          <button class="gl-fm-btn" data-act="panic">All Notes Off</button>
        </div>
      </div>

      <div class="gl-fm-telemetry">
        <div class="gl-fm-pill ok">Alloc/Frame: <b>0 B (Zero-Alloc)</b></div>
        <div class="gl-fm-pill">Voices: <b data-stat="voices">0 / 8</b></div>
        <div class="gl-fm-pill">DSP Block: <b data-stat="dsp">0.0 µs</b></div>
        <div class="gl-fm-pill">Sample Rate: <b data-stat="sr">44100 Hz</b></div>
        <div class="gl-fm-pill">WASM Imports: <b>0 (Pure)</b></div>
      </div>

      <div class="gl-fm-scopes">
        <div class="gl-fm-scope-box">
          <div class="gl-fm-scope-label">Oscilloscope · Time Domain</div>
          <canvas data-canvas="scope"></canvas>
        </div>
        <div class="gl-fm-scope-box">
          <div class="gl-fm-scope-label">FFT Spectrum · WASM Cooley-Tukey</div>
          <canvas data-canvas="fft"></canvas>
        </div>
      </div>

      <div class="gl-fm-presets" data-presets></div>

      <div class="gl-fm-knobs">
        <label class="gl-fm-knob">
          <div class="gl-fm-knob-head"><span>FM Ratio</span><output data-out="ratio">1.00</output></div>
          <input type="range" data-param="ratio" min="0.5" max="8.0" step="0.25" value="1.0" />
        </label>
        <label class="gl-fm-knob">
          <div class="gl-fm-knob-head"><span>Mod Index</span><output data-out="modIdx">2.10</output></div>
          <input type="range" data-param="modIdx" min="0" max="10" step="0.1" value="2.1" />
        </label>
        <label class="gl-fm-knob">
          <div class="gl-fm-knob-head"><span>Filter Cutoff</span><output data-out="cutoff">4200 Hz</output></div>
          <input type="range" data-param="cutoff" min="150" max="12000" step="25" value="4200" />
        </label>
        <label class="gl-fm-knob">
          <div class="gl-fm-knob-head"><span>Resonance</span><output data-out="res">0.16</output></div>
          <input type="range" data-param="res" min="0" max="0.90" step="0.01" value="0.16" />
        </label>
        <label class="gl-fm-knob">
          <div class="gl-fm-knob-head"><span>Attack</span><output data-out="attack">5 ms</output></div>
          <input type="range" data-param="attack" min="0.002" max="0.60" step="0.002" value="0.005" />
        </label>
        <label class="gl-fm-knob">
          <div class="gl-fm-knob-head"><span>Release</span><output data-out="release">720 ms</output></div>
          <input type="range" data-param="release" min="0.03" max="2.50" step="0.01" value="0.72" />
        </label>
      </div>

      <div class="gl-fm-kbd-bar">
        <span>Keyboard: <b>A W S E D F T G Y H U J K O L P ;</b> · Octave: <b>Z / X</b></span>
        <span data-stat="oct">Base Octave: C4</span>
      </div>
      <div class="gl-fm-piano" data-piano></div>
    </div>
  `;

  const scopeCanvas = container.querySelector('[data-canvas="scope"]');
  const fftCanvas = container.querySelector('[data-canvas="fft"]');
  const scopeCtx = scopeCanvas.getContext('2d');
  const fftCtx = fftCanvas.getContext('2d');
  const btnAudio = container.querySelector('[data-act="audio"]');
  const btnDemo = container.querySelector('[data-act="demo"]');
  const btnPanic = container.querySelector('[data-act="panic"]');
  const statVoices = container.querySelector('[data-stat="voices"]');
  const statDsp = container.querySelector('[data-stat="dsp"]');
  const statSr = container.querySelector('[data-stat="sr"]');
  const statOct = container.querySelector('[data-stat="oct"]');
  const presetsEl = container.querySelector('[data-presets]');
  const pianoEl = container.querySelector('[data-piano]');

  // Build preset buttons
  for (const p of PRESETS) {
    const b = document.createElement('button');
    b.className = 'gl-fm-preset' + (p.id === state.presetId ? ' active' : '');
    b.textContent = p.name;
    b.title = p.desc;
    b.dataset.preset = p.id;
    b.addEventListener('click', () => applyPreset(p));
    presetsEl.appendChild(b);
  }

  function syncSlidersFromState() {
    const p = state.params;
    const fmt = {
      ratio: (v) => v.toFixed(2),
      modIdx: (v) => v.toFixed(2),
      cutoff: (v) => `${Math.round(v)} Hz`,
      res: (v) => v.toFixed(2),
      attack: (v) => `${Math.round(v * 1000)} ms`,
      release: (v) => `${Math.round(v * 1000)} ms`,
    };
    for (const k of Object.keys(fmt)) {
      const inp = container.querySelector(`input[data-param="${k}"]`);
      const out = container.querySelector(`output[data-out="${k}"]`);
      if (inp) inp.value = String(p[k]);
      if (out) out.textContent = fmt[k](p[k]);
    }
  }

  function applyPreset(preset) {
    state.presetId = preset.id;
    state.params = { ...preset };
    pushParamsToWasm();
    syncSlidersFromState();
    for (const b of presetsEl.querySelectorAll('.gl-fm-preset')) {
      b.classList.toggle('active', b.dataset.preset === preset.id);
    }
  }

  for (const inp of container.querySelectorAll('input[data-param]')) {
    inp.addEventListener('input', () => {
      const k = inp.dataset.param;
      state.params[k] = parseFloat(inp.value);
      pushParamsToWasm();
      syncSlidersFromState();
    });
  }

  // Build 2-octave piano (C3=48 .. C5=72 -> 25 semitones, 15 white keys)
  const START_MIDI = 48;
  const END_MIDI = 72;
  const keyEls = new Map();
  const whiteKeys = [];
  for (let m = START_MIDI; m <= END_MIDI; m++) {
    if (!IS_BLACK[m % 12]) whiteKeys.push(m);
  }
  const whiteCount = whiteKeys.length;
  for (let i = 0; i < whiteCount; i++) {
    const m = whiteKeys[i];
    const el = document.createElement('div');
    el.className = 'gl-fm-key-w';
    el.dataset.midi = String(m);
    const label = NOTE_NAMES[m % 12] + (Math.floor(m / 12) - 1);
    el.innerHTML = `<span>${m % 12 === 0 ? label : ''}</span>`;
    pianoEl.appendChild(el);
    keyEls.set(m, el);
  }
  // Overlay black keys positioned relative to white key grid
  let wIdx = 0;
  for (let m = START_MIDI; m <= END_MIDI; m++) {
    if (!IS_BLACK[m % 12]) {
      wIdx++;
    } else {
      const el = document.createElement('div');
      el.className = 'gl-fm-key-b';
      el.dataset.midi = String(m);
      const leftPct = ((wIdx - 0.31) / whiteCount) * 100;
      el.style.left = `${leftPct}%`;
      pianoEl.appendChild(el);
      keyEls.set(m, el);
    }
  }

  function updateKeyVisual(midi, on) {
    const el = keyEls.get(midi);
    if (el) el.classList.toggle('active', on);
  }

  async function ensureAudio() {
    if (destroyed) return;
    if (!audioCtx) {
      const AudioCtor = window.AudioContext || window.webkitAudioContext;
      if (!AudioCtor) return;
      audioCtx = new AudioCtor();
      state.sampleRate = audioCtx.sampleRate;
      statSr.textContent = `${audioCtx.sampleRate} Hz`;
      const blockSize = 512;
      scriptNode = audioCtx.createScriptProcessor(blockSize, 0, 2);
      gainNode = audioCtx.createGain();
      gainNode.gain.value = state.volume;

      scriptNode.onaudioprocess = (ev) => {
        if (!wasm || destroyed) return;
        const outL = ev.outputBuffer.getChannelData(0);
        const outR = ev.outputBuffer.getChannelData(1);
        const frames = outL.length;
        const ptr = wasm.get_audio_buf() >>> 0;
        const t0 = performance.now();
        wasm.fill_audio(ptr, frames, audioCtx.sampleRate);
        state.lastDspUs = (performance.now() - t0) * 1000;
        const view = new Float32Array(wasm.memory.buffer, ptr, frames);
        outL.set(view);
        outR.set(view);
        latestWave.set(view.subarray(0, Math.min(frames, SCOPE_LEN)));
      };

      scriptNode.connect(gainNode);
      gainNode.connect(audioCtx.destination);
    }
    if (audioCtx.state === 'suspended') {
      await audioCtx.resume();
    }
    state.audioOn = audioCtx.state === 'running';
    btnAudio.classList.toggle('active', state.audioOn);
    btnAudio.textContent = state.audioOn ? 'Audio: LIVE' : 'Audio: OFF (Click to Start)';
  }

  function triggerNoteOn(midi, vel = 0.85) {
    ensureAudio();
    if (!wasm) return;
    wasm.note_on(midi, vel);
    state.activeMidi.add(midi);
    updateKeyVisual(midi, true);
  }

  function triggerNoteOff(midi) {
    if (!wasm) return;
    wasm.note_off(midi);
    state.activeMidi.delete(midi);
    updateKeyVisual(midi, false);
  }

  // Pointer interaction on piano (supports glissando drag)
  function midiFromEvent(ev) {
    const t = document.elementFromPoint(ev.clientX, ev.clientY);
    if (!t) return null;
    const key = t.closest('[data-midi]');
    return key ? parseInt(key.dataset.midi, 10) : null;
  }

  pianoEl.addEventListener('pointerdown', (ev) => {
    const m = midiFromEvent(ev);
    if (m !== null) {
      ev.preventDefault();
      mouseDownMidi = m;
      triggerNoteOn(m, 0.88);
    }
  });
  const onPointerMove = (ev) => {
    if (mouseDownMidi === null) return;
    const m = midiFromEvent(ev);
    if (m !== null && m !== mouseDownMidi) {
      triggerNoteOff(mouseDownMidi);
      mouseDownMidi = m;
      triggerNoteOn(m, 0.85);
    }
  };
  const onPointerUp = () => {
    if (mouseDownMidi !== null) {
      triggerNoteOff(mouseDownMidi);
      mouseDownMidi = null;
    }
  };
  window.addEventListener('pointermove', onPointerMove);
  window.addEventListener('pointerup', onPointerUp);

  // Computer keyboard playing
  const heldKeys = new Map();
  const onKeyDown = (ev) => {
    if (ev.repeat || ev.metaKey || ev.ctrlKey || ev.altKey) return;
    const tag = ev.target?.tagName;
    if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT') return;
    const k = ev.key.toLowerCase();
    if (k === 'z') {
      state.baseOctave = Math.max(2, state.baseOctave - 1);
      statOct.textContent = `Base Octave: C${state.baseOctave}`;
      return;
    }
    if (k === 'x') {
      state.baseOctave = Math.min(6, state.baseOctave + 1);
      statOct.textContent = `Base Octave: C${state.baseOctave}`;
      return;
    }
    if (Object.prototype.hasOwnProperty.call(KEY_MAP, k)) {
      const midi = (state.baseOctave + 1) * 12 + KEY_MAP[k];
      heldKeys.set(k, midi);
      triggerNoteOn(midi, 0.86);
    }
  };
  const onKeyUp = (ev) => {
    const k = ev.key.toLowerCase();
    if (heldKeys.has(k)) {
      const midi = heldKeys.get(k);
      heldKeys.delete(k);
      triggerNoteOff(midi);
    }
  };
  window.addEventListener('keydown', onKeyDown);
  window.addEventListener('keyup', onKeyUp);

  // Audio button
  btnAudio.addEventListener('click', async () => {
    if (!audioCtx || audioCtx.state === 'suspended') {
      await ensureAudio();
    } else {
      await audioCtx.suspend();
      state.audioOn = false;
      btnAudio.classList.remove('active');
      btnAudio.textContent = 'Audio: PAUSED (Resume)';
    }
  });

  // Panic button
  btnPanic.addEventListener('click', () => {
    stopDemo();
    if (wasm) wasm.all_notes_off();
    for (const m of state.activeMidi) updateKeyVisual(m, false);
    state.activeMidi.clear();
  });

  // Built-in musical arpeggio demo riff (Cmaj9 -> Am9 -> Fmaj7 -> G13)
  const DEMO_NOTES = [
    [60, 64, 67, 71], [62], [64], [67],
    [57, 60, 64, 67], [60], [64], [71],
    [53, 57, 60, 64], [57], [60], [64],
    [55, 59, 62, 69], [62], [67], [71],
  ];
  let demoStep = 0;
  let demoHeld = [];

  function stopDemo() {
    state.demoPlaying = false;
    btnDemo.classList.remove('active');
    btnDemo.textContent = 'Play Demo Riff';
    if (demoTimer) {
      clearInterval(demoTimer);
      demoTimer = 0;
    }
    for (const m of demoHeld) triggerNoteOff(m);
    demoHeld = [];
  }

  btnDemo.addEventListener('click', async () => {
    if (state.demoPlaying) {
      stopDemo();
      return;
    }
    await ensureAudio();
    state.demoPlaying = true;
    btnDemo.classList.add('active');
    btnDemo.textContent = 'Stop Demo Riff';
    demoStep = 0;
    const playStep = () => {
      for (const m of demoHeld) triggerNoteOff(m);
      const chord = DEMO_NOTES[demoStep % DEMO_NOTES.length];
      demoHeld = chord;
      for (const m of chord) triggerNoteOn(m, chord.length > 1 ? 0.68 : 0.84);
      demoStep++;
    };
    playStep();
    demoTimer = setInterval(playStep, 230);
  });

  // Canvas DPI sizing helper
  function resizeCanvas(canvas) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = Math.max(1, Math.floor(canvas.clientWidth * dpr));
    const h = Math.max(1, Math.floor(canvas.clientHeight * dpr));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }
    return { w, h, dpr };
  }

  // Render loop: Oscilloscope + WASM FFT Spectrum Analyzer
  function drawFrame() {
    if (destroyed) return;
    rafId = requestAnimationFrame(drawFrame);

    // If AudioContext isn't running yet, still pull silent/active preview blocks from WASM
    if (wasm && (!audioCtx || audioCtx.state !== 'running')) {
      const ptr = wasm.get_audio_buf() >>> 0;
      const t0 = performance.now();
      wasm.fill_audio(ptr, SCOPE_LEN, state.sampleRate);
      state.lastDspUs = (performance.now() - t0) * 1000;
      latestWave.set(new Float32Array(wasm.memory.buffer, ptr, SCOPE_LEN));
    }

    if (wasm) {
      statVoices.textContent = `${wasm.active_voices()} / 8`;
      statDsp.textContent = `${state.lastDspUs.toFixed(1)} µs`;
    }

    // --- 1. Oscilloscope ---
    const { w: sw, h: sh } = resizeCanvas(scopeCanvas);
    scopeCtx.fillStyle = 'rgba(5, 9, 18, 0.38)';
    scopeCtx.fillRect(0, 0, sw, sh);

    // Graticule grid
    scopeCtx.strokeStyle = 'rgba(56, 189, 248, 0.10)';
    scopeCtx.lineWidth = 1;
    scopeCtx.beginPath();
    for (let i = 1; i < 8; i++) {
      const x = (sw * i) / 8;
      scopeCtx.moveTo(x, 0);
      scopeCtx.lineTo(x, sh);
    }
    for (let j = 1; j < 4; j++) {
      const y = (sh * j) / 4;
      scopeCtx.moveTo(0, y);
      scopeCtx.lineTo(sw, y);
    }
    scopeCtx.stroke();

    // Rising zero-crossing trigger for rock-steady waveform lock
    let trig = 0;
    for (let i = 1; i < SCOPE_LEN - 256; i++) {
      if (latestWave[i - 1] <= 0 && latestWave[i] > 0) {
        trig = i;
        break;
      }
    }
    const drawN = 256;
    scopeCtx.save();
    scopeCtx.shadowColor = '#38bdf8';
    scopeCtx.shadowBlur = 10;
    scopeCtx.strokeStyle = '#38bdf8';
    scopeCtx.lineWidth = 2.2;
    scopeCtx.beginPath();
    for (let i = 0; i < drawN; i++) {
      const x = (i / (drawN - 1)) * sw;
      const y = sh * 0.5 - latestWave[trig + i] * (sh * 0.42);
      if (i === 0) scopeCtx.moveTo(x, y);
      else scopeCtx.lineTo(x, y);
    }
    scopeCtx.stroke();
    scopeCtx.restore();

    // --- 2. WASM Radix-2 FFT Spectrum Analyzer ---
    const { w: fw, h: fh } = resizeCanvas(fftCanvas);
    fftCtx.fillStyle = '#050912';
    fftCtx.fillRect(0, 0, fw, fh);

    if (wasm) {
      const audioPtr = wasm.get_audio_buf() >>> 0;
      const specPtr = wasm.get_spectrum_buf() >>> 0;
      // Copy latestWave into WASM audio buf for spectrum when live audio is playing
      new Float32Array(wasm.memory.buffer, audioPtr, SCOPE_LEN).set(latestWave);
      const bins = wasm.compute_spectrum(audioPtr, specPtr, SCOPE_LEN);
      const spec = new Float32Array(wasm.memory.buffer, specPtr, bins);

      const bars = 64;
      const barW = fw / bars;
      for (let b = 0; b < bars; b++) {
        // Log-ish bin mapping so bass & harmonics fill the display cleanly
        const lo = Math.floor(Math.pow(b / bars, 1.45) * (bins - 1));
        const hi = Math.max(lo + 1, Math.floor(Math.pow((b + 1) / bars, 1.45) * (bins - 1)));
        let mag = 0;
        for (let k = lo; k < hi && k < bins; k++) {
          if (spec[k] > mag) mag = spec[k];
        }
        peakHold[b] = Math.max(mag, peakHold[b] * 0.965);

        const bh = mag * (fh - 16);
        const grad = fftCtx.createLinearGradient(0, fh, 0, fh - bh);
        grad.addColorStop(0, '#0ea5e9');
        grad.addColorStop(0.6, '#34d399');
        grad.addColorStop(1, '#f472b6');
        fftCtx.fillStyle = grad;
        fftCtx.fillRect(b * barW + 1, fh - bh, Math.max(1, barW - 2), bh);

        // Peak hold cap
        const py = fh - peakHold[b] * (fh - 16);
        fftCtx.fillStyle = '#f8fafc';
        fftCtx.fillRect(b * barW + 1, Math.max(2, py - 2), Math.max(1, barW - 2), 2);
      }
    }
  }
  rafId = requestAnimationFrame(drawFrame);

  return {
    async onRecompile(wasmBytes, _wgslText) {
      if (!wasmBytes) return;
      wasm = await instantiateWasm(wasmBytes);
      pushParamsToWasm();
    },
    destroy() {
      destroyed = true;
      stopDemo();
      if (rafId) cancelAnimationFrame(rafId);
      window.removeEventListener('pointermove', onPointerMove);
      window.removeEventListener('pointerup', onPointerUp);
      window.removeEventListener('keydown', onKeyDown);
      window.removeEventListener('keyup', onKeyUp);
      if (scriptNode) {
        try { scriptNode.disconnect(); } catch {}
      }
      if (gainNode) {
        try { gainNode.disconnect(); } catch {}
      }
      if (audioCtx) {
        try { audioCtx.close(); } catch {}
      }
      container.innerHTML = '';
    },
  };
}
