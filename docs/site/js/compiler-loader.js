// Graceful dynamic loader for the in-browser Glorious compiler (`./compiler/compiler-api.js`)
// Contract: gloriousCompiler = { ready(), check(src), compileWasm(src), compileTarget(src, target), gpuInspect(src, arch) }

const cache = new Map();

function makeFallbackCompiler(reason) {
  const unavailable = async () => ({
    ok: false,
    unavailable: true,
    diagnostics: `Note: In-browser compiler (gloriousc.wasm) is not loaded (${reason}).\nShowing precompiled output where available. Build docs/site/compiler/ or merge Track S1 for live in-browser compilation.`,
    output: '',
    wasm: null,
  });
  return {
    available: false,
    reason,
    async ready() { return false; },
    check: unavailable,
    compileWasm: unavailable,
    compileTarget: unavailable,
    gpuInspect: unavailable,
  };
}

function updatePill(state, label) {
  const pills = document.querySelectorAll('[data-compiler-pill]');
  for (const pill of pills) {
    pill.setAttribute('data-state', state);
    const textEl = pill.querySelector('[data-compiler-pill-text]');
    if (textEl) textEl.textContent = label;
  }
}

export async function loadGloriousCompiler(basePrefix = '.') {
  const cleanPrefix = basePrefix.replace(/\/+$/, '');
  const moduleUrl = new URL(`${cleanPrefix}/compiler/compiler-api.js`, window.location.href).href;

  if (cache.has(moduleUrl)) {
    return cache.get(moduleUrl);
  }

  updatePill('loading', 'Loading gloriousc.wasm…');

  const promise = (async () => {
    try {
      const mod = await import(moduleUrl);
      const api = mod.gloriousCompiler || mod.default || mod;
      if (!api || typeof api.check !== 'function') {
        throw new Error('compiler-api.js did not export gloriousCompiler');
      }

      if (typeof api.ready === 'function') {
        await api.ready();
      }

      const wrapped = {
        available: true,
        raw: api,
        ready: () => (typeof api.ready === 'function' ? api.ready() : Promise.resolve(true)),
        check: (src) => api.check(src),
        compileWasm: (src) => api.compileWasm(src),
        compileTarget: (src, target) => api.compileTarget(src, target),
        gpuInspect: (src, arch = 'sm_86') =>
          typeof api.gpuInspect === 'function'
            ? api.gpuInspect(src, arch)
            : api.compileTarget(src, `gpu-inspect:${arch}`),
      };

      updatePill('ready', 'gloriousc.wasm Ready');
      return wrapped;
    } catch (err) {
      const msg = err && err.message ? err.message : String(err);
      updatePill('unavailable', 'Precompiled Mode');
      return makeFallbackCompiler(msg);
    }
  })();

  cache.set(moduleUrl, promise);
  return promise;
}

// Helpers to normalize compiler return values regardless of shape
export function extractDiagnostics(res) {
  if (res == null) return '';
  if (typeof res === 'string') return res;
  if (typeof res.diagnostics === 'string') return res.diagnostics;
  if (Array.isArray(res.diagnostics)) return res.diagnostics.join('\n');
  if (typeof res.stderr === 'string' && res.stderr) return res.stderr;
  if (typeof res.error === 'string') return res.error;
  return '';
}

export function extractTextOutput(res) {
  if (res == null) return '';
  if (typeof res === 'string') return res;
  if (typeof res.output === 'string') return res.output;
  if (typeof res.code === 'string') return res.code;
  if (typeof res.text === 'string') return res.text;
  if (typeof res.ir === 'string') return res.ir;
  if (typeof res.report === 'string') return res.report;
  return '';
}

export function extractWasmBytes(res) {
  if (!res) return null;
  if (res instanceof Uint8Array) return res.length > 0 ? res : null;
  if (res instanceof ArrayBuffer) return res.byteLength > 0 ? new Uint8Array(res) : null;
  if (res.wasmBytes instanceof Uint8Array) return res.wasmBytes.length > 0 ? res.wasmBytes : null;
  if (res.wasmBytes instanceof ArrayBuffer) return res.wasmBytes.byteLength > 0 ? new Uint8Array(res.wasmBytes) : null;
  if (res.wasm instanceof Uint8Array) return res.wasm.length > 0 ? res.wasm : null;
  if (res.wasm instanceof ArrayBuffer) return res.wasm.byteLength > 0 ? new Uint8Array(res.wasm) : null;
  if (res.bytes instanceof Uint8Array) return res.bytes.length > 0 ? res.bytes : null;
  if (res.bytes instanceof ArrayBuffer) return res.bytes.byteLength > 0 ? new Uint8Array(res.bytes) : null;
  if (res.binary instanceof Uint8Array) return res.binary.length > 0 ? res.binary : null;
  return null;
}

export function isCompileOk(res) {
  if (!res) return false;
  if (res instanceof Uint8Array || res instanceof ArrayBuffer) return true;
  if (typeof res === 'string') return !/^Error\b/m.test(res);
  if (typeof res.ok === 'boolean') return res.ok;
  if (typeof res.success === 'boolean') return res.success;
  if (extractWasmBytes(res)) return true;
  if (extractDiagnostics(res).trim().length > 0 && !extractTextOutput(res)) return false;
  return true;
}
