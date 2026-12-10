// Web Worker host for the self-hosted Glorious compiler (`gloriousc.wasm`).
// Uses 100% relative asset URLs via `new URL(..., import.meta.url)` so the site
// works on any subpath (e.g., GitHub Pages `/<repo>/`, local dev, CDN).

const dec = new TextDecoder("utf-8");
const enc = new TextEncoder();

function formatSpirvSummary(bytes) {
  const n = bytes.length;
  const words = Math.floor(n / 4);
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const magic = words > 0 ? dv.getUint32(0, true) : 0;
  const verWord = words > 1 ? dv.getUint32(4, true) : 0;
  const major = (verWord >>> 16) & 0xff;
  const minor = (verWord >>> 8) & 0xff;
  const gen = words > 2 ? dv.getUint32(8, true) : 0;
  const bound = words > 3 ? dv.getUint32(12, true) : 0;
  const lines = [
    `; Glorious Stage 2 SPIR-V Binary (${n} bytes, ${words} words)`,
    `; Magic      : 0x${magic.toString(16).padStart(8, "0")}`,
    `; Version    : ${major}.${minor}`,
    `; Generator  : 0x${gen.toString(16).padStart(8, "0")}`,
    `; ID Bound   : ${bound}`,
    ""
  ];
  const previewWords = Math.min(words, 256);
  for (let i = 0; i < previewWords; i += 8) {
    const chunk = [];
    for (let j = i; j < Math.min(i + 8, previewWords); j++) {
      chunk.push("0x" + dv.getUint32(j * 4, true).toString(16).padStart(8, "0"));
    }
    lines.push(`${(i * 4).toString(16).padStart(6, "0")}: ${chunk.join(" ")}`);
  }
  if (words > previewWords) {
    lines.push(`... (${words - previewWords} more 32-bit words)`);
  }
  return lines.join("\n");
}

function safeParseJson(str, fallback) {
  if (!str) return fallback;
  try {
    return JSON.parse(str);
  } catch {
    return fallback;
  }
}

/**
 * Instantiate `gloriousc.wasm` and populate its in-memory VFS with zero OS syscalls.
 * Exported so Node.js (`compiler-api.js` fallback) and the Web Worker share the exact same runtime.
 */
export async function createCompilerCore(wasmBytes, vfsMap) {
  const t0 = performance.now();
  let mem = null;
  let stderrBuf = "";

  const imports = {
    wasi_snapshot_preview1: {
      fd_write(fd, iovs, iovsLen, nwrittenPtr) {
        const dv = new DataView(mem.buffer);
        const u8 = new Uint8Array(mem.buffer);
        let total = 0;
        for (let i = 0; i < iovsLen; i++) {
          const ptr = dv.getUint32(iovs + i * 8, true);
          const len = dv.getUint32(iovs + i * 8 + 4, true);
          if (fd === 2 && len > 0) {
            stderrBuf += dec.decode(u8.subarray(ptr, ptr + len));
          }
          total += len;
        }
        dv.setUint32(nwrittenPtr, total, true);
        return 0;
      }
    }
  };

  const { instance } = await WebAssembly.instantiate(wasmBytes, imports);
  const ex = instance.exports;
  mem = ex.memory;

  function writeBytes(bytes) {
    const len = bytes.length;
    const ptr = ex.web_alloc(len > 0 ? len : 1) >>> 0;
    if (len > 0) {
      new Uint8Array(mem.buffer, ptr, len).set(bytes);
    }
    return { ptr, len };
  }

  function writeStr(str) {
    return writeBytes(enc.encode(str));
  }

  function readResultBytes() {
    const ptr = ex.web_result_ptr() >>> 0;
    const len = ex.web_result_len() >>> 0;
    if (len === 0) return new Uint8Array(0);
    return new Uint8Array(mem.buffer.slice(ptr, ptr + len));
  }

  function readResultStr() {
    return dec.decode(readResultBytes());
  }

  function readJsonStr() {
    if (typeof ex.web_json_ptr !== "function") return "";
    const ptr = ex.web_json_ptr() >>> 0;
    const len = ex.web_json_len() >>> 0;
    if (len === 0) return "";
    return dec.decode(new Uint8Array(mem.buffer, ptr, len));
  }

  // Populate the in-memory library VFS once at startup.
  ex.web_vfs_reset();
  let fileCount = 0;
  for (const [relPath, content] of Object.entries(vfsMap)) {
    const p = writeStr(relPath);
    const d = typeof content === "string" ? writeStr(content) : writeBytes(content);
    ex.web_vfs_put(p.ptr, p.len, d.ptr, d.len);
    ex.web_free(p.ptr);
    ex.web_free(d.ptr);
    fileCount++;
  }

  const initMs = Math.round((performance.now() - t0) * 10) / 10;

  return {
    meta: { fileCount, initMs, wasmBytes: wasmBytes.byteLength },

    putFile(relPath, content) {
      const p = writeStr(relPath);
      const d = typeof content === "string" ? writeStr(content) : writeBytes(content);
      ex.web_vfs_put(p.ptr, p.len, d.ptr, d.len);
      ex.web_free(p.ptr);
      ex.web_free(d.ptr);
    },

    check(source) {
      const start = performance.now();
      stderrBuf = "";
      const s = writeStr(source);
      const status = ex.web_check(s.ptr, s.len);
      ex.web_free(s.ptr);
      const diagnostics = readResultStr();
      const errors = safeParseJson(readJsonStr(), []);
      const timeMs = Math.round((performance.now() - start) * 10) / 10;
      return { ok: status === 0, diagnostics, errors, timeMs };
    },

    compileWasm(source) {
      const start = performance.now();
      stderrBuf = "";
      const s = writeStr(source);
      const status = ex.web_compile_wasm(s.ptr, s.len);
      ex.web_free(s.ptr);
      const timeMs = Math.round((performance.now() - start) * 10) / 10;
      if (status === 0) {
        return { ok: true, wasmBytes: readResultBytes(), diagnostics: "", timeMs };
      }
      return { ok: false, wasmBytes: new Uint8Array(0), diagnostics: readResultStr(), timeMs };
    },

    compileTarget(source, target) {
      const start = performance.now();
      stderrBuf = "";
      const s = writeStr(source);
      const t = writeStr(target);
      const status = ex.web_compile_target(s.ptr, s.len, t.ptr, t.len);
      ex.web_free(s.ptr);
      ex.web_free(t.ptr);
      const timeMs = Math.round((performance.now() - start) * 10) / 10;
      if (status === 0) {
        if (target === "spirv") {
          const bytes = readResultBytes();
          return { ok: true, output: formatSpirvSummary(bytes), bytes, diagnostics: "", timeMs };
        }
        return { ok: true, output: readResultStr(), diagnostics: "", timeMs };
      }
      return { ok: false, output: "", diagnostics: readResultStr(), timeMs };
    },

    gpuInspect(source, arch = "sm_86") {
      const start = performance.now();
      stderrBuf = "";
      const s = writeStr(source);
      const a = writeStr(arch || "sm_86");
      const status = ex.web_gpu_inspect(s.ptr, s.len, a.ptr, a.len);
      ex.web_free(s.ptr);
      ex.web_free(a.ptr);
      const timeMs = Math.round((performance.now() - start) * 10) / 10;
      if (status === 0) {
        const report = readResultStr();
        const json = safeParseJson(readJsonStr(), undefined);
        return { ok: true, report, json, diagnostics: "", timeMs };
      }
      return { ok: false, report: "", diagnostics: readResultStr(), timeMs };
    }
  };
}

// Worker runtime (only activates inside a DedicatedWorkerGlobalScope).
if (typeof self !== "undefined" && typeof self.postMessage === "function" && typeof window === "undefined") {
  let assetsPromise = null;
  let corePromise = null;

  function ensureAssets() {
    if (!assetsPromise) {
      assetsPromise = (async () => {
        const wasmUrl = new URL("./gloriousc.wasm", import.meta.url);
        const vfsUrl = new URL("./library-vfs.json", import.meta.url);
        const [wasmRes, vfsRes] = await Promise.all([fetch(wasmUrl), fetch(vfsUrl)]);
        if (!wasmRes.ok) throw new Error(`Failed to fetch ${wasmUrl}: HTTP ${wasmRes.status}`);
        if (!vfsRes.ok) throw new Error(`Failed to fetch ${vfsUrl}: HTTP ${vfsRes.status}`);
        const [wasmBuf, vfsMap] = await Promise.all([wasmRes.arrayBuffer(), vfsRes.json()]);
        return { wasmBytes: new Uint8Array(wasmBuf), vfsMap };
      })();
    }
    return assetsPromise;
  }

  function ensureCore() {
    if (!corePromise) {
      corePromise = (async () => {
        const { wasmBytes, vfsMap } = await ensureAssets();
        return createCompilerCore(wasmBytes, vfsMap);
      })();
    }
    return corePromise;
  }

  self.addEventListener("message", async (ev) => {
    const { id, op, payload } = ev.data || {};
    try {
      const core = await ensureCore();
      let result;
      const transfer = [];
      if (op === "ready") {
        result = { ok: true, ...core.meta };
      } else if (op === "check") {
        result = core.check(payload.source);
      } else if (op === "compileWasm") {
        result = core.compileWasm(payload.source);
        if (result.wasmBytes && result.wasmBytes.buffer) {
          transfer.push(result.wasmBytes.buffer);
        }
      } else if (op === "compileTarget") {
        result = core.compileTarget(payload.source, payload.target);
        if (result.bytes && result.bytes.buffer) {
          transfer.push(result.bytes.buffer);
        }
      } else if (op === "gpuInspect") {
        result = core.gpuInspect(payload.source, payload.arch);
      } else if (op === "putFile") {
        core.putFile(payload.path, payload.content);
        result = { ok: true };
      } else {
        throw new Error(`Unknown compiler worker op: ${op}`);
      }
      self.postMessage({ id, result }, transfer);
    } catch (err) {
      // A WASM trap (e.g. stack overflow or OOB on huge inputs) can leave
      // linear memory / stack pointers corrupted; drop the instance so the next
      // request cleanly re-instantiates from cached bytes.
      corePromise = null;
      self.postMessage({ id, error: err instanceof Error ? err.message : String(err) });
    }
  });
}
