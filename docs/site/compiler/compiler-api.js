// High-level JavaScript API for the in-browser self-hosted Glorious compiler.
//
// In browsers, all compilation runs off the main thread in `worker.js` using
// 100% relative URLs (`new URL("./worker.js", import.meta.url)`).
// In Node.js (e.g., tests & SSG tools), it automatically falls back to direct
// in-process instantiation of `gloriousc.wasm` + `library-vfs.json`.

let workerInstance = null;
let directCorePromise = null;
let nextId = 1;
const pending = new Map();

function hasBrowserWorker() {
  return typeof Worker === "function" && typeof window !== "undefined";
}

function getWorker() {
  if (!workerInstance) {
    workerInstance = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
    workerInstance.addEventListener("message", (ev) => {
      const { id, result, error } = ev.data || {};
      const entry = pending.get(id);
      if (!entry) return;
      pending.delete(id);
      if (error !== undefined) entry.reject(new Error(error));
      else entry.resolve(result);
    });
    workerInstance.addEventListener("error", (ev) => {
      const err = new Error(ev.message || "Glorious compiler Web Worker error");
      for (const [, entry] of pending) entry.reject(err);
      pending.clear();
    });
  }
  return workerInstance;
}

function callWorker(op, payload = {}) {
  return new Promise((resolve, reject) => {
    const id = nextId++;
    pending.set(id, { resolve, reject });
    getWorker().postMessage({ id, op, payload });
  });
}

async function getDirectCore() {
  if (!directCorePromise) {
    directCorePromise = (async () => {
      const { createCompilerCore } = await import(new URL("./worker.js", import.meta.url));
      const wasmUrl = new URL("./gloriousc.wasm", import.meta.url);
      const vfsUrl = new URL("./library-vfs.json", import.meta.url);
      if (wasmUrl.protocol === "file:") {
        const fs = await import("node:fs/promises");
        const [wasmBuf, vfsText] = await Promise.all([
          fs.readFile(wasmUrl),
          fs.readFile(vfsUrl, "utf8")
        ]);
        return createCompilerCore(new Uint8Array(wasmBuf), JSON.parse(vfsText));
      }
      const [wasmRes, vfsRes] = await Promise.all([fetch(wasmUrl), fetch(vfsUrl)]);
      const [wasmBuf, vfsMap] = await Promise.all([wasmRes.arrayBuffer(), vfsRes.json()]);
      return createCompilerCore(new Uint8Array(wasmBuf), vfsMap);
    })();
  }
  return directCorePromise;
}

export const gloriousCompiler = {
  async ready() {
    if (hasBrowserWorker()) return callWorker("ready");
    const core = await getDirectCore();
    return { ok: true, ...core.meta };
  },

  async check(source) {
    if (hasBrowserWorker()) return callWorker("check", { source });
    const core = await getDirectCore();
    return core.check(source);
  },

  async compileWasm(source) {
    if (hasBrowserWorker()) return callWorker("compileWasm", { source });
    const core = await getDirectCore();
    return core.compileWasm(source);
  },

  async compileTarget(source, target) {
    if (hasBrowserWorker()) return callWorker("compileTarget", { source, target });
    const core = await getDirectCore();
    return core.compileTarget(source, target);
  },

  async gpuInspect(source, arch = "sm_86") {
    if (hasBrowserWorker()) return callWorker("gpuInspect", { source, arch });
    const core = await getDirectCore();
    return core.gpuInspect(source, arch);
  }
};

/**
 * Lightweight zero-dependency WASI runner for executing user-compiled Glorious `.wasm` binaries
 * in browsers or Node.js, capturing stdout/stderr and exit code.
 */
export async function runCompiledWasm(wasmBytes, { args = ["main.wasm"] } = {}) {
  const dec = new TextDecoder("utf-8");
  const enc = new TextEncoder();
  let mem = null;
  let stdout = "";
  let stderr = "";
  let exitCode = 0;

  class WasiExit extends Error {
    constructor(code) {
      super(`proc_exit(${code})`);
      this.code = code;
    }
  }

  const wasi = {
    fd_write(fd, iovs, iovsLen, nwrittenPtr) {
      const dv = new DataView(mem.buffer);
      const u8 = new Uint8Array(mem.buffer);
      let total = 0;
      for (let i = 0; i < iovsLen; i++) {
        const ptr = dv.getUint32(iovs + i * 8, true);
        const len = dv.getUint32(iovs + i * 8 + 4, true);
        const text = dec.decode(u8.subarray(ptr, ptr + len));
        if (fd === 1) stdout += text;
        else if (fd === 2) stderr += text;
        total += len;
      }
      dv.setUint32(nwrittenPtr, total, true);
      return 0;
    },
    fd_read(_fd, _iovs, _len, nreadPtr) {
      new DataView(mem.buffer).setUint32(nreadPtr, 0, true);
      return 0;
    },
    proc_exit(code) {
      exitCode = code | 0;
      throw new WasiExit(exitCode);
    },
    clock_time_get(clk, _prec, outPtr) {
      const ns = clk === 0
        ? BigInt(Date.now()) * 1000000n
        : BigInt(Math.round(performance.now() * 1e6));
      new DataView(mem.buffer).setBigUint64(outPtr, ns, true);
      return 0;
    },
    random_get(buf, len) {
      const sl = new Uint8Array(mem.buffer, buf, len);
      if (typeof crypto !== "undefined" && crypto.getRandomValues) {
        crypto.getRandomValues(sl);
      } else {
        for (let i = 0; i < len; i++) sl[i] = (i * 37 + 13) & 255;
      }
      return 0;
    },
    args_sizes_get(argcPtr, bufSizePtr) {
      const dv = new DataView(mem.buffer);
      let sz = 0;
      for (const a of args) sz += enc.encode(a).length + 1;
      dv.setUint32(argcPtr, args.length, true);
      dv.setUint32(bufSizePtr, sz, true);
      return 0;
    },
    args_get(argvPtr, argvBufPtr) {
      const dv = new DataView(mem.buffer);
      const u8 = new Uint8Array(mem.buffer);
      let off = argvBufPtr;
      for (let i = 0; i < args.length; i++) {
        dv.setUint32(argvPtr + i * 4, off, true);
        const b = enc.encode(args[i]);
        u8.set(b, off);
        u8[off + b.length] = 0;
        off += b.length + 1;
      }
      return 0;
    }
  };

  const t0 = performance.now();
  const { instance } = await WebAssembly.instantiate(wasmBytes, { wasi_snapshot_preview1: wasi });
  mem = instance.exports.memory;
  if (typeof instance.exports._start === "function") {
    try {
      instance.exports._start();
    } catch (e) {
      if (!(e instanceof WasiExit)) throw e;
    }
  }
  const timeMs = Math.round((performance.now() - t0) * 10) / 10;
  return { stdout, stderr, exitCode, exports: instance.exports, timeMs };
}
