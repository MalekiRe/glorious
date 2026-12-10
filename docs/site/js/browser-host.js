// Shared Glorious Browser Host Runtime (`wasi_snapshot_preview1` + `glorious_browser`)
// Compatible with `std::browser::run_browser_host` (fd=100 framed binary RPC)
// and direct `glorious_browser` WASM host imports for micro-examples and flagships.

const textDecoder = new TextDecoder('utf-8');
const textEncoder = new TextEncoder();
export const FD_BROWSER_RPC = 100;

function toUint8(v) {
  if (v instanceof Uint8Array) return v;
  if (v instanceof ArrayBuffer) return new Uint8Array(v);
  if (ArrayBuffer.isView(v)) return new Uint8Array(v.buffer, v.byteOffset, v.byteLength);
  if (typeof v === 'string') return textEncoder.encode(v);
  return new Uint8Array(0);
}

function encodeRpcResp(status, val0, val1, bodyBytes) {
  const body = toUint8(bodyBytes);
  const out = new Uint8Array(16 + body.length);
  const dv = new DataView(out.buffer);
  dv.setInt32(0, status | 0, true);
  dv.setUint32(4, val0 >>> 0, true);
  dv.setUint32(8, val1 >>> 0, true);
  dv.setUint32(12, body.length >>> 0, true);
  if (body.length > 0) out.set(body, 16);
  return out;
}

function rgbaToCss(rgba) {
  const u = rgba >>> 0;
  const r = (u >>> 24) & 255;
  const g = (u >>> 16) & 255;
  const b = (u >>> 8) & 255;
  const a = (u & 255) / 255;
  return `rgba(${r},${g},${b},${a.toFixed(3)})`;
}

export function createBrowserHost(options = {}) {
  let mem = null;
  let rawExports = null;
  let stdoutBuf = '';
  let stderrBuf = '';
  let sleptMs = 0;
  let gpuDevice = options.gpuDevice || null;
  let canvasEl = options.canvas || null;
  const webgpuLog = [];

  // Console sinks
  const customPrint = options.onPrint || options.onStdout || options.log || null;
  const customError = options.onError || options.onStderr || null;

  const emitPrint = (chunk) => {
    stdoutBuf += chunk;
    if (customPrint) { customPrint(chunk); return; }
    if (options.quiet) return;
    if (typeof process !== 'undefined' && process.stdout) process.stdout.write(chunk);
    else console.log(chunk.replace(/\n$/, ''));
  };

  const emitError = (chunk) => {
    stderrBuf += chunk;
    if (customError) { customError(chunk); return; }
    if (options.quiet) return;
    if (typeof process !== 'undefined' && process.stderr) process.stderr.write(chunk);
    else console.error(chunk.replace(/\n$/, ''));
  };

  // Stdin & argv & env
  let stdinBytes = typeof options.stdin === 'function' ? new Uint8Array(0) : toUint8(options.stdin || '');
  let stdinOff = 0;
  const argv = Array.isArray(options.args) ? options.args.map(String) : ['glorious-browser'];
  const envEntries = [];
  if (options.env && typeof options.env === 'object') {
    for (const [k, v] of Object.entries(options.env)) {
      envEntries.push(`${k}=${v}`);
    }
  }

  // Virtual FS
  const fsMap = new Map();
  const fsDirs = new Set(['/']);
  if (options.fs instanceof Map) {
    for (const [k, v] of options.fs.entries()) fsMap.set(String(k), toUint8(v));
  } else if (options.fs && typeof options.fs === 'object') {
    for (const k of Object.keys(options.fs)) fsMap.set(k, toUint8(options.fs[k]));
  }

  // Storage (localStorage in browser or in-memory Map)
  let webStorage = null;
  if (!options.storage && typeof globalThis.window !== 'undefined') {
    try { if (globalThis.window.localStorage) webStorage = globalThis.window.localStorage; } catch (_) {}
  }
  const hasWebStorage = webStorage !== null;
  const storageMap = new Map();
  if (options.storage instanceof Map) {
    for (const [k, v] of options.storage.entries()) storageMap.set(String(k), String(v));
  } else if (options.storage && typeof options.storage === 'object' && typeof options.storage.getItem !== 'function') {
    for (const k of Object.keys(options.storage)) storageMap.set(k, String(options.storage[k]));
  }

  const storageGet = (k) => {
    if (options.storage && typeof options.storage.getItem === 'function') return options.storage.getItem(k);
    if (hasWebStorage) return webStorage.getItem(k);
    return storageMap.has(k) ? storageMap.get(k) : null;
  };
  const storageSet = (k, v) => {
    if (options.storage && typeof options.storage.setItem === 'function') { options.storage.setItem(k, v); return; }
    if (hasWebStorage) { webStorage.setItem(k, v); return; }
    storageMap.set(k, v);
  };
  const storageDel = (k) => {
    if (options.storage && typeof options.storage.removeItem === 'function') { options.storage.removeItem(k); return; }
    if (hasWebStorage) { webStorage.removeItem(k); return; }
    storageMap.delete(k);
  };

  // DOM & Canvas 2D
  const domElements = (options.dom && options.dom.elements instanceof Map) ? options.dom.elements : new Map();
  const canvasOps = (options.dom && Array.isArray(options.dom.canvasOps)) ? options.dom.canvasOps : [];
  const hasDocument = !options.dom && typeof globalThis.document !== 'undefined' && typeof globalThis.document.querySelector === 'function';

  const get2dCtx = (selector) => {
    if (selector && hasDocument) {
      const el = globalThis.document.querySelector(selector);
      if (el && typeof el.getContext === 'function') return el.getContext('2d');
    }
    if (canvasEl && typeof canvasEl.getContext === 'function') return canvasEl.getContext('2d');
    return null;
  };

  const domSetText = (sel, txt) => {
    if (options.dom && typeof options.dom.setText === 'function') { options.dom.setText(sel, txt); return true; }
    if (hasDocument) {
      const el = globalThis.document.querySelector(sel);
      if (!el) return false;
      el.textContent = txt;
      return true;
    }
    domElements.set(sel, txt);
    return true;
  };

  const domGetText = (sel) => {
    if (options.dom && typeof options.dom.getText === 'function') return options.dom.getText(sel);
    if (hasDocument) {
      const el = globalThis.document.querySelector(sel);
      return el ? String(el.textContent || '') : null;
    }
    return domElements.has(sel) ? domElements.get(sel) : null;
  };

  const domAppendHtml = (sel, html) => {
    if (options.dom && typeof options.dom.appendHtml === 'function') { options.dom.appendHtml(sel, html); return true; }
    if (hasDocument) {
      const el = globalThis.document.querySelector(sel);
      if (!el) return false;
      el.insertAdjacentHTML('beforeend', html);
      return true;
    }
    domElements.set(sel, (domElements.get(sel) || '') + html);
    return true;
  };

  const canvasDrawRect = (sel, x, y, w, h, color) => {
    const op = { selector: sel, x, y, w, h, color };
    canvasOps.push(op);
    if (options.dom && typeof options.dom.drawRect === 'function') { options.dom.drawRect(op); return true; }
    const ctx = get2dCtx(sel);
    if (ctx) {
      ctx.fillStyle = color;
      ctx.fillRect(x, y, w, h);
      return true;
    }
    return !hasDocument;
  };

  // WebGPU dispatch helper
  const dispatchWebGpu = ({ wgsl, entry, workgroupsX, input, outLen }) => {
    let outBytes;
    if (typeof options.webgpu === 'function') {
      outBytes = toUint8(options.webgpu({ wgsl, entry, workgroupsX, input, outLen, device: gpuDevice }));
    } else {
      outBytes = new Uint8Array(outLen);
      outBytes.set(input.subarray(0, Math.min(input.length, outLen)));
    }
    webgpuLog.push({ wgsl, entry, workgroupsX, inputLen: input.length, outputLen: outBytes.length });
    return outBytes;
  };

  // Framed Binary RPC for fd=100 (`std::browser`)
  let rpcResp = new Uint8Array(0);
  let rpcOff = 0;

  function handleBrowserRpc(reqBytes) {
    if (reqBytes.length < 28) return encodeRpcResp(22, 0, 0, 'truncated rpc header');
    const dv = new DataView(reqBytes.buffer, reqBytes.byteOffset, reqBytes.byteLength);
    const op = dv.getUint32(0, true);
    const arg0 = dv.getUint32(4, true);
    const arg1 = dv.getUint32(8, true);
    const len0 = dv.getUint32(16, true);
    const len1 = dv.getUint32(20, true);
    const len2 = dv.getUint32(24, true);
    const p0 = reqBytes.subarray(28, 28 + len0);
    const p1 = reqBytes.subarray(28 + len0, 28 + len0 + len1);
    const p2 = reqBytes.subarray(28 + len0 + len1, 28 + len0 + len1 + len2);

    try {
      // Virtual FS (1..9)
      if (op === 1) {
        const path = textDecoder.decode(p0);
        if (!fsMap.has(path)) return encodeRpcResp(2, 0, 0, '');
        return encodeRpcResp(0, 0, 0, fsMap.get(path));
      } else if (op === 2) {
        fsMap.set(textDecoder.decode(p0), p1.slice());
        return encodeRpcResp(0, 0, 0, '');
      } else if (op === 3) {
        const path = textDecoder.decode(p0);
        const prev = fsMap.get(path) || new Uint8Array(0);
        const merged = new Uint8Array(prev.length + p1.length);
        merged.set(prev, 0);
        merged.set(p1, prev.length);
        fsMap.set(path, merged);
        return encodeRpcResp(0, 0, 0, '');
      } else if (op === 4) {
        return fsMap.delete(textDecoder.decode(p0)) ? encodeRpcResp(0, 0, 0, '') : encodeRpcResp(2, 0, 0, '');
      } else if (op === 5) {
        let dir = textDecoder.decode(p0);
        if (dir.length > 0 && !dir.endsWith('/')) dir += '/';
        const names = [];
        for (const k of fsMap.keys()) {
          if (k.startsWith(dir)) {
            const rest = k.slice(dir.length);
            if (rest.length > 0 && !rest.includes('/')) names.push(rest);
          }
        }
        return encodeRpcResp(0, names.length, 0, names.join('\n'));
      } else if (op === 6) {
        const path = textDecoder.decode(p0);
        if (fsDirs.has(path)) return encodeRpcResp(0, 1, 0, '');
        if (fsMap.has(path)) return encodeRpcResp(0, 0, 0, '');
        return encodeRpcResp(2, 0, 0, '');
      } else if (op === 7) {
        fsDirs.add(textDecoder.decode(p0));
        return encodeRpcResp(0, 0, 0, '');
      } else if (op === 8) {
        return fsDirs.delete(textDecoder.decode(p0)) ? encodeRpcResp(0, 0, 0, '') : encodeRpcResp(2, 0, 0, '');
      } else if (op === 9) {
        const from = textDecoder.decode(p0);
        const to = textDecoder.decode(p1);
        if (!fsMap.has(from)) return encodeRpcResp(2, 0, 0, '');
        fsMap.set(to, fsMap.get(from));
        fsMap.delete(from);
        return encodeRpcResp(0, 0, 0, '');
      }
      // Storage (20..22)
      else if (op === 20) {
        const v = storageGet(textDecoder.decode(p0));
        return v === null ? encodeRpcResp(0, 0, 0, '') : encodeRpcResp(0, 1, 0, String(v));
      } else if (op === 21) {
        storageSet(textDecoder.decode(p0), textDecoder.decode(p1));
        return encodeRpcResp(0, 0, 0, '');
      } else if (op === 22) {
        storageDel(textDecoder.decode(p0));
        return encodeRpcResp(0, 0, 0, '');
      }
      // DOM & Canvas (30..33)
      else if (op === 30) {
        return domSetText(textDecoder.decode(p0), textDecoder.decode(p1))
          ? encodeRpcResp(0, 0, 0, '') : encodeRpcResp(2, 0, 0, 'element not found');
      } else if (op === 31) {
        const v = domGetText(textDecoder.decode(p0));
        return v === null ? encodeRpcResp(2, 0, 0, 'element not found') : encodeRpcResp(0, 0, 0, String(v));
      } else if (op === 32) {
        return domAppendHtml(textDecoder.decode(p0), textDecoder.decode(p1))
          ? encodeRpcResp(0, 0, 0, '') : encodeRpcResp(2, 0, 0, 'element not found');
      } else if (op === 33) {
        if (p2.length < 32) return encodeRpcResp(22, 0, 0, 'invalid canvas rect payload');
        const cdv = new DataView(p2.buffer, p2.byteOffset, 32);
        const ok = canvasDrawRect(
          textDecoder.decode(p0),
          cdv.getFloat64(0, true),
          cdv.getFloat64(8, true),
          cdv.getFloat64(16, true),
          cdv.getFloat64(24, true),
          textDecoder.decode(p1)
        );
        return ok ? encodeRpcResp(0, 0, 0, '') : encodeRpcResp(2, 0, 0, 'canvas not found');
      }
      // HTTP Fetch (40..41)
      else if (op === 40 || op === 41) {
        const url = textDecoder.decode(p0);
        const body = op === 41 ? textDecoder.decode(p1) : undefined;
        const method = op === 41 ? 'POST' : 'GET';
        if (typeof options.fetch === 'function') {
          const res = options.fetch({ method, url, body });
          if (typeof res === 'string') return encodeRpcResp(0, 200, 0, res);
          const st = (res && typeof res.status === 'number') ? res.status : 200;
          const rb = (res && res.body !== undefined) ? String(res.body) : '';
          return encodeRpcResp(0, st, 0, rb);
        }
        if (typeof globalThis.XMLHttpRequest === 'function') {
          const xhr = new globalThis.XMLHttpRequest();
          xhr.open(method, url, false);
          xhr.send(body || null);
          return encodeRpcResp(0, xhr.status || 200, 0, xhr.responseText || '');
        }
        return encodeRpcResp(38, 0, 0, 'no browser fetch handler configured');
      }
      // WebGPU Compute Dispatch (50)
      else if (op === 50) {
        const outBytes = dispatchWebGpu({
          wgsl: textDecoder.decode(p0),
          entry: textDecoder.decode(p1),
          workgroupsX: arg0 >>> 0,
          input: p2.slice(),
          outLen: arg1 >>> 0,
        });
        return encodeRpcResp(0, outBytes.length, 0, outBytes);
      }
      // Timer Sleep (60)
      else if (op === 60) {
        const ms = (arg0 >>> 0) + (arg1 >>> 0) * 4294967296;
        sleptMs += ms;
        if (typeof options.onSleep === 'function') options.onSleep(ms);
        return encodeRpcResp(0, 0, 0, '');
      }
      return encodeRpcResp(38, 0, 0, 'unknown browser rpc opcode ' + op);
    } catch (err) {
      return encodeRpcResp(5, 0, 0, String(err && err.message ? err.message : err));
    }
  }

  // Memory marshaling helpers
  const glorious_alloc = (n, align = 16) => (rawExports && rawExports.__wasm_alloc ? rawExports.__wasm_alloc(n >>> 0, align >>> 0) >>> 0 : 0);
  const glorious_free = (ptr) => { if (rawExports && rawExports.__wasm_free) rawExports.__wasm_free(ptr >>> 0); };
  const readBytes = (ptr, len) => new Uint8Array(mem.buffer, ptr >>> 0, len >>> 0).slice();
  const writeBytes = (u8) => {
    const b = toUint8(u8);
    const p = glorious_alloc(b.length, 16);
    new Uint8Array(mem.buffer, p, b.length).set(b);
    return p;
  };
  const readString = (ptr, len) => textDecoder.decode(new Uint8Array(mem.buffer, ptr >>> 0, len >>> 0));
  const writeString = (str) => {
    const enc = textEncoder.encode(str);
    const ptr = writeBytes(enc);
    return { ptr, len: enc.length };
  };

  const nowMs = () => (typeof options.nowMs === 'function' ? options.nowMs() : Date.now());
  const monotonicMs = () => (typeof options.monotonicMs === 'function'
    ? options.monotonicMs()
    : (typeof performance !== 'undefined' ? performance.now() : Date.now()));

  // Full WASI snapshot_preview1 + glorious_browser host imports
  const imports = {
    wasi_snapshot_preview1: {
      fd_write(fd, iovs, iovsLen, nwrittenPtr) {
        const dv = new DataView(mem.buffer);
        const u8 = new Uint8Array(mem.buffer);
        if (fd === FD_BROWSER_RPC) {
          let total = 0;
          for (let i = 0; i < iovsLen; i++) total += dv.getUint32(iovs + i * 8 + 4, true);
          const req = new Uint8Array(total);
          let off = 0;
          for (let i = 0; i < iovsLen; i++) {
            const ptr = dv.getUint32(iovs + i * 8, true);
            const len = dv.getUint32(iovs + i * 8 + 4, true);
            req.set(u8.subarray(ptr, ptr + len), off);
            off += len;
          }
          rpcResp = handleBrowserRpc(req);
          rpcOff = 0;
          dv.setUint32(nwrittenPtr, total, true);
          return 0;
        }
        let total = 0;
        let text = '';
        for (let i = 0; i < iovsLen; i++) {
          const ptr = dv.getUint32(iovs + i * 8, true);
          const len = dv.getUint32(iovs + i * 8 + 4, true);
          text += textDecoder.decode(u8.subarray(ptr, ptr + len));
          total += len;
        }
        if (fd === 1) emitPrint(text);
        else if (fd === 2) emitError(text);
        dv.setUint32(nwrittenPtr, total, true);
        return 0;
      },

      fd_read(fd, iovs, iovsLen, nreadPtr) {
        const dv = new DataView(mem.buffer);
        const u8 = new Uint8Array(mem.buffer);
        if (fd === FD_BROWSER_RPC) {
          let total = 0;
          for (let i = 0; i < iovsLen && rpcOff < rpcResp.length; i++) {
            const ptr = dv.getUint32(iovs + i * 8, true);
            const cap = dv.getUint32(iovs + i * 8 + 4, true);
            const n = Math.min(cap, rpcResp.length - rpcOff);
            u8.set(rpcResp.subarray(rpcOff, rpcOff + n), ptr);
            rpcOff += n;
            total += n;
          }
          dv.setUint32(nreadPtr, total, true);
          return 0;
        }
        if (fd === 0) {
          if (stdinOff >= stdinBytes.length && typeof options.stdin === 'function') {
            const next = options.stdin();
            stdinBytes = next ? toUint8(next) : new Uint8Array(0);
            stdinOff = 0;
          }
          let total = 0;
          for (let i = 0; i < iovsLen && stdinOff < stdinBytes.length; i++) {
            const ptr = dv.getUint32(iovs + i * 8, true);
            const cap = dv.getUint32(iovs + i * 8 + 4, true);
            const n = Math.min(cap, stdinBytes.length - stdinOff);
            u8.set(stdinBytes.subarray(stdinOff, stdinOff + n), ptr);
            stdinOff += n;
            total += n;
          }
          dv.setUint32(nreadPtr, total, true);
          return 0;
        }
        dv.setUint32(nreadPtr, 0, true);
        return 0;
      },

      clock_time_get(clk, _prec, outPtr) {
        const ms = clk === 0 ? nowMs() : monotonicMs();
        const ns = BigInt(Math.round(ms * 1e6));
        new DataView(mem.buffer).setBigUint64(outPtr, ns, true);
        return 0;
      },

      random_get(buf, len) {
        const slice = new Uint8Array(mem.buffer, buf >>> 0, len >>> 0);
        if (typeof options.randomBytes === 'function') {
          options.randomBytes(slice);
        } else if (globalThis.crypto && typeof globalThis.crypto.getRandomValues === 'function') {
          globalThis.crypto.getRandomValues(slice);
        } else {
          for (let i = 0; i < slice.length; i++) slice[i] = (Math.random() * 256) | 0;
        }
        return 0;
      },

      proc_exit(code) {
        if (typeof options.onExit === 'function') options.onExit(code);
        const e = new Error('WASI exit ' + code);
        e.exitCode = code;
        throw e;
      },

      args_sizes_get(argcPtr, bufSzPtr) {
        const dv = new DataView(mem.buffer);
        let sz = 0;
        for (const a of argv) sz += textEncoder.encode(a).length + 1;
        dv.setUint32(argcPtr, argv.length, true);
        dv.setUint32(bufSzPtr, sz, true);
        return 0;
      },

      args_get(argvPtr, bufPtr) {
        const dv = new DataView(mem.buffer);
        const u8 = new Uint8Array(mem.buffer);
        let off = bufPtr;
        for (let i = 0; i < argv.length; i++) {
          dv.setUint32(argvPtr + i * 4, off, true);
          const enc = textEncoder.encode(argv[i]);
          u8.set(enc, off);
          u8[off + enc.length] = 0;
          off += enc.length + 1;
        }
        return 0;
      },

      environ_sizes_get(countPtr, bufSzPtr) {
        const dv = new DataView(mem.buffer);
        let sz = 0;
        for (const entry of envEntries) sz += textEncoder.encode(entry).length + 1;
        dv.setUint32(countPtr, envEntries.length, true);
        dv.setUint32(bufSzPtr, sz, true);
        return 0;
      },

      environ_get(environPtr, bufPtr) {
        const dv = new DataView(mem.buffer);
        const u8 = new Uint8Array(mem.buffer);
        let off = bufPtr;
        for (let i = 0; i < envEntries.length; i++) {
          dv.setUint32(environPtr + i * 4, off, true);
          const enc = textEncoder.encode(envEntries[i]);
          u8.set(enc, off);
          u8[off + enc.length] = 0;
          off += enc.length + 1;
        }
        return 0;
      },

      fd_close() { return 0; },
      fd_seek(_fd, _offset, _whence, newOffPtr) {
        if (mem && newOffPtr) new DataView(mem.buffer).setBigUint64(newOffPtr, 0n, true);
        return 0;
      },
      fd_fdstat_get(_fd, statPtr) {
        if (mem && statPtr) new Uint8Array(mem.buffer, statPtr >>> 0, 24).fill(0);
        return 0;
      },
      poll_oneoff() { return 0; },
      sched_yield() { return 0; },
    },

    // Direct `glorious_browser` host imports for interactive demos & micro-examples
    glorious_browser: {
      // Console
      log(ptr, len) { emitPrint(readString(ptr, len) + '\n'); },
      print(ptr, len) { emitPrint(readString(ptr, len)); },
      error(ptr, len) { emitError(readString(ptr, len) + '\n'); },
      warn(ptr, len) { emitError('[warn] ' + readString(ptr, len) + '\n'); },
      print_i64(val) { emitPrint(String(val) + '\n'); },
      print_f64(val) { emitPrint(String(val) + '\n'); },

      // Canvas 2D
      canvas_width() { return canvasEl ? canvasEl.width : 0; },
      canvas_height() { return canvasEl ? canvasEl.height : 0; },
      canvas_clear(r, g, b, a) {
        const ctx = get2dCtx(null);
        if (!ctx || !canvasEl) return;
        ctx.fillStyle = `rgba(${r & 255},${g & 255},${b & 255},${((a & 255) / 255).toFixed(3)})`;
        ctx.fillRect(0, 0, canvasEl.width, canvasEl.height);
      },
      canvas_fill_rect(x, y, w, h, rgba) {
        const ctx = get2dCtx(null);
        if (!ctx) return;
        ctx.fillStyle = rgbaToCss(rgba);
        ctx.fillRect(x, y, w, h);
      },
      canvas_stroke_rect(x, y, w, h, lineWidth, rgba) {
        const ctx = get2dCtx(null);
        if (!ctx) return;
        ctx.strokeStyle = rgbaToCss(rgba);
        ctx.lineWidth = lineWidth;
        ctx.strokeRect(x, y, w, h);
      },
      canvas_fill_circle(x, y, r, rgba) {
        const ctx = get2dCtx(null);
        if (!ctx) return;
        ctx.fillStyle = rgbaToCss(rgba);
        ctx.beginPath();
        ctx.arc(x, y, r, 0, Math.PI * 2);
        ctx.fill();
      },
      canvas_draw_line(x1, y1, x2, y2, lineWidth, rgba) {
        const ctx = get2dCtx(null);
        if (!ctx) return;
        ctx.strokeStyle = rgbaToCss(rgba);
        ctx.lineWidth = lineWidth;
        ctx.beginPath();
        ctx.moveTo(x1, y1);
        ctx.lineTo(x2, y2);
        ctx.stroke();
      },
      canvas_blit_rgba(ptr, w, h) {
        const ctx = get2dCtx(null);
        if (!ctx || !mem) return;
        const pixels = new Uint8ClampedArray(mem.buffer, ptr >>> 0, (w * h * 4) >>> 0);
        const img = new ImageData(new Uint8ClampedArray(pixels), w, h);
        ctx.putImageData(img, 0, 0);
      },

      // Timers
      now_ms() { return nowMs(); },
      monotonic_ms() { return monotonicMs(); },
      sleep_ms(ms) {
        sleptMs += Number(ms);
        if (typeof options.onSleep === 'function') options.onSleep(Number(ms));
      },

      // Storage
      storage_set(kPtr, kLen, vPtr, vLen) {
        storageSet(readString(kPtr, kLen), readString(vPtr, vLen));
      },
      storage_get(kPtr, kLen, outPtr, outCap) {
        const val = storageGet(readString(kPtr, kLen));
        if (val === null) return -1;
        const enc = textEncoder.encode(String(val));
        const n = Math.min(enc.length, outCap >>> 0);
        new Uint8Array(mem.buffer, outPtr >>> 0, n).set(enc.subarray(0, n));
        return n;
      },
      storage_del(kPtr, kLen) {
        storageDel(readString(kPtr, kLen));
      },

      // WebGPU WGSL dispatch
      webgpu_available() {
        return (typeof globalThis.navigator !== 'undefined' && globalThis.navigator && globalThis.navigator.gpu) ? 1 : 0;
      },
      webgpu_dispatch(wgslPtr, wgslLen, entryPtr, entryLen, wgX, inPtr, inLen, outPtr, outCap) {
        const outBytes = dispatchWebGpu({
          wgsl: readString(wgslPtr, wgslLen),
          entry: readString(entryPtr, entryLen),
          workgroupsX: wgX >>> 0,
          input: readBytes(inPtr, inLen),
          outLen: outCap >>> 0,
        });
        const n = Math.min(outBytes.length, outCap >>> 0);
        new Uint8Array(mem.buffer, outPtr >>> 0, n).set(outBytes.subarray(0, n));
        return n;
      },
    },
  };

  const host = {
    imports,
    fs: fsMap,
    fsDirs,
    storage: hasWebStorage
      ? webStorage
      : (options.storage && typeof options.storage.getItem === 'function' ? options.storage : storageMap),
    dom: {
      elements: domElements,
      canvasOps,
      setText: domSetText,
      getText: domGetText,
      appendHtml: domAppendHtml,
      drawRect: canvasDrawRect,
    },
    webgpuLog,
    hasWebGpu: Boolean(typeof globalThis.navigator !== 'undefined' && globalThis.navigator && globalThis.navigator.gpu),
    setCanvas(el) { canvasEl = el; },
    async initWebGpu() {
      if (!host.hasWebGpu) return null;
      const adapter = await globalThis.navigator.gpu.requestAdapter();
      if (!adapter) return null;
      gpuDevice = await adapter.requestDevice();
      return gpuDevice;
    },
    get stdout() { return stdoutBuf; },
    get stderr() { return stderrBuf; },
    get sleptMs() { return sleptMs; },
    get memory() { return mem; },
    attach(instance) {
      rawExports = instance.exports;
      mem = rawExports.memory || null;
    },
    glorious_alloc,
    glorious_free,
    alloc: glorious_alloc,
    free: glorious_free,
    readBytes,
    writeBytes,
    readString,
    writeString,
  };

  return host;
}

async function readWasmSource(source) {
  if (source instanceof Uint8Array || source instanceof ArrayBuffer) return source;
  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fs = await import('node:fs/promises');
    const url = source instanceof URL ? source : new URL(source, import.meta.url);
    return await fs.readFile(url);
  }
  const res = await fetch(source);
  if (!res.ok) throw new Error(`Failed to fetch WASM (${res.status}): ${source}`);
  return await res.arrayBuffer();
}

export async function loadGloriousBrowser(wasmBytesOrUrl, options = {}) {
  const bytes = await readWasmSource(wasmBytesOrUrl);
  const host = options.host || createBrowserHost(options);
  const mergedImports = Object.assign({}, host.imports, options.imports || {});
  const { instance } = await WebAssembly.instantiate(bytes, mergedImports);
  host.attach(instance);
  const raw = instance.exports;
  return {
    instance,
    exports: raw,
    memory: raw.memory,
    host,
    run() {
      const entry = typeof raw._start === 'function' ? raw._start : (typeof raw.main === 'function' ? raw.main : null);
      if (!entry) return 0;
      try {
        const ret = entry();
        return typeof ret === 'number' ? ret : (typeof ret === 'bigint' ? Number(ret) : 0);
      } catch (e) {
        if (e && typeof e.exitCode === 'number') return e.exitCode;
        throw e;
      }
    },
    glorious_alloc: host.glorious_alloc,
    glorious_free: host.glorious_free,
    alloc: host.alloc,
    free: host.free,
    readBytes: host.readBytes,
    writeBytes: host.writeBytes,
    readString: host.readString,
    writeString: host.writeString,
  };
}

export async function runWasmBytes(wasmBytes, options = {}) {
  const t0 = typeof performance !== 'undefined' ? performance.now() : Date.now();
  const host = createBrowserHost({ quiet: true, ...options });
  const mod = await loadGloriousBrowser(wasmBytes, { ...options, host });
  const exitCode = mod.run();
  const elapsedMs = (typeof performance !== 'undefined' ? performance.now() : Date.now()) - t0;
  return {
    exitCode,
    stdout: host.stdout,
    stderr: host.stderr,
    elapsedMs,
    host,
    exports: mod.exports,
  };
}
