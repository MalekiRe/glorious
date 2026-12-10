// Shareable compressed URLs (`#code=...` via CompressionStream('deflate-raw') + base64url)
// and binary/text download helpers for `.wasm`, `.wgsl`, `.ptx`, `.glorious`.

const encoder = new TextEncoder();
const decoder = new TextDecoder();

function bytesToBase64Url(bytes) {
  let bin = '';
  const chunk = 0x8000;
  for (let i = 0; i < bytes.length; i += chunk) {
    bin += String.fromCharCode(...bytes.subarray(i, i + chunk));
  }
  return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

function base64UrlToBytes(b64) {
  const norm = b64.replace(/-/g, '+').replace(/_/g, '/');
  const pad = norm.length % 4 === 0 ? '' : '='.repeat(4 - (norm.length % 4));
  const bin = atob(norm + pad);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

async function readStream(stream) {
  const reader = stream.getReader();
  const chunks = [];
  let total = 0;
  while (true) {
    const { done, value } = await reader.read();
    if (done) break;
    chunks.push(value);
    total += value.length;
  }
  const out = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    out.set(c, off);
    off += c.length;
  }
  return out;
}

export async function encodeCodeToHash(code) {
  const raw = encoder.encode(String(code ?? ''));
  if (typeof CompressionStream === 'function') {
    try {
      const cs = new CompressionStream('deflate-raw');
      const writer = cs.writable.getWriter();
      writer.write(raw);
      writer.close();
      const compressed = await readStream(cs.readable);
      return 'z:' + bytesToBase64Url(compressed);
    } catch (_) {
      // Fallback to raw base64url
    }
  }
  return 'u:' + bytesToBase64Url(raw);
}

export async function decodeCodeFromHash(token) {
  if (!token) return null;
  try {
    if (token.startsWith('z:') && typeof DecompressionStream === 'function') {
      const compressed = base64UrlToBytes(token.slice(2));
      const ds = new DecompressionStream('deflate-raw');
      const writer = ds.writable.getWriter();
      writer.write(compressed);
      writer.close();
      const raw = await readStream(ds.readable);
      return decoder.decode(raw);
    }
    if (token.startsWith('u:')) {
      return decoder.decode(base64UrlToBytes(token.slice(2)));
    }
    // Try raw deflate first, then plain UTF-8 base64url
    const bytes = base64UrlToBytes(token);
    if (typeof DecompressionStream === 'function') {
      try {
        const ds = new DecompressionStream('deflate-raw');
        const writer = ds.writable.getWriter();
        writer.write(bytes);
        writer.close();
        const raw = await readStream(ds.readable);
        return decoder.decode(raw);
      } catch (_) {}
    }
    return decoder.decode(bytes);
  } catch (_) {
    return null;
  }
}

export function parseHashParams(hashStr = window.location.hash) {
  const clean = String(hashStr || '').replace(/^#/, '');
  const out = {};
  if (!clean) return out;
  for (const part of clean.split('&')) {
    const eq = part.indexOf('=');
    if (eq === -1) {
      if (part) out[decodeURIComponent(part)] = '';
    } else {
      const k = decodeURIComponent(part.slice(0, eq));
      const v = decodeURIComponent(part.slice(eq + 1));
      out[k] = v;
    }
  }
  return out;
}

export function formatHashParams(params) {
  const parts = [];
  for (const [k, v] of Object.entries(params)) {
    if (v === undefined || v === null || v === '') continue;
    parts.push(`${encodeURIComponent(k)}=${encodeURIComponent(String(v))}`);
  }
  return parts.length ? '#' + parts.join('&') : '';
}

export function setHashParams(params, replace = true) {
  const next = formatHashParams(params);
  if (replace && typeof history !== 'undefined' && history.replaceState) {
    history.replaceState(null, '', next || window.location.pathname + window.location.search);
  } else {
    window.location.hash = next;
  }
}

export function downloadBlob(content, filename, mimeType = 'application/octet-stream') {
  const blob = content instanceof Blob ? content : new Blob([content], { type: mimeType });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

let toastTimer = null;
export function showToast(message) {
  let el = document.getElementById('glorious-toast');
  if (!el) {
    el = document.createElement('div');
    el.id = 'glorious-toast';
    el.className = 'toast';
    el.setAttribute('role', 'status');
    el.setAttribute('aria-live', 'polite');
    document.body.appendChild(el);
  }
  el.textContent = message;
  el.classList.add('show');
  if (toastTimer) clearTimeout(toastTimer);
  toastTimer = setTimeout(() => el.classList.remove('show'), 2400);
}

export async function copyToClipboard(text, label = 'Copied to clipboard') {
  try {
    await navigator.clipboard.writeText(text);
    showToast(label);
    return true;
  } catch (_) {
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.style.position = 'fixed';
    ta.style.opacity = '0';
    document.body.appendChild(ta);
    ta.select();
    try { document.execCommand('copy'); showToast(label); return true; }
    catch (__) { showToast('Copy failed — copy manually from URL bar'); return false; }
    finally { ta.remove(); }
  }
}
