// Gorgeous Ariadne Diagnostic Colored HTML Renderer
// Supports full ANSI SGR escape sequences (from `compiler/front/render/render.glorious`)
// AND smart semantic colorization for plain-text Unicode Ariadne diagnostics.

import { escapeHtml } from './syntax.js';

const ANSI_REGEX = /\x1b\[([0-9;]*)m/g;

export function stripAnsi(text) {
  return String(text ?? '').replace(ANSI_REGEX, '');
}

function classesForState(st) {
  const cls = [];
  if (st.bold) cls.push('ansi-bold');
  if (st.dim) cls.push('ansi-dim');
  if (st.italic) cls.push('ansi-italic');
  if (st.underline) cls.push('ansi-underline');
  if (st.fg) cls.push(st.fg);
  return cls.join(' ');
}

function ansiToHtml(text) {
  const st = { bold: false, dim: false, italic: false, underline: false, fg: '' };
  let out = '';
  let lastIndex = 0;

  const fgMap = {
    30: 'ansi-gray', 31: 'ansi-red', 32: 'ansi-green', 33: 'ansi-yellow',
    34: 'ansi-blue', 35: 'ansi-magenta', 36: 'ansi-cyan', 37: 'ansi-white',
    90: 'ansi-dim', 91: 'ansi-bright-red', 92: 'ansi-bright-green', 93: 'ansi-bright-yellow',
    94: 'ansi-bright-blue', 95: 'ansi-bright-magenta', 96: 'ansi-bright-cyan', 97: 'ansi-white',
  };

  const emitChunk = (chunk) => {
    if (!chunk) return;
    const cls = classesForState(st);
    const esc = escapeHtml(chunk);
    out += cls ? `<span class="${cls}">${esc}</span>` : esc;
  };

  ANSI_REGEX.lastIndex = 0;
  let m;
  while ((m = ANSI_REGEX.exec(text)) !== null) {
    emitChunk(text.slice(lastIndex, m.index));
    const params = m[1] === '' ? [0] : m[1].split(';').map((x) => parseInt(x, 10));
    for (let i = 0; i < params.length; i++) {
      const p = params[i];
      if (p === 0 || Number.isNaN(p)) {
        st.bold = false; st.dim = false; st.italic = false; st.underline = false; st.fg = '';
      } else if (p === 1) st.bold = true;
      else if (p === 2) st.dim = true;
      else if (p === 3) st.italic = true;
      else if (p === 4) st.underline = true;
      else if (p === 22) { st.bold = false; st.dim = false; }
      else if (p === 23) st.italic = false;
      else if (p === 24) st.underline = false;
      else if (p === 39) st.fg = '';
      else if (fgMap[p]) st.fg = fgMap[p];
    }
    lastIndex = ANSI_REGEX.lastIndex;
  }
  emitChunk(text.slice(lastIndex));
  return out;
}

// Colorizes plain Unicode Ariadne diagnostics when ANSI codes are stripped
function colorizePlainAriadne(text) {
  const lines = String(text).split('\n');
  return lines.map((line) => {
    // Error / Warning / Note / Help headers
    let m;
    if ((m = line.match(/^(\s*)(Error(?:\[[^\]]+\])?:)(.*)$/))) {
      return `${escapeHtml(m[1])}<span class="ansi-bold ansi-bright-red">${escapeHtml(m[2])}</span><span class="ansi-bold ansi-white">${escapeHtml(m[3])}</span>`;
    }
    if ((m = line.match(/^(\s*)(Warning(?:\[[^\]]+\])?:)(.*)$/))) {
      return `${escapeHtml(m[1])}<span class="ansi-bold ansi-bright-yellow">${escapeHtml(m[2])}</span><span class="ansi-bold ansi-white">${escapeHtml(m[3])}</span>`;
    }
    if ((m = line.match(/^(\s*)(Help:)(.*)$/))) {
      return `${escapeHtml(m[1])}<span class="ansi-bold ansi-bright-green">${escapeHtml(m[2])}</span>${escapeHtml(m[3])}`;
    }
    if ((m = line.match(/^(\s*)(Note:)(.*)$/))) {
      return `${escapeHtml(m[1])}<span class="ansi-bold ansi-bright-cyan">${escapeHtml(m[2])}</span>${escapeHtml(m[3])}`;
    }

    // Location headers: ╭─[file.glorious:12:5] or ├─[file.glorious:8:3]
    if ((m = line.match(/^(\s*)([╭├╰]─\[)([^\]]+)(\].*)$/))) {
      return `${escapeHtml(m[1])}<span class="ansi-dim">${escapeHtml(m[2])}</span><span class="ansi-bright-cyan">${escapeHtml(m[3])}</span><span class="ansi-dim">${escapeHtml(m[4])}</span>`;
    }

    // Gutter + code or underline line: "  12 │ code" or "     │ ──┬── msg"
    if ((m = line.match(/^(\s*\d*\s*)([│⋮])(.*)$/))) {
      const gutter = `<span class="ansi-dim">${escapeHtml(m[1] + m[2])}</span>`;
      const rest = m[3];
      // Check if rest is a label/underline line
      if (/^\s*[─┬┴╰╭▶^~│]+\s*/.test(rest) && !/[a-zA-Z0-9_]\s*[=({]/.test(rest.slice(0, 6))) {
        // Color primary arrows/underlines bright-red, secondary note lines cyan
        const isSecondary = /\b(defined|declared|first|previously|borrowed|here|consumed)\b/i.test(rest) && !/\b(error|not used|missing|cannot|mismatch|leak)\b/i.test(rest);
        const cls = isSecondary ? 'ansi-bright-cyan' : 'ansi-bright-red';
        return `${gutter}<span class="${cls}">${escapeHtml(rest)}</span>`;
      }
      if (/^\s*───╯\s*$/.test(rest)) {
        return `${gutter}<span class="ansi-dim">${escapeHtml(rest)}</span>`;
      }
      return `${gutter}${escapeHtml(rest)}`;
    }

    // Closing frame: ───╯
    if (/^\s*[─]+[╯┘]\s*$/.test(line)) {
      return `<span class="ansi-dim">${escapeHtml(line)}</span>`;
    }

    return escapeHtml(line);
  }).join('\n');
}

export function renderAriadneHtml(rawText, options = {}) {
  const text = String(rawText ?? '').trimEnd();
  if (!text) {
    const okMsg = options.emptyMessage || '✓ Type, effect, and linear ownership checks passed with 0 errors.';
    return `<div class="ariadne-diag"><div class="ariadne-bar is-ok"><span>Ariadne Diagnostics</span><span>0 errors</span></div><pre class="ariadne-pre"><span class="ansi-bright-green">${escapeHtml(okMsg)}</span></pre></div>`;
  }

  const plain = stripAnsi(text);
  const errCount = (plain.match(/^Error\b/gm) || []).length;
  const warnCount = (plain.match(/^Warning\b/gm) || []).length;
  const hasAnsi = /\x1b\[[0-9;]*m/.test(text);
  const bodyHtml = hasAnsi ? ansiToHtml(text) : colorizePlainAriadne(text);

  const isOk = errCount === 0 && warnCount === 0 && !/error\[|failed|not used|cannot|mismatch/i.test(plain);
  const summary = errCount > 0
    ? `${errCount} error${errCount === 1 ? '' : 's'}${warnCount > 0 ? `, ${warnCount} warning${warnCount === 1 ? '' : 's'}` : ''}`
    : (warnCount > 0 ? `${warnCount} warning${warnCount === 1 ? '' : 's'}` : (isOk ? 'OK' : 'Diagnostic'));

  const title = options.title || 'Ariadne Diagnostics';
  return `<div class="ariadne-diag"><div class="ariadne-bar${isOk ? ' is-ok' : ''}"><span>${escapeHtml(title)}</span><span>${escapeHtml(summary)}</span></div><pre class="ariadne-pre">${bodyHtml}</pre></div>`;
}
