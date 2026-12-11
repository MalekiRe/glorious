// Zero-dependency syntax highlighter & lightweight code editor component
// Supports: glorious, rust, zig, cuda, wgsl, ptx, spirv, ssa, core, c99, plain

export function escapeHtml(str) {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

const GLORIOUS_KW = new Set([
  'fn', 'let', 'mut', 'pub', 'struct', 'enum', 'trait', 'impl', 'type',
  'effect', 'handle', 'match', 'where', 'use', 'mod', 'const', 'static',
  'unsafe', 'extern', 'comptime', 'as', 'is', 'in', 'defer', 'tail', 'await',
  'infixl', 'infixr', 'prefix', 'coerce', 'crate', 'self', 'Self', 'super', 'true', 'false'
]);

// Prelude library control-flow & algebraic combinators (highlighted distinctly in gold)
const GLORIOUS_CTRL = new Set([
  'if', 'else', 'when', 'while', 'loop', 'for', 'for_all', 'for_n', 'gen', 'yield',
  'for_fields', 'for_fields_mut', 'for_variants', 'unroll',
  'embed_bytes', 'embed_str', 'with_arena', 'with_bump', 'with_tracking_alloc', 'assert_no_leaks',
  'break', 'continue', 'return', 'break_at', 'and', 'or', 'not'
]);

const GLORIOUS_TYPES = new Set([
  'Use', 'Bool', 'Option', 'Result', 'Ok', 'Err', 'Some', 'None', 'Debug', 'Eq', 'Clone', 'Hash',
  'String', 'Vec', 'HashMap', 'BTreeMap', 'Label', 'Spread', 'EffectRow', 'Task', 'Yield',
  'GpuSoa', 'SoaVec', 'BlockToken', 'WarpToken', 'SmemView', 'GpuArena', 'GpuSlab',
  'FastF32', 'FastF64', 'F32x4', 'F32x8', 'F64x4', 'I32x4', 'F16x2', 'Bf16x2', 'I8x4',
  'i8', 'i16', 'i32', 'i64', 'isize', 'u8', 'u16', 'u32', 'u64', 'usize', 'f32', 'f64', 'char', 'str'
]);

const RUST_KW = new Set([
  'fn', 'let', 'mut', 'pub', 'struct', 'enum', 'trait', 'impl', 'type',
  'match', 'where', 'use', 'mod', 'const', 'static', 'unsafe', 'extern',
  'as', 'in', 'for', 'if', 'else', 'while', 'loop', 'break', 'continue',
  'return', 'async', 'await', 'move', 'ref', 'dyn', 'crate', 'self', 'Self', 'super', 'true', 'false'
]);

const RUST_TYPES = new Set([
  'Option', 'Result', 'Ok', 'Err', 'Some', 'None', 'String', 'Vec', 'Box', 'Pin',
  'Future', 'Arc', 'Mutex', 'Send', 'Sync', 'Drop', 'Copy', 'Clone', 'bool',
  'i8', 'i16', 'i32', 'i64', 'isize', 'u8', 'u16', 'u32', 'u64', 'usize', 'f32', 'f64', 'char', 'str'
]);

const ZIG_KW = new Set([
  'fn', 'const', 'var', 'pub', 'struct', 'enum', 'union', 'error', 'comptime',
  'inline', 'if', 'else', 'while', 'for', 'switch', 'break', 'continue', 'return',
  'try', 'catch', 'defer', 'errdefer', 'orelse', 'and', 'or', 'test', 'export', 'extern', 'true', 'false', 'null', 'undefined'
]);

const ZIG_TYPES = new Set([
  'void', 'bool', 'type', 'anytype', 'anyerror', 'usize', 'isize',
  'u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64', 'f32', 'f64'
]);

const CUDA_C_KW = new Set([
  'if', 'else', 'for', 'while', 'do', 'switch', 'case', 'default', 'break', 'continue', 'return',
  'struct', 'enum', 'union', 'typedef', 'const', 'static', 'inline', 'extern', 'volatile', 'restrict',
  '__global__', '__device__', '__host__', '__shared__', '__constant__', '__restrict__', 'template', 'typename', 'auto', 'sizeof', 'true', 'false', 'nullptr', 'NULL'
]);

const CUDA_C_TYPES = new Set([
  'void', 'bool', 'char', 'short', 'int', 'long', 'float', 'double', 'unsigned', 'signed',
  'size_t', 'ptrdiff_t', 'uint8_t', 'uint16_t', 'uint32_t', 'uint64_t', 'int8_t', 'int16_t', 'int32_t', 'int64_t',
  'float2', 'float4', 'dim3', 'cudaError_t'
]);

const WGSL_KW = new Set([
  'fn', 'let', 'var', 'const', 'override', 'struct', 'alias', 'if', 'else', 'for', 'while', 'loop',
  'switch', 'case', 'default', 'break', 'continue', 'return', 'discard', 'enable', 'diagnostic', 'true', 'false'
]);

const WGSL_TYPES = new Set([
  'bool', 'i32', 'u32', 'f32', 'f16', 'vec2', 'vec3', 'vec4', 'vec2f', 'vec3f', 'vec4f', 'vec2u', 'vec3u', 'vec4u',
  'mat2x2', 'mat3x3', 'mat4x4', 'array', 'atomic', 'ptr', 'storage', 'uniform', 'workgroup', 'private', 'function',
  'read', 'write', 'read_write'
]);

const SSA_CORE_KW = new Set([
  'fn', 'def', 'define', 'declare', 'let', 'in', 'bb', 'block', 'br', 'cond_br', 'jmp', 'ret', 'call',
  'phi', 'switch', 'handle', 'perform', 'resume', 'alloc', 'load', 'store', 'gep', 'cast', 'const',
  'add', 'sub', 'mul', 'div', 'rem', 'and', 'or', 'xor', 'shl', 'shr', 'cmp', 'icmp', 'fcmp', 'select',
  'kernel', 'entry', 'barrier', 'sync', 'pub', 'extern', 'struct', 'enum', 'effect', 'data', 'type'
]);

function span(cls, text) {
  return `<span class="${cls}">${escapeHtml(text)}</span>`;
}

function tokenizeCLike(code, lang) {
  const isGlorious = lang === 'glorious';
  const isRust = lang === 'rust';
  const isZig = lang === 'zig';
  const isWgsl = lang === 'wgsl';
  const isC = lang === 'cuda' || lang === 'c99';
  const isIr = lang === 'ssa' || lang === 'core';

  const kwSet = isGlorious ? GLORIOUS_KW
    : isRust ? RUST_KW
    : isZig ? ZIG_KW
    : isWgsl ? WGSL_KW
    : isC ? CUDA_C_KW
    : SSA_CORE_KW;

  const typeSet = isGlorious ? GLORIOUS_TYPES
    : isRust ? RUST_TYPES
    : isZig ? ZIG_TYPES
    : isWgsl ? WGSL_TYPES
    : isC ? CUDA_C_TYPES
    : GLORIOUS_TYPES;

  let out = '';
  let i = 0;
  const n = code.length;

  while (i < n) {
    const ch = code[i];
    const next = i + 1 < n ? code[i + 1] : '';

    // Line comment
    if (ch === '/' && next === '/') {
      const start = i;
      while (i < n && code[i] !== '\n') i++;
      out += span('tok-comment', code.slice(start, i));
      continue;
    }

    // Block comment (supports nesting for Glorious/Rust)
    if (ch === '/' && next === '*') {
      const start = i;
      i += 2;
      let depth = 1;
      while (i < n && depth > 0) {
        if (code[i] === '/' && code[i + 1] === '*') { depth++; i += 2; }
        else if (code[i] === '*' && code[i + 1] === '/') { depth--; i += 2; }
        else i++;
      }
      out += span('tok-comment', code.slice(start, i));
      continue;
    }

    // Preprocessor / Attributes
    if (ch === '#' && (next === '[' || (next === '!' && code[i + 2] === '['))) {
      const start = i;
      let depth = 0;
      while (i < n) {
        if (code[i] === '[') depth++;
        else if (code[i] === ']') { depth--; i++; if (depth <= 0) break; continue; }
        else if (code[i] === '\n' && depth === 0) break;
        i++;
      }
      out += span('tok-attr', code.slice(start, i));
      continue;
    }
    if (isC && ch === '#') {
      const start = i;
      while (i < n && code[i] !== '\n') i++;
      out += span('tok-attr', code.slice(start, i));
      continue;
    }

    // Strings
    if (ch === '"' || (ch === 'b' && next === '"')) {
      const start = i;
      if (ch === 'b') i++;
      i++;
      while (i < n && code[i] !== '"') {
        if (code[i] === '\\' && i + 1 < n) i += 2;
        else i++;
      }
      if (i < n) i++;
      out += span('tok-str', code.slice(start, i));
      continue;
    }

    // Chars or Lifetimes ('a, 'static, 'x', '\n')
    if (ch === "'") {
      const start = i;
      if (next === '\\') {
        i += 2;
        while (i < n && code[i] !== "'" && code[i] !== '\n') i++;
        if (i < n && code[i] === "'") i++;
        out += span('tok-str', code.slice(start, i));
        continue;
      }
      if (i + 2 < n && code[i + 2] === "'") {
        i += 3;
        out += span('tok-str', code.slice(start, i));
        continue;
      }
      if (/[A-Za-z_]/.test(next)) {
        i++;
        while (i < n && /[A-Za-z0-9_]/.test(code[i])) i++;
        out += span('tok-lifetime', code.slice(start, i));
        continue;
      }
    }

    // Glorious Labels (@transfer, @lbl), WGSL attributes (@compute, @workgroup_size), Zig builtins (@typeInfo)
    if (ch === '@' && /[A-Za-z_]/.test(next)) {
      const start = i;
      i++;
      while (i < n && /[A-Za-z0-9_]/.test(code[i])) i++;
      out += span(isWgsl ? 'tok-attr' : 'tok-label', code.slice(start, i));
      continue;
    }

    // SSA values (%v0, %12)
    if (isIr && ch === '%' && /[A-Za-z0-9_.]/.test(next)) {
      const start = i;
      i++;
      while (i < n && /[A-Za-z0-9_.]/.test(code[i])) i++;
      out += span('tok-label', code.slice(start, i));
      continue;
    }

    // Numbers
    if (/[0-9]/.test(ch)) {
      const start = i;
      if (ch === '0' && (next === 'x' || next === 'X' || next === 'b' || next === 'B' || next === 'o' || next === 'O')) {
        i += 2;
        while (i < n && /[0-9A-Fa-f_]/.test(code[i])) i++;
      } else {
        while (i < n && /[0-9_]/.test(code[i])) i++;
        if (code[i] === '.' && /[0-9]/.test(code[i + 1] || '')) {
          i++;
          while (i < n && /[0-9_]/.test(code[i])) i++;
        }
        if ((code[i] === 'e' || code[i] === 'E') && /[0-9+-]/.test(code[i + 1] || '')) {
          i++;
          if (code[i] === '+' || code[i] === '-') i++;
          while (i < n && /[0-9_]/.test(code[i])) i++;
        }
      }
      // Numeric type suffix like u32, i64, f32, usize
      while (i < n && /[A-Za-z0-9_]/.test(code[i])) i++;
      out += span('tok-num', code.slice(start, i));
      continue;
    }

    // Identifiers & Keywords
    if (/[A-Za-z_]/.test(ch)) {
      const start = i;
      while (i < n && /[A-Za-z0-9_]/.test(code[i])) i++;
      const word = code.slice(start, i);

      // Look ahead for call paren or macro bang
      let j = i;
      while (j < n && code[j] === ' ') j++;
      const isCall = code[j] === '(' || (isRust && code[j] === '!');

      if (isGlorious && GLORIOUS_CTRL.has(word)) {
        out += span('tok-ctrl', word);
      } else if (kwSet.has(word)) {
        out += span('tok-kw', word);
      } else if (typeSet.has(word)) {
        out += span('tok-type', word);
      } else if (/^[A-Z][A-Za-z0-9_]*$/.test(word)) {
        out += span('tok-type', word);
      } else if (isCall) {
        out += span('tok-fn', word);
      } else {
        out += escapeHtml(word);
      }
      continue;
    }

    // Operators / punctuation
    if (/[=<>!+\-*/&|^%~?:]/.test(ch)) {
      out += span('tok-op', ch);
      i++;
      continue;
    }
    if (/[(){}[\],;.]/.test(ch)) {
      out += span('tok-punct', ch);
      i++;
      continue;
    }

    out += escapeHtml(ch);
    i++;
  }

  return out;
}

function tokenizePtxOrSpirv(code, lang) {
  const isPtx = lang === 'ptx';
  let out = '';
  let i = 0;
  const n = code.length;

  while (i < n) {
    const ch = code[i];
    const next = i + 1 < n ? code[i + 1] : '';

    // Comments (`//`, `/* */`, `;`)
    if ((ch === '/' && next === '/') || (!isPtx && ch === ';')) {
      const start = i;
      while (i < n && code[i] !== '\n') i++;
      out += span('tok-comment', code.slice(start, i));
      continue;
    }
    if (ch === '/' && next === '*') {
      const start = i;
      i += 2;
      while (i < n && !(code[i] === '*' && code[i + 1] === '/')) i++;
      i = Math.min(n, i + 2);
      out += span('tok-comment', code.slice(start, i));
      continue;
    }

    // Strings
    if (ch === '"') {
      const start = i;
      i++;
      while (i < n && code[i] !== '"') {
        if (code[i] === '\\' && i + 1 < n) i += 2;
        else i++;
      }
      if (i < n) i++;
      out += span('tok-str', code.slice(start, i));
      continue;
    }

    // Registers (%r0, %tid.x, %f12) or SPIR-V SSA (%12)
    if (ch === '%' && /[A-Za-z0-9_.$]/.test(next)) {
      const start = i;
      i++;
      while (i < n && /[A-Za-z0-9_.$]/.test(code[i])) i++;
      out += span('tok-label', code.slice(start, i));
      continue;
    }

    // Directives (.version, .target, .entry, .reg, .visible, .global)
    if (isPtx && ch === '.' && /[A-Za-z_]/.test(next)) {
      const start = i;
      i++;
      while (i < n && /[A-Za-z0-9_.]/.test(code[i])) i++;
      out += span('tok-attr', code.slice(start, i));
      continue;
    }

    // Numbers
    if (/[0-9]/.test(ch)) {
      const start = i;
      while (i < n && /[0-9A-Fa-fxX._+-]/.test(code[i])) i++;
      out += span('tok-num', code.slice(start, i));
      continue;
    }

    // Identifiers / opcodes
    if (/[A-Za-z_$]/.test(ch)) {
      const start = i;
      while (i < n && /[A-Za-z0-9_.$]/.test(code[i])) i++;
      const word = code.slice(start, i);
      if (word.startsWith('Op')) out += span('tok-kw', word);
      else if (word.includes('.') && isPtx) out += span('tok-fn', word);
      else if (/^(bar|ld|st|add|sub|mul|mad|fma|bra|ret|mov|setp|cvt|shl|shr|atom|cp|mma|tcgen05|wgmma)\b/.test(word)) {
        out += span('tok-kw', word);
      } else if (/^[A-Z][A-Za-z0-9_]*$/.test(word)) {
        out += span('tok-type', word);
      } else {
        out += escapeHtml(word);
      }
      continue;
    }

    out += escapeHtml(ch);
    i++;
  }
  return out;
}

export function highlightCode(code, lang = 'glorious') {
  const text = String(code ?? '');
  if (!text) return '';
  if (lang === 'plain' || lang === 'text' || lang === 'output') {
    return escapeHtml(text);
  }
  if (lang === 'ptx' || lang === 'spirv') {
    return tokenizePtxOrSpirv(text, lang);
  }
  return tokenizeCLike(text, lang);
}

// ============================================================================
// Lightweight Overlay Code Editor with Line Numbers & Synced Highlighting
// ============================================================================

export function createCodeEditor(container, options = {}) {
  let lang = options.lang || 'glorious';
  const readOnly = Boolean(options.readOnly);
  const fill = Boolean(options.fill);

  container.innerHTML = '';
  const root = document.createElement('div');
  root.className = 'gl-editor' + (fill ? ' gl-editor-fill' : '');
  if (options.maxHeight) root.style.maxHeight = options.maxHeight;
  if (options.minHeight) root.style.minHeight = options.minHeight;

  const gutter = document.createElement('div');
  gutter.className = 'gl-gutter';
  gutter.setAttribute('aria-hidden', 'true');

  const stage = document.createElement('div');
  stage.className = 'gl-editor-stage';

  const pre = document.createElement('pre');
  pre.className = 'gl-highlight';
  pre.setAttribute('aria-hidden', 'true');

  const textarea = document.createElement('textarea');
  textarea.className = 'gl-textarea';
  textarea.spellcheck = false;
  textarea.autocapitalize = 'off';
  textarea.autocomplete = 'off';
  textarea.autocorrect = 'off';
  textarea.readOnly = readOnly;
  textarea.setAttribute('aria-label', options.ariaLabel || 'Glorious source code editor');

  stage.appendChild(pre);
  stage.appendChild(textarea);
  root.appendChild(gutter);
  root.appendChild(stage);
  container.appendChild(root);

  function render() {
    const val = textarea.value;
    // Trailing newline keeps height synced when last line is empty
    pre.innerHTML = highlightCode(val, lang) + (val.endsWith('\n') ? '\n ' : '\n');
    const lineCount = val.split('\n').length;
    let nums = '';
    for (let i = 1; i <= lineCount; i++) nums += i + (i < lineCount ? '\n' : '');
    gutter.textContent = nums;
  }

  textarea.value = String(options.value ?? '');
  render();

  textarea.addEventListener('input', () => {
    render();
    if (typeof options.onChange === 'function') options.onChange(textarea.value);
  });

  textarea.addEventListener('keydown', (e) => {
    // Ctrl/Cmd + Enter => run
    if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') {
      e.preventDefault();
      if (typeof options.onRunShortcut === 'function') options.onRunShortcut(textarea.value);
      return;
    }
    // Tab inserts 4 spaces (or Shift+Tab unindents)
    if (e.key === 'Tab' && !readOnly) {
      e.preventDefault();
      const start = textarea.selectionStart;
      const end = textarea.selectionEnd;
      const val = textarea.value;
      if (e.shiftKey) {
        const lineStart = val.lastIndexOf('\n', start - 1) + 1;
        if (val.slice(lineStart, lineStart + 4) === '    ') {
          textarea.value = val.slice(0, lineStart) + val.slice(lineStart + 4);
          textarea.selectionStart = Math.max(lineStart, start - 4);
          textarea.selectionEnd = Math.max(lineStart, end - 4);
        } else if (val.slice(lineStart, lineStart + 2) === '  ') {
          textarea.value = val.slice(0, lineStart) + val.slice(lineStart + 2);
          textarea.selectionStart = Math.max(lineStart, start - 2);
          textarea.selectionEnd = Math.max(lineStart, end - 2);
        }
      } else {
        textarea.value = val.slice(0, start) + '    ' + val.slice(end);
        textarea.selectionStart = textarea.selectionEnd = start + 4;
      }
      render();
      if (typeof options.onChange === 'function') options.onChange(textarea.value);
    }
  });

  return {
    root,
    textarea,
    getValue() { return textarea.value; },
    setValue(next) {
      textarea.value = String(next ?? '');
      render();
    },
    setLang(nextLang) {
      lang = nextLang || 'glorious';
      render();
    },
    focus() { textarea.focus(); },
  };
}
