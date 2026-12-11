// Glorious Landing Page — Interactive 2D/3D Micro-Example Visuals
// Zero external dependencies. Bevy-clean, calm, crisp Canvas 2D + 3D projection.
//
// Contract:
//   export function mountMicroVisual(id, canvas, initialState)
//   state = { source, output, diagnostics, isBroken, wgsl, ptx }
//   returns { update(newState), destroy() }

const C = {
  bg: '#161619',
  panel: '#1c1c21',
  panelHi: '#222229',
  grid: '#232329',
  gridMajor: '#2c2c35',
  border: '#30303b',
  gold: '#e8b04b',
  sky: '#6db3f2',
  mint: '#7ec699',
  red: '#e06c75',
  violet: '#a992f6',
  text: '#ececef',
  muted: '#8a8a96',
  dim: '#585864',
};

const MONO = "'JetBrains Mono', 'Fira Code', ui-monospace, SFMono-Regular, Menlo, monospace";
const SANS = "'Inter', system-ui, -apple-system, sans-serif";

// ---------------------------------------------------------------------------
// Utility & Parsing Helpers
// ---------------------------------------------------------------------------

function clamp(v, lo, hi) {
  return v < lo ? lo : v > hi ? hi : v;
}

function lerp(a, b, t) {
  return a + (b - a) * t;
}

function smoothstep(t) {
  const x = clamp(t, 0, 1);
  return x * x * (3 - 2 * x);
}

function hexToRgba(hex, alpha) {
  const h = hex.replace('#', '');
  const n = parseInt(h, 16);
  const r = (n >> 16) & 255;
  const g = (n >> 8) & 255;
  const b = n & 255;
  return `rgba(${r},${g},${b},${alpha})`;
}

function hasErrorDiagnostics(diag) {
  if (!diag || typeof diag !== 'string') return false;
  return /\bError\s*\[|comptime_assert failed|error:/i.test(diag);
}

function extractErrorCode(diag, fallback = 'ERROR') {
  if (!diag || typeof diag !== 'string') return fallback;
  const m = diag.match(/Error\[(E\d+)\]/);
  if (m) return m[1];
  if (/comptime_assert failed/i.test(diag)) return 'COMPTIME';
  return fallback;
}

function extractErrorSnippet(diag, fallback = 'Compile-time check failed') {
  if (!diag || typeof diag !== 'string') return fallback;
  const first = diag.split('\n')[0].trim();
  const cleaned = first.replace(/^gloriousc:\s*\S+:\s*/, '').replace(/^Error\[E\d+\]:\s*/, '');
  return cleaned.length > 62 ? cleaned.slice(0, 59) + '...' : cleaned || fallback;
}

function normalizeState(raw) {
  const s = raw || {};
  const source = typeof s.source === 'string' ? s.source : '';
  const output = typeof s.output === 'string' ? s.output : '';
  const diagnostics = typeof s.diagnostics === 'string' ? s.diagnostics : '';
  const wgsl = typeof s.wgsl === 'string' ? s.wgsl : '';
  const ptx = typeof s.ptx === 'string' ? s.ptx : '';
  const isBroken = Boolean(s.isBroken) || hasErrorDiagnostics(diagnostics);
  return { source, output, diagnostics, isBroken, wgsl, ptx };
}

function hashString(str) {
  let h = 2166136261 >>> 0;
  for (let i = 0; i < str.length; i++) {
    h ^= str.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return h;
}

function parseAllInts(str) {
  const m = (str || '').match(/-?\d+/g);
  return m ? m.map((x) => parseInt(x, 10)) : [];
}

function parseAllFloats(str) {
  const m = (str || '').match(/-?\d+(?:\.\d+)?/g);
  return m ? m.map((x) => parseFloat(x)) : [];
}

// ---------------------------------------------------------------------------
// Canvas 2D Drawing Primitives (safe across browsers & mock contexts)
// ---------------------------------------------------------------------------

function roundRectPath(ctx, x, y, w, h, r) {
  const rad = Math.max(0, Math.min(r, w / 2, h / 2));
  ctx.beginPath();
  ctx.moveTo(x + rad, y);
  ctx.lineTo(x + w - rad, y);
  ctx.quadraticCurveTo(x + w, y, x + w, y + rad);
  ctx.lineTo(x + w, y + h - rad);
  ctx.quadraticCurveTo(x + w, y + h, x + w - rad, y + h);
  ctx.lineTo(x + rad, y + h);
  ctx.quadraticCurveTo(x, y + h, x, y + h - rad);
  ctx.lineTo(x, y + rad);
  ctx.quadraticCurveTo(x, y, x + rad, y);
  ctx.closePath();
}

function fillRoundRect(ctx, x, y, w, h, r, fill, stroke, lineWidth = 1) {
  roundRectPath(ctx, x, y, w, h, r);
  if (fill) {
    ctx.fillStyle = fill;
    ctx.fill();
  }
  if (stroke) {
    ctx.strokeStyle = stroke;
    ctx.lineWidth = lineWidth;
    ctx.stroke();
  }
}

function drawGrid(ctx, w, h, step = 20, broken = false) {
  ctx.fillStyle = C.bg;
  ctx.fillRect(0, 0, w, h);

  ctx.strokeStyle = broken ? '#241c1f' : C.grid;
  ctx.lineWidth = 1;
  ctx.beginPath();
  for (let x = step; x < w; x += step) {
    ctx.moveTo(x + 0.5, 0);
    ctx.lineTo(x + 0.5, h);
  }
  for (let y = step; y < h; y += step) {
    ctx.moveTo(0, y + 0.5);
    ctx.lineTo(w, y + 0.5);
  }
  ctx.stroke();
}

function drawPulseOverlay(ctx, w, h, pulse, broken) {
  if (pulse <= 0.01) return;
  const col = broken ? C.red : C.sky;
  ctx.save();
  ctx.strokeStyle = hexToRgba(col, pulse * 0.45);
  ctx.lineWidth = 2;
  ctx.strokeRect(1, 1, w - 2, h - 2);
  ctx.restore();
}

function drawPill(ctx, x, y, text, color, bgAlpha = 0.14, fontSize = 10) {
  ctx.save();
  ctx.font = `600 ${fontSize}px ${MONO}`;
  const tw = ctx.measureText(text).width;
  const padX = 7;
  const ph = fontSize + 8;
  const pw = tw + padX * 2;
  fillRoundRect(ctx, x, y, pw, ph, ph / 2, hexToRgba(color, bgAlpha), hexToRgba(color, 0.55), 1);
  ctx.fillStyle = color;
  ctx.textAlign = 'left';
  ctx.textBaseline = 'middle';
  ctx.fillText(text, x + padX, y + ph / 2 + 0.5);
  ctx.restore();
  return pw;
}

function drawBoxNode(ctx, x, y, w, h, label, sublabel, accent, active = false) {
  const fill = active ? hexToRgba(accent, 0.16) : C.panel;
  const stroke = active ? accent : hexToRgba(accent, 0.42);
  fillRoundRect(ctx, x, y, w, h, 6, fill, stroke, active ? 1.5 : 1);
  ctx.save();
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  if (sublabel) {
    ctx.font = `600 10.5px ${MONO}`;
    ctx.fillStyle = active ? C.text : accent;
    ctx.fillText(label, x + w / 2, y + h / 2 - 6);
    ctx.font = `500 9px ${MONO}`;
    ctx.fillStyle = C.muted;
    ctx.fillText(sublabel, x + w / 2, y + h / 2 + 7);
  } else {
    ctx.font = `600 10.5px ${MONO}`;
    ctx.fillStyle = active ? C.text : accent;
    ctx.fillText(label, x + w / 2, y + h / 2 + 0.5);
  }
  ctx.restore();
}

function drawArrow(ctx, x1, y1, x2, y2, color, width = 1.5, dashed = false) {
  ctx.save();
  ctx.strokeStyle = color;
  ctx.fillStyle = color;
  ctx.lineWidth = width;
  if (dashed && ctx.setLineDash) ctx.setLineDash([4, 4]);
  ctx.beginPath();
  ctx.moveTo(x1, y1);
  ctx.lineTo(x2, y2);
  ctx.stroke();
  if (dashed && ctx.setLineDash) ctx.setLineDash([]);

  const ang = Math.atan2(y2 - y1, x2 - x1);
  const head = 6;
  ctx.beginPath();
  ctx.moveTo(x2, y2);
  ctx.lineTo(x2 - head * Math.cos(ang - 0.45), y2 - head * Math.sin(ang - 0.45));
  ctx.lineTo(x2 - head * Math.cos(ang + 0.45), y2 - head * Math.sin(ang + 0.45));
  ctx.closePath();
  ctx.fill();
  ctx.restore();
}

function drawGlowDot(ctx, x, y, r, color, haloAlpha = 0.28) {
  ctx.save();
  ctx.fillStyle = hexToRgba(color, haloAlpha);
  ctx.beginPath();
  ctx.arc(x, y, r * 2.1, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillStyle = color;
  ctx.beginPath();
  ctx.arc(x, y, r, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
}

function drawSpark(ctx, cx, cy, t, color = C.red, rays = 8, radius = 14) {
  ctx.save();
  ctx.strokeStyle = color;
  ctx.lineWidth = 1.6;
  const pulse = 0.75 + 0.35 * Math.sin(t * 9);
  for (let i = 0; i < rays; i++) {
    const a = (i / rays) * Math.PI * 2 + t * 1.4;
    const r0 = 4;
    const r1 = radius * pulse * (i % 2 === 0 ? 1 : 0.65);
    ctx.beginPath();
    ctx.moveTo(cx + Math.cos(a) * r0, cy + Math.sin(a) * r0);
    ctx.lineTo(cx + Math.cos(a) * r1, cy + Math.sin(a) * r1);
    ctx.stroke();
  }
  ctx.restore();
}

function drawErrorBadge(ctx, w, h, code, message, t) {
  const pulse = 0.65 + 0.35 * Math.sin(t * 5);
  const bw = Math.min(w - 20, 320);
  const bh = 24;
  const bx = (w - bw) / 2;
  const by = h - bh - 8;
  fillRoundRect(
    ctx,
    bx,
    by,
    bw,
    bh,
    5,
    hexToRgba(C.red, 0.16),
    hexToRgba(C.red, 0.5 + 0.4 * pulse),
    1.2
  );
  ctx.save();
  ctx.font = `700 10px ${MONO}`;
  ctx.fillStyle = C.red;
  ctx.textAlign = 'left';
  ctx.textBaseline = 'middle';
  const tag = `! ${code}`;
  ctx.fillText(tag, bx + 8, by + bh / 2 + 0.5);
  const tw = ctx.measureText(tag).width;
  ctx.font = `500 9.5px ${MONO}`;
  ctx.fillStyle = C.text;
  const maxChars = Math.max(12, Math.floor((bw - tw - 24) / 6));
  const msg = message.length > maxChars ? message.slice(0, maxChars - 3) + '...' : message;
  ctx.fillText(msg, bx + 14 + tw, by + bh / 2 + 0.5);
  ctx.restore();
}

function drawHeader(ctx, w, title, badgeText, badgeColor) {
  ctx.save();
  ctx.font = `600 10px ${MONO}`;
  ctx.fillStyle = C.muted;
  ctx.textAlign = 'left';
  ctx.textBaseline = 'top';
  ctx.fillText(title, 10, 8);
  if (badgeText) {
    ctx.font = `600 9.5px ${MONO}`;
    const tw = ctx.measureText(badgeText).width + 14;
    drawPill(ctx, w - tw - 8, 5, badgeText, badgeColor || C.sky, 0.14, 9.5);
  }
  ctx.restore();
}

// ---------------------------------------------------------------------------
// Clean 3D Projection Math (zero external dependencies)
// ---------------------------------------------------------------------------

function rotate3D(p, ax, ay, az = 0) {
  let [x, y, z] = p;
  if (ax) {
    const c = Math.cos(ax), s = Math.sin(ax);
    const ny = y * c - z * s;
    const nz = y * s + z * c;
    y = ny; z = nz;
  }
  if (ay) {
    const c = Math.cos(ay), s = Math.sin(ay);
    const nx = x * c + z * s;
    const nz = -x * s + z * c;
    x = nx; z = nz;
  }
  if (az) {
    const c = Math.cos(az), s = Math.sin(az);
    const nx = x * c - y * s;
    const ny = x * s + y * c;
    x = nx; y = ny;
  }
  return [x, y, z];
}

function project3D(p, cx, cy, scale, fov = 4.2) {
  const z = p[2] + fov;
  const inv = z > 0.2 ? fov / z : fov / 0.2;
  return {
    x: cx + p[0] * scale * inv,
    y: cy - p[1] * scale * inv,
    z: p[2],
    s: inv,
  };
}

// ---------------------------------------------------------------------------
// 1. 01_linear_resource — Ownership token flow & early-return leak hazard
// ---------------------------------------------------------------------------

function render01LinearResource(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);
  drawHeader(ctx, w, 'LINEAR OWNERSHIP  Tx: Use<[1, 1]>', broken ? 'E0302 LEAK' : 'EXACTLY ONCE', broken ? C.red : C.mint);

  const commitMatch = state.output.match(/tx#(\d+)\s+committed\s*\(balance=(-?\d+)\)/);
  const rollMatch = state.output.match(/tx#(\d+)\s+rolled back:[^(]*\(kept=(-?\d+)\)/);
  const limitMatch = state.source.match(/amount\s*>\s*(\d+)/);

  const tx1 = commitMatch ? commitMatch[1] : '1';
  const bal1 = commitMatch ? commitMatch[2] : '4750';
  const tx2 = rollMatch ? rollMatch[1] : '2';
  const kept2 = rollMatch ? rollMatch[2] : '5000';
  const limit = limitMatch ? limitMatch[1] : '1000';

  const midY = broken ? h * 0.47 : h * 0.53;
  const topY = midY - 36;
  const botY = midY + 36;

  const xBegin = w * 0.13;
  const xCheck = w * 0.36;
  const xMid = w * 0.61;
  const xEnd = w * 0.85;

  // Connectors
  drawArrow(ctx, xBegin + 36, midY, xCheck - 28, midY, C.muted, 1.4);

  // Top path: normal commit
  ctx.save();
  ctx.strokeStyle = hexToRgba(C.mint, 0.55);
  ctx.lineWidth = 1.5;
  ctx.beginPath();
  ctx.moveTo(xCheck, midY - 18);
  ctx.lineTo(xCheck, topY);
  ctx.lineTo(xMid - 34, topY);
  ctx.stroke();
  ctx.restore();
  drawArrow(ctx, xMid + 34, topY, xEnd - 44, topY, hexToRgba(C.mint, 0.75), 1.5);

  // Bottom path: early return
  ctx.save();
  ctx.strokeStyle = broken ? hexToRgba(C.red, 0.7) : hexToRgba(C.gold, 0.65);
  ctx.lineWidth = 1.5;
  if (broken && ctx.setLineDash) ctx.setLineDash([4, 4]);
  ctx.beginPath();
  ctx.moveTo(xCheck, midY + 18);
  ctx.lineTo(xCheck, botY);
  ctx.lineTo(xMid - 38, botY);
  ctx.stroke();
  if (ctx.setLineDash) ctx.setLineDash([]);
  ctx.restore();
  drawArrow(
    ctx,
    xMid + 38,
    botY,
    xEnd - 44,
    botY,
    broken ? hexToRgba(C.red, 0.65) : hexToRgba(C.gold, 0.75),
    1.5,
    broken
  );

  // Nodes
  drawBoxNode(ctx, xBegin - 36, midY - 17, 72, 34, 'begin()', 'Tx [1,1]', C.sky, true);

  // Decision diamond
  ctx.save();
  ctx.beginPath();
  ctx.moveTo(xCheck, midY - 20);
  ctx.lineTo(xCheck + 30, midY);
  ctx.lineTo(xCheck, midY + 20);
  ctx.lineTo(xCheck - 30, midY);
  ctx.closePath();
  ctx.fillStyle = C.panelHi;
  ctx.fill();
  ctx.strokeStyle = C.gold;
  ctx.lineWidth = 1.2;
  ctx.stroke();
  ctx.font = `600 9px ${MONO}`;
  ctx.fillStyle = C.text;
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillText(`>${limit}?`, xCheck, midY + 0.5);
  ctx.restore();

  // Top lane nodes
  drawBoxNode(ctx, xMid - 34, topY - 15, 68, 30, 'debit()', 'move tx', C.mint, false);
  drawBoxNode(ctx, xEnd - 44, topY - 15, 88, 30, `commit #${tx1}`, `bal=${bal1}`, C.mint, !broken);

  // Bottom lane nodes
  if (broken) {
    drawBoxNode(ctx, xMid - 38, botY - 15, 76, 30, 'OMITTED!', 'tx leaked', C.red, true);
    drawBoxNode(ctx, xEnd - 44, botY - 15, 88, 30, '@transfer', 'Err("limit")', C.red, false);
    // Floating leaked Tx orb
    const lx = xMid + Math.sin(t * 3.5) * 4;
    const ly = botY - 22 + Math.cos(t * 4.5) * 2.5;
    drawSpark(ctx, lx, ly, t, C.red, 6, 11);
    drawGlowDot(ctx, lx, ly, 4.5, C.red, 0.35);
    drawErrorBadge(
      ctx,
      w,
      h,
      extractErrorCode(state.diagnostics, 'E0302'),
      'tx abandoned on early return @transfer',
      t
    );
  } else {
    drawBoxNode(ctx, xMid - 38, botY - 15, 76, 30, 'rollback()', `kept=${kept2}`, C.gold, true);
    drawBoxNode(ctx, xEnd - 44, botY - 15, 88, 30, '@transfer', `tx#${tx2} safe`, C.gold, false);
  }

  // Animated linear token packets
  const phase1 = (t * 0.42) % 1;
  const phase2 = (t * 0.42 + 0.5) % 1;

  function tokenAlong(p, isTop) {
    let tx, ty;
    const yLane = isTop ? topY : botY;
    if (p < 0.28) {
      const u = p / 0.28;
      tx = lerp(xBegin + 36, xCheck, u);
      ty = midY;
    } else if (p < 0.42) {
      const u = (p - 0.28) / 0.14;
      tx = xCheck;
      ty = lerp(midY, yLane, u);
    } else {
      const u = (p - 0.42) / 0.58;
      tx = lerp(xCheck, xEnd - 44, u);
      ty = yLane;
    }
    const col = isTop ? C.mint : broken ? C.red : C.gold;
    drawGlowDot(ctx, tx, ty, 4, col, 0.32);
  }

  tokenAlong(phase1, true);
  if (!broken) tokenAlong(phase2, false);
}

// ---------------------------------------------------------------------------
// 2. 02_library_if_else — Result<Out, Body> branch handoff / double-use spark
// ---------------------------------------------------------------------------

function render02LibraryIfElse(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);
  drawHeader(
    ctx,
    w,
    'LIBRARY if / or / else  Result<Out, Body>',
    broken ? 'E0301 DOUBLE-USE' : 'LINEAR HANDOFF',
    broken ? C.red : C.sky
  );

  const routes = [];
  const re = /tx#(\d+)\s*->\s*([^\r\n]+)/g;
  let m;
  while ((m = re.exec(state.output)) !== null) {
    routes.push({ id: m[1], lane: m[2].trim() });
  }
  if (routes.length === 0) {
    routes.push(
      { id: '1', lane: 'vip-fastpath' },
      { id: '2', lane: 'standard' },
      { id: '3', lane: 'rolled-back' }
    );
  }
  const portMatch = state.output.match(/port=(\d+)/);
  const portStr = portMatch ? `port=${portMatch[1]}` : 'port=8443';

  if (broken) {
    const cy = h * 0.47;
    const x0 = w * 0.16;
    const x1 = w * 0.48;
    const x2 = w * 0.80;

    drawBoxNode(ctx, x0 - 34, cy - 17, 68, 34, 'tx: Tx', 'Use<[1,1]>', C.gold, true);
    drawBoxNode(ctx, x1 - 44, cy - 36, 88, 28, 'if ... else', 'consumes tx', C.mint, false);
    drawBoxNode(ctx, x1 - 44, cy + 8, 88, 28, 'settle(tx)', '2nd use!', C.red, true);
    drawBoxNode(ctx, x2 - 42, cy - 16, 84, 32, 'REJECTED', 'moved @ L12', C.red, true);

    drawArrow(ctx, x0 + 34, cy - 6, x1 - 44, cy - 22, C.mint, 1.5);
    drawArrow(ctx, x0 + 34, cy + 6, x1 - 44, cy + 22, C.red, 1.5, true);
    drawArrow(ctx, x1 + 44, cy - 22, x2 - 42, cy - 6, hexToRgba(C.muted, 0.5), 1.2);
    drawArrow(ctx, x1 + 44, cy + 22, x2 - 42, cy + 6, C.red, 1.5);

    const sx = (x0 + 34 + x1 - 44) / 2;
    drawSpark(ctx, sx, cy + 12, t, C.red, 8, 13);
    drawErrorBadge(
      ctx,
      w,
      h,
      extractErrorCode(state.diagnostics, 'E0301'),
      'tx used more than once after if/else move',
      t
    );
    return;
  }

  // Normal: 3-stage handoff chain from left to right
  const stageX = [w * 0.15, w * 0.49, w * 0.83];
  const topY = 44;
  const laneY = h - 38;
  const activeIdx = Math.floor(t * 0.7) % 3;
  const subP = (t * 0.7) % 1;

  const stages = [
    { label: 'if(is_vip)', lane: routes[0]?.lane || 'vip-fastpath', id: routes[0]?.id || '1', col: C.gold },
    { label: 'or if(valid)', lane: routes[1]?.lane || 'standard', id: routes[1]?.id || '2', col: C.sky },
    { label: 'else { }', lane: routes[2]?.lane || 'rolled-back', id: routes[2]?.id || '3', col: C.mint },
  ];

  // Err(Body) horizontal handoff arrows
  for (let i = 0; i < 2; i++) {
    const activePass = activeIdx > i;
    drawArrow(
      ctx,
      stageX[i] + 44,
      topY + 15,
      stageX[i + 1] - 44,
      topY + 15,
      activePass ? C.gold : hexToRgba(C.muted, 0.5),
      activePass ? 1.8 : 1.2
    );
    ctx.save();
    ctx.font = `500 9px ${MONO}`;
    ctx.fillStyle = activePass ? C.gold : C.muted;
    ctx.textAlign = 'center';
    ctx.fillText('Err(Body)', (stageX[i] + stageX[i + 1]) / 2, topY + 6);
    ctx.restore();
  }

  stages.forEach((st, i) => {
    const isHit = i === activeIdx;
    drawBoxNode(ctx, stageX[i] - 42, topY, 84, 30, st.label, isHit ? 'Ok(val)' : 'pass tx', st.col, isHit);
    drawArrow(
      ctx,
      stageX[i],
      topY + 30,
      stageX[i],
      laneY - 14,
      isHit ? st.col : hexToRgba(st.col, 0.35),
      isHit ? 1.8 : 1.1
    );
    drawBoxNode(
      ctx,
      stageX[i] - 46,
      laneY - 14,
      92,
      28,
      `tx#${st.id}`,
      st.lane.slice(0, 12),
      st.col,
      isHit
    );
  });

  // Animated linear tx dot traversing stages then dropping into active lane
  const hops = activeIdx + 1;
  const u = subP * (hops + 0.8);
  let dx = stageX[0], dy = topY + 15;
  if (u < activeIdx) {
    const seg = Math.floor(u);
    const f = u - seg;
    dx = lerp(stageX[seg], stageX[seg + 1], f);
    dy = topY + 15;
  } else {
    const f = clamp((u - activeIdx) / 0.8, 0, 1);
    dx = stageX[activeIdx];
    dy = lerp(topY + 30, laneY - 14, smoothstep(f));
  }
  drawGlowDot(ctx, dx, dy, 4.2, stages[activeIdx].col, 0.35);

  // Port badge cleanly centered in open space between branches (no overlap with boxes)
  drawPill(ctx, (stageX[1] + stageX[2]) / 2 - 30, (topY + 30 + laneY - 14) / 2 - 8, portStr, C.muted, 0.12, 9);
}

// ---------------------------------------------------------------------------
// 3. 03_scoped_labels — Nested scope stack with @search jump arc + defer ticks
// ---------------------------------------------------------------------------

function render03ScopedLabels(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);
  drawHeader(ctx, w, 'SCOPED @label JUMP + defer CLEANUP', 'ZERO-COST', C.gold);

  const hitMatch = state.output.match(/hit:\s*(\d+)\s*\*\s*(\d+)\s*=\s*(\d+)/);
  const hitA = hitMatch ? parseInt(hitMatch[1], 10) : 6;
  const hitB = hitMatch ? parseInt(hitMatch[2], 10) : 7;
  const target = hitMatch ? parseInt(hitMatch[3], 10) : 42;
  const hasMiss = /\bmiss\b/i.test(state.output);

  const padX = 16;
  const topY = 30;
  const outerW = w - 120;
  const outerH = h - 42;

  // Nested scope frames
  const frames = [
    { inset: 0, label: '@search {  defer release_cursor()', col: C.gold },
    { inset: 18, label: 'while (a <= limit)', col: C.sky },
    { inset: 36, label: 'while (b <= limit) -> guard_if', col: C.mint },
  ];

  frames.forEach((f, idx) => {
    const fx = padX + f.inset;
    const fy = topY + f.inset * 0.95;
    const fw = Math.max(80, outerW - f.inset * 2);
    const fh = Math.max(36, outerH - f.inset * 1.45);
    fillRoundRect(ctx, fx, fy, fw, fh, 6, hexToRgba(f.col, 0.05 + idx * 0.02), hexToRgba(f.col, 0.45), 1.1);
    ctx.save();
    ctx.font = `600 9.5px ${MONO}`;
    ctx.fillStyle = f.col;
    ctx.textAlign = 'left';
    ctx.textBaseline = 'top';
    ctx.fillText(f.label, fx + 8, fy + 5);
    ctx.restore();
  });

  // Cycle between scanning and jumping out
  const cycle = (t * 0.36) % 1;
  const inJump = cycle > 0.58;
  const innerX = padX + 52;
  const innerY = topY + 62;
  const innerW = Math.max(60, outerW - 104);
  const innerH = Math.max(24, outerH - 82);

  // Scanning cell readout inside innermost loop
  const scanProg = clamp(cycle / 0.58, 0, 1);
  const curA = inJump ? hitA : Math.max(1, Math.round(lerp(1, hitA, scanProg)));
  const curB = inJump ? hitB : Math.max(curA + 1, Math.round(lerp(2, hitB, (scanProg * 3) % 1)));
  const prod = curA * curB;

  ctx.save();
  ctx.font = `600 11px ${MONO}`;
  ctx.fillStyle = inJump ? C.gold : C.text;
  ctx.textAlign = 'left';
  ctx.textBaseline = 'middle';
  ctx.fillText(`a=${curA}  b=${curB}  a*b=${prod}`, innerX + 6, innerY + innerH * 0.55);
  ctx.restore();

  // Exit target box on right
  const exitX = padX + outerW + 14;
  const exitW = Math.max(76, w - exitX - 10);
  const exitY = topY + 14;
  drawBoxNode(
    ctx,
    exitX,
    exitY,
    exitW,
    40,
    `${hitA}*${hitB}=${target}`,
    inJump ? 'returned!' : 'target',
    C.gold,
    inJump
  );

  // Defer cleanup checklist below exit box
  const deferY = exitY + 52;
  const deferDone = inJump && cycle > 0.72;
  drawBoxNode(
    ctx,
    exitX,
    deferY,
    exitW,
    36,
    deferDone ? '✓ defer' : 'defer',
    hasMiss ? '2x cleaned' : 'cleaned',
    C.mint,
    deferDone
  );

  // Animated direct-jump arc from inner loop straight to @search exit!
  const startX = innerX + Math.min(innerW - 16, 132);
  const startY = innerY + innerH * 0.55;
  const endX = exitX;
  const endY = exitY + 20;
  const ctrlX = (startX + endX) * 0.5 + 14;
  const ctrlY = topY - 12;

  ctx.save();
  ctx.strokeStyle = inJump ? C.gold : hexToRgba(C.gold, 0.25);
  ctx.lineWidth = inJump ? 2.2 : 1.2;
  if (!inJump && ctx.setLineDash) ctx.setLineDash([4, 4]);
  ctx.beginPath();
  ctx.moveTo(startX, startY);
  ctx.quadraticCurveTo(ctrlX, ctrlY, endX, endY);
  ctx.stroke();
  if (ctx.setLineDash) ctx.setLineDash([]);
  ctx.restore();

  if (inJump) {
    const jp = smoothstep((cycle - 0.58) / 0.34);
    const inv = 1 - jp;
    const px = inv * inv * startX + 2 * inv * jp * ctrlX + jp * jp * endX;
    const py = inv * inv * startY + 2 * inv * jp * ctrlY + jp * jp * endY;
    drawGlowDot(ctx, px, py, 4.5, C.gold, 0.4);
  } else {
    drawGlowDot(ctx, startX, startY, 3.5, C.mint, 0.3);
  }
}

// ---------------------------------------------------------------------------
// 4. 04_custom_control_flow — retry(N) attempt pulse timeline & unless gate
// ---------------------------------------------------------------------------

function render04CustomControlFlow(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);
  drawHeader(ctx, w, 'ZERO-MACRO CONTROL FLOW  retry(N) & unless', '/ E POLYMORPHIC', C.mint);

  const attemptMatches = [...state.output.matchAll(/attempt\s*#(\d+)/g)].map((m) => parseInt(m[1], 10));
  const retrySrc = state.source.match(/retry\s*\(\s*(\d+)\s*\)/);
  const totalAttempts = clamp(
    attemptMatches.length > 0 ? Math.max(...attemptMatches) : retrySrc ? parseInt(retrySrc[1], 10) : 3,
    1,
    8
  );
  const resMatch = state.output.match(/result:\s*([^\r\n]+)/);
  const resultText = resMatch ? resMatch[1].trim() : 'connected';
  const okOutcome = !/timeout|err|fail/i.test(resultText);
  const unlessRan = /unless:/i.test(state.output);

  // Top bar: unless gate
  const gateY = 30;
  fillRoundRect(ctx, 14, gateY, w - 28, 28, 5, C.panel, hexToRgba(C.sky, 0.4), 1);
  ctx.save();
  ctx.font = `600 10px ${MONO}`;
  ctx.textBaseline = 'middle';
  ctx.fillStyle = C.sky;
  ctx.textAlign = 'left';
  ctx.fillText('unless(cond)', 22, gateY + 14);
  ctx.fillStyle = C.muted;
  ctx.fillText('->', 108, gateY + 14);
  ctx.fillStyle = unlessRan ? C.mint : C.muted;
  ctx.fillText(unlessRan ? 'false -> ran trailing block' : 'skipped', 126, gateY + 14);
  ctx.restore();
  drawGlowDot(ctx, w - 28, gateY + 14, 4, unlessRan ? C.mint : C.muted, 0.32);

  // Main area: retry timeline
  const lineY = h * 0.64;
  const startX = 36;
  const endX = w - 92;
  const stepX = totalAttempts > 1 ? (endX - startX) / (totalAttempts - 1) : 0;

  ctx.save();
  ctx.strokeStyle = C.border;
  ctx.lineWidth = 2;
  ctx.beginPath();
  ctx.moveTo(startX, lineY);
  ctx.lineTo(endX, lineY);
  ctx.stroke();
  ctx.restore();

  const cycle = (t * 0.45) % 1;
  const activeStep = cycle * totalAttempts;

  for (let i = 0; i < totalAttempts; i++) {
    const nx = totalAttempts === 1 ? (startX + endX) / 2 : startX + i * stepX;
    const isLast = i === totalAttempts - 1;
    const reached = activeStep >= i;
    const isCurrent = activeStep >= i && activeStep < i + 1;
    const nodeCol = isLast && okOutcome ? C.mint : C.red;

    // Bounce arc back to next retry
    if (!isLast) {
      const nextX = startX + (i + 1) * stepX;
      ctx.save();
      ctx.strokeStyle = reached ? hexToRgba(C.gold, 0.65) : hexToRgba(C.dim, 0.35);
      ctx.lineWidth = 1.4;
      ctx.beginPath();
      ctx.moveTo(nx, lineY - 12);
      ctx.quadraticCurveTo((nx + nextX) / 2, lineY - 38, nextX, lineY - 12);
      ctx.stroke();
      ctx.font = `500 8.5px ${MONO}`;
      ctx.fillStyle = reached ? C.gold : C.dim;
      ctx.textAlign = 'center';
      ctx.fillText('Err -> retry', (nx + nextX) / 2, lineY - 30);
      ctx.restore();
    }

    // Attempt circle
    ctx.save();
    ctx.beginPath();
    ctx.arc(nx, lineY, isCurrent ? 13 : 11, 0, Math.PI * 2);
    ctx.fillStyle = reached ? hexToRgba(nodeCol, 0.2) : C.panel;
    ctx.fill();
    ctx.strokeStyle = reached ? nodeCol : C.border;
    ctx.lineWidth = isCurrent ? 2 : 1.2;
    ctx.stroke();

    ctx.font = `700 10px ${MONO}`;
    ctx.fillStyle = reached ? nodeCol : C.muted;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(`#${i + 1}`, nx, lineY + 0.5);

    ctx.font = `500 8.5px ${MONO}`;
    ctx.fillStyle = reached ? (isLast && okOutcome ? C.mint : C.red) : C.dim;
    ctx.fillText(isLast && okOutcome ? 'Ok' : 'Err', nx, lineY + 21);
    ctx.restore();
  }

  // Animated traveling pulse
  const pIdx = Math.min(totalAttempts - 1, Math.floor(activeStep));
  const pFrac = activeStep - pIdx;
  if (pIdx < totalAttempts - 1) {
    const x0 = startX + pIdx * stepX;
    const x1 = startX + (pIdx + 1) * stepX;
    const mx = (x0 + x1) / 2;
    const my = lineY - 38;
    const inv = 1 - pFrac;
    const px = inv * inv * x0 + 2 * inv * pFrac * mx + pFrac * pFrac * x1;
    const py = inv * inv * (lineY - 12) + 2 * inv * pFrac * my + pFrac * pFrac * (lineY - 12);
    drawGlowDot(ctx, px, py, 3.8, C.gold, 0.35);
  }

  // Outcome box on right
  const outX = endX + 18;
  drawArrow(ctx, endX + 12, lineY, outX, lineY, okOutcome ? C.mint : C.red, 1.5);
  drawBoxNode(
    ctx,
    outX,
    lineY - 17,
    Math.max(58, w - outX - 10),
    34,
    resultText.slice(0, 9),
    '@retry',
    okOutcome ? C.mint : C.red,
    activeStep >= totalAttempts - 0.5
  );
}

// ---------------------------------------------------------------------------
// 5. 05_custom_operators — Interactive 2D/3D Vec2 dot-product & |> pipeline
// ---------------------------------------------------------------------------

function render05CustomOperators(ctx, w, h, t, state, pointer) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  // Parse Vec2 a and b from source
  const vecMatches = [...state.source.matchAll(/Vec2\s*\{\s*x:\s*(-?\d+)\s*,\s*y:\s*(-?\d+)\s*\}/g)];
  const a = vecMatches[0] ? { x: parseInt(vecMatches[0][1], 10), y: parseInt(vecMatches[0][2], 10) } : { x: 3, y: 4 };
  const b = vecMatches[1] ? { x: parseInt(vecMatches[1][1], 10), y: parseInt(vecMatches[1][2], 10) } : { x: 2, y: -1 };

  const dotMatch = state.output.match(/a\s*<\*>\s*b\s*=\s*(-?\d+)/);
  const revMatch = state.output.match(/~a\s*<\*>\s*b\s*=\s*(-?\d+)/);
  const pipeMatch = state.output.match(/\|>.*=\s*(-?\d+)/);
  const dot = dotMatch ? parseInt(dotMatch[1], 10) : a.x * b.x + a.y * b.y;
  const rev = revMatch ? parseInt(revMatch[1], 10) : -dot;
  const piped = pipeMatch ? parseInt(pipeMatch[1], 10) : 22;

  drawHeader(ctx, w, 'CUSTOM OPERATORS  infixl <*>  prefix ~  |>', `a<*>b = ${dot}`, C.gold);

  // Left: 3D-tilted Cartesian vector plane
  const cx = w * 0.34;
  const cy = h * 0.55;
  const maxMag = Math.max(4, Math.hypot(a.x, a.y), Math.hypot(b.x, b.y));
  const unit = Math.min(w * 0.22, h * 0.34) / maxMag;
  const yaw = Math.sin(t * 0.65) * 0.22 + (pointer.active ? (pointer.nx - 0.5) * 0.4 : 0);
  const pitch = 0.25 + (pointer.active ? (pointer.ny - 0.5) * 0.25 : 0);

  function mapVec(vx, vy, vz = 0) {
    const r = rotate3D([vx / maxMag, vy / maxMag, vz], pitch, yaw, 0);
    return project3D(r, cx, cy, unit * maxMag, 5.2);
  }

  const orig = mapVec(0, 0, 0);
  const xPos = mapVec(maxMag * 1.1, 0, 0);
  const xNeg = mapVec(-maxMag * 1.1, 0, 0);
  const yPos = mapVec(0, maxMag * 1.1, 0);
  const yNeg = mapVec(0, -maxMag * 1.1, 0);

  // Axes
  ctx.save();
  ctx.strokeStyle = C.border;
  ctx.lineWidth = 1;
  ctx.beginPath();
  ctx.moveTo(xNeg.x, xNeg.y); ctx.lineTo(xPos.x, xPos.y);
  ctx.moveTo(yNeg.x, yNeg.y); ctx.lineTo(yPos.x, yPos.y);
  ctx.stroke();
  ctx.restore();

  // Projection of a onto b
  const bLenSq = b.x * b.x + b.y * b.y || 1;
  const projScale = dot / bLenSq;
  const pa = mapVec(a.x, a.y);
  const pb = mapVec(b.x, b.y);
  const pNegA = mapVec(-a.x, -a.y);
  const pProj = mapVec(b.x * projScale, b.y * projScale);

  // Dashed drop line from a to projection
  ctx.save();
  ctx.strokeStyle = hexToRgba(C.mint, 0.55);
  ctx.lineWidth = 1;
  if (ctx.setLineDash) ctx.setLineDash([3, 3]);
  ctx.beginPath();
  ctx.moveTo(pa.x, pa.y);
  ctx.lineTo(pProj.x, pProj.y);
  ctx.stroke();
  if (ctx.setLineDash) ctx.setLineDash([]);
  ctx.restore();

  // Projection segment
  ctx.save();
  ctx.strokeStyle = C.mint;
  ctx.lineWidth = 3;
  ctx.beginPath();
  ctx.moveTo(orig.x, orig.y);
  ctx.lineTo(pProj.x, pProj.y);
  ctx.stroke();
  ctx.restore();

  // Vectors
  drawArrow(ctx, orig.x, orig.y, pNegA.x, pNegA.y, hexToRgba(C.muted, 0.55), 1.3, true);
  drawArrow(ctx, orig.x, orig.y, pa.x, pa.y, C.gold, 2.2);
  drawArrow(ctx, orig.x, orig.y, pb.x, pb.y, C.sky, 2.2);

  ctx.save();
  ctx.font = `600 9.5px ${MONO}`;
  ctx.fillStyle = C.gold;
  ctx.fillText(`a(${a.x},${a.y})`, pa.x + 5, pa.y - 4);
  ctx.fillStyle = C.sky;
  ctx.fillText(`b(${b.x},${b.y})`, pb.x + 5, pb.y + 4);
  ctx.fillStyle = C.muted;
  ctx.fillText(`~a`, pNegA.x - 14, pNegA.y + 6);
  ctx.restore();

  // Right panel: operator readouts & |> pipeline
  const rx = w * 0.62;
  const rw = w - rx - 12;
  fillRoundRect(ctx, rx, 34, rw, h - 46, 6, C.panel, C.border, 1);

  ctx.save();
  ctx.font = `600 9.5px ${MONO}`;
  ctx.textAlign = 'left';
  ctx.fillStyle = C.gold;
  ctx.fillText(`a <*> b  = ${dot}`, rx + 10, 52);
  ctx.fillStyle = C.muted;
  ctx.fillText(`~a <*> b = ${rev}`, rx + 10, 70);

  ctx.fillStyle = C.sky;
  ctx.fillText('pipeline |>', rx + 10, 96);

  const stages = ['5', '*3', '+7', `=${piped}`];
  const active = Math.floor(t * 2.2) % stages.length;
  const sw = Math.max(22, (rw - 24) / stages.length - 3);
  stages.forEach((st, i) => {
    const sx = rx + 10 + i * (sw + 3);
    const isAct = i === active;
    fillRoundRect(
      ctx,
      sx,
      106,
      sw,
      24,
      4,
      isAct ? hexToRgba(C.mint, 0.22) : C.bg,
      isAct ? C.mint : C.border,
      1
    );
    ctx.font = `600 9px ${MONO}`;
    ctx.fillStyle = isAct ? C.mint : C.text;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(st, sx + sw / 2, 118.5);
  });
  ctx.restore();
}

// ---------------------------------------------------------------------------
// 6. 06_maybe_uninit — Memory-slot byte visualizer & drop-uninit alert
// ---------------------------------------------------------------------------

function render06MaybeUninit(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);
  drawHeader(
    ctx,
    w,
    'LINEAR MaybeUninit<Packet>  16B SLOT',
    broken ? 'E0302 UNINIT DROP' : 'NO SILENT DROP',
    broken ? C.red : C.mint
  );

  const pktMatch = state.output.match(/seq=(-?\d+)\s+payload=(-?\d+)/);
  const seq = pktMatch ? parseInt(pktMatch[1], 10) : 7;
  const payload = pktMatch ? parseInt(pktMatch[2], 10) : 4096;

  const cycle = (t * 0.35) % 1;
  // 0..0.33 uninit, 0.33..0.66 written, 0.66..1.0 assumed_init
  const stage = broken ? 0 : cycle < 0.3 ? 0 : cycle < 0.65 ? 1 : 2;

  const slotW = w - 32;
  const slotX = 16;

  function drawByteStrip(y, title, mode, values, accent) {
    ctx.save();
    ctx.font = `600 9.5px ${MONO}`;
    ctx.fillStyle = accent;
    ctx.textAlign = 'left';
    ctx.fillText(title, slotX, y - 6);
    ctx.restore();

    const cols = 8;
    const gap = 4;
    const cellW = (slotW - gap * (cols - 1)) / cols;
    const cellH = 26;

    for (let i = 0; i < cols; i++) {
      const cx = slotX + i * (cellW + gap);
      const isFilled = mode !== 'uninit' && mode !== 'broken';
      const fill =
        mode === 'broken'
          ? hexToRgba(C.red, 0.12 + 0.08 * Math.sin(t * 7 + i))
          : isFilled
          ? hexToRgba(accent, 0.16)
          : C.panel;
      const stroke = mode === 'broken' ? C.red : isFilled ? accent : C.border;
      fillRoundRect(ctx, cx, y, cellW, cellH, 4, fill, stroke, 1);

      ctx.save();
      ctx.font = `600 9px ${MONO}`;
      ctx.fillStyle = mode === 'broken' ? C.red : isFilled ? C.text : C.dim;
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillText(values[i] || '??', cx + cellW / 2, y + cellH / 2 + 0.5);
      ctx.restore();
    }
  }

  if (broken) {
    drawByteStrip(52, 'slot: MaybeUninit<Packet>  [UNINIT — NEVER CONSUMED]', 'broken', [
      '??', '??', '??', '??', '??', '??', '??', '??',
    ], C.red);

    // Hazard stripe bar showing scope exit trying to drop
    const barY = 98;
    fillRoundRect(ctx, slotX, barY, slotW, 30, 5, hexToRgba(C.red, 0.12), hexToRgba(C.red, 0.65), 1.2);
    ctx.save();
    ctx.font = `600 10px ${MONO}`;
    ctx.fillStyle = C.red;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText('return 0  ✗  missing assume_init(slot) or discard_uninit(slot)', w / 2, barY + 15);
    ctx.restore();

    drawErrorBadge(
      ctx,
      w,
      h,
      extractErrorCode(state.diagnostics, 'E0302'),
      'MaybeUninit<Packet> must be consumed before drop',
      t
    );
    return;
  }

  // Row 1: ready=true path
  const hexSeq = (seq >>> 0).toString(16).padStart(4, '0');
  const hexPay = (payload >>> 0).toString(16).padStart(4, '0');
  const bytesA =
    stage === 0
      ? ['??', '??', '??', '??', '??', '??', '??', '??']
      : ['00', '00', hexSeq.slice(0, 2), hexSeq.slice(2), '00', '00', hexPay.slice(0, 2), hexPay.slice(2)];
  const labelA =
    stage === 0
      ? 'ready=true:  [UNINIT]  MaybeUninit::uninit()'
      : stage === 1
      ? `ready=true:  [WRITTEN]  seq=${seq} payload=${payload}`
      : `ready=true:  [ASSUMED_INIT]  -> Some(Packet { ${seq}, ${payload} })`;
  const colA = stage === 0 ? C.muted : stage === 1 ? C.gold : C.mint;
  drawByteStrip(48, labelA, stage === 0 ? 'uninit' : 'init', bytesA, colA);

  // Row 2: ready=false path
  const discarded = cycle > 0.45;
  drawByteStrip(
    112,
    discarded ? 'ready=false: [DISCARDED]  discard_uninit(slot) -> None' : 'ready=false: [UNINIT]  awaiting explicit discard',
    discarded ? 'init' : 'uninit',
    discarded ? ['--', '--', '--', '--', '--', '--', '--', '--'] : ['??', '??', '??', '??', '??', '??', '??', '??'],
    discarded ? C.sky : C.muted
  );
}

// ---------------------------------------------------------------------------
// 7. 07_pure_vs_effects — Capability boundary rings & pure breach highlight
// ---------------------------------------------------------------------------

function render07PureVsEffects(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);
  drawHeader(
    ctx,
    w,
    'EFFECT ROWS  / {}  vs  / E  vs  / {Console}',
    broken ? 'E0202 BREACH' : 'ZERO COLORING',
    broken ? C.red : C.violet
  );

  const pureMatch = state.output.match(/pure[^=]*=\s*(-?\d+)/);
  const effMatch = state.output.match(/effectful[^=]*=\s*(-?\d+)/);
  const steps = [...state.output.matchAll(/step\s*=\s*(-?\d+)/g)].map((m) => m[1]);
  const pureVal = pureMatch ? pureMatch[1] : '81';
  const effVal = effMatch ? effMatch[1] : '20';

  const cx = w * 0.36;
  const cy = broken ? h * 0.48 : h * 0.54;
  const rOuter = Math.min(w * 0.25, h * 0.38);
  const rMid = rOuter * 0.68;
  const rInner = rOuter * 0.38;

  // Outer ring: / {Console}
  ctx.save();
  ctx.beginPath();
  ctx.arc(cx, cy, rOuter, 0, Math.PI * 2);
  ctx.fillStyle = hexToRgba(C.sky, 0.06);
  ctx.fill();
  ctx.strokeStyle = hexToRgba(C.sky, 0.55);
  ctx.lineWidth = 1.4;
  ctx.stroke();

  // Mid ring: / E (polymorphic)
  ctx.beginPath();
  ctx.arc(cx, cy, rMid, 0, Math.PI * 2);
  ctx.fillStyle = hexToRgba(C.violet, 0.07);
  ctx.fill();
  ctx.strokeStyle = hexToRgba(C.violet, 0.6);
  ctx.lineWidth = 1.3;
  if (ctx.setLineDash) ctx.setLineDash([4, 3]);
  ctx.stroke();
  if (ctx.setLineDash) ctx.setLineDash([]);

  // Inner ring: / {} Pure
  ctx.beginPath();
  ctx.arc(cx, cy, rInner, 0, Math.PI * 2);
  ctx.fillStyle = broken ? hexToRgba(C.red, 0.14) : hexToRgba(C.mint, 0.12);
  ctx.fill();
  ctx.strokeStyle = broken ? C.red : C.mint;
  ctx.lineWidth = broken ? 2.2 : 1.6;
  ctx.stroke();

  ctx.font = `700 10px ${MONO}`;
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillStyle = broken ? C.red : C.mint;
  ctx.fillText('/ {}', cx, cy - 5);
  ctx.font = `500 8.5px ${MONO}`;
  ctx.fillStyle = C.text;
  ctx.fillText(broken ? 'pure_double' : `sq²=${pureVal}`, cx, cy + 7);

  ctx.fillStyle = C.violet;
  ctx.fillText('/ E', cx, cy - rMid + 10);
  ctx.fillStyle = C.sky;
  ctx.fillText('/ {Console}', cx, cy - rOuter + 10);
  ctx.restore();

  if (broken) {
    // Breach arrow attempting to pierce pure ring into Console
    const ang = -0.35;
    const x0 = cx + Math.cos(ang) * (rInner * 0.55);
    const y0 = cy + Math.sin(ang) * (rInner * 0.55);
    const bx = cx + Math.cos(ang) * rInner;
    const by = cy + Math.sin(ang) * rInner;
    const x1 = cx + Math.cos(ang) * (rOuter * 0.92);
    const y1 = cy + Math.sin(ang) * (rOuter * 0.92);
    drawArrow(ctx, x0, y0, x1, y1, C.red, 2, true);
    drawSpark(ctx, bx, by, t, C.red, 8, 12);

    const rx = w * 0.65;
    drawBoxNode(ctx, rx, cy - 28, w - rx - 12, 56, 'println() FORBIDDEN', 'Console ∉ {}', C.red, true);
    drawErrorBadge(
      ctx,
      w,
      h,
      extractErrorCode(state.diagnostics, 'E0202'),
      'pure / {} cannot perform Console effect',
      t
    );
    return;
  }

  // Orbiting capability tokens
  const a1 = t * 1.1;
  const a2 = -t * 0.8 + 1.4;
  drawGlowDot(ctx, cx + Math.cos(a1) * rMid, cy + Math.sin(a1) * rMid, 3.6, C.violet, 0.35);
  drawGlowDot(ctx, cx + Math.cos(a2) * rOuter, cy + Math.sin(a2) * rOuter, 3.8, C.sky, 0.35);

  // Right info cards
  const rx = w * 0.64;
  const rw = w - rx - 12;
  drawBoxNode(ctx, rx, 34, rw, 34, 'apply_twice / {}', `result = ${pureVal}`, C.mint, true);
  drawBoxNode(
    ctx,
    rx,
    76,
    rw,
    34,
    'apply_twice / {C}',
    `steps: ${steps.join(' -> ') || '15 -> 20'}`,
    C.sky,
    false
  );
  drawBoxNode(ctx, rx, 118, rw, 28, '1 fn, 2 rows', `eff = ${effVal}`, C.violet, false);
}

// ---------------------------------------------------------------------------
// 8. 08_swap_handler — Split mini-viewport: Real Host vs Mock Test handler
// ---------------------------------------------------------------------------

function render08SwapHandler(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);
  drawHeader(ctx, w, 'HANDLER SWAP  place_order / {AppClock, Audit}', 'ZERO MOCK TRAITS', C.sky);

  const prodMatch = state.output.match(/prod receipt:\s*(\d+)/);
  const testMatch = state.output.match(/test receipt:\s*(\d+),\s*captured=(\d+)/);
  const prodAudit = state.output.match(/\[PROD AUDIT\]\s*([^\r\n]+)/);
  const captured = [...state.output.matchAll(/captured\[\d+\]:\s*([^\r\n]+)/g)].map((m) => m[1].trim());

  const prodId = prodMatch ? prodMatch[1] : '1700000004';
  const testId = testMatch ? testMatch[1] : '2057';
  const capCount = testMatch ? testMatch[2] : String(captured.length || 2);

  // Shared top business-logic bar
  const topW = Math.min(220, w - 32);
  const topX = (w - topW) / 2;
  drawBoxNode(ctx, topX, 26, topW, 26, 'place_order(sku, qty)', null, C.gold, true);

  // Split panels
  const gap = 10;
  const pw = (w - 28 - gap) / 2;
  const py = 68;
  const ph = h - py - 10;
  const lx = 14;
  const rx = lx + pw + gap;

  // Effect routing beams from shared logic into both handlers
  drawArrow(ctx, w / 2 - 26, 52, lx + pw / 2, py, C.sky, 1.4);
  drawArrow(ctx, w / 2 + 26, 52, rx + pw / 2, py, C.mint, 1.4);

  const pulseL = (t * 0.85) % 1;
  const pulseR = (t * 0.85 + 0.5) % 1;
  drawGlowDot(ctx, lerp(w / 2 - 26, lx + pw / 2, pulseL), lerp(52, py, pulseL), 3.3, C.sky, 0.35);
  drawGlowDot(ctx, lerp(w / 2 + 26, rx + pw / 2, pulseR), lerp(52, py, pulseR), 3.3, C.mint, 0.35);

  // Left: Prod Handler
  fillRoundRect(ctx, lx, py, pw, ph, 6, C.panel, hexToRgba(C.sky, 0.5), 1.1);
  ctx.save();
  ctx.font = `700 9.5px ${MONO}`;
  ctx.fillStyle = C.sky;
  ctx.textAlign = 'left';
  ctx.fillText('run_prod (Host)', lx + 8, py + 15);
  ctx.font = `500 8.5px ${MONO}`;
  ctx.fillStyle = C.muted;
  ctx.fillText('Clock: 1700000000', lx + 8, py + 31);
  ctx.fillStyle = C.text;
  const pLine = (prodAudit ? prodAudit[1] : 'sku=gpu-node qty=4').slice(0, 24);
  ctx.fillText(pLine, lx + 8, py + 47);
  ctx.fillStyle = C.sky;
  ctx.fillText(`receipt: ${prodId}`, lx + 8, py + ph - 10);
  ctx.restore();

  // Right: Test Handler
  fillRoundRect(ctx, rx, py, pw, ph, 6, C.panel, hexToRgba(C.mint, 0.5), 1.1);
  ctx.save();
  ctx.font = `700 9.5px ${MONO}`;
  ctx.fillStyle = C.mint;
  ctx.textAlign = 'left';
  ctx.fillText(`run_test (${capCount} logs)`, rx + 8, py + 15);
  ctx.font = `500 8.5px ${MONO}`;
  ctx.fillStyle = C.muted;
  ctx.fillText('Clock: 1000 -> +50ms', rx + 8, py + 31);
  ctx.fillStyle = C.text;
  const c0 = (captured[0] || 't=1000 sku=widget').slice(0, 24);
  const c1 = (captured[1] || 't=1050 sku=gadget').slice(0, 24);
  ctx.fillText(c0, rx + 8, py + 46);
  ctx.fillText(c1, rx + 8, py + 60);
  ctx.fillStyle = C.mint;
  ctx.fillText(`receipt: ${testId}`, rx + 8, py + ph - 10);
  ctx.restore();
}

// ---------------------------------------------------------------------------
// 9. 09_yield_generator — Animated Fibonacci spiral & curve from yielded output
// ---------------------------------------------------------------------------

function render09YieldGenerator(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  const vals = [...state.output.matchAll(/fib\s*#\d+\s*=\s*(-?\d+)/g)].map((m) => parseInt(m[1], 10));
  const series = vals.length > 0 ? vals : [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89];
  const sumMatch = state.output.match(/sum[^=]*=\s*(-?\d+)/);
  const sum = sumMatch ? sumMatch[1] : String(series.reduce((a, b) => a + b, 0));

  drawHeader(ctx, w, `[1, 1] YIELD GENERATOR  (${series.length} terms)`, `sum = ${sum}`, C.gold);

  // Left: Golden spiral arcs
  const scx = w * 0.24;
  const scy = h * 0.58;
  const maxR = Math.min(w * 0.18, h * 0.34);
  const n = series.length;
  const activeIdx = Math.floor(t * 2.4) % n;

  ctx.save();
  ctx.strokeStyle = hexToRgba(C.gold, 0.75);
  ctx.lineWidth = 1.6;
  ctx.beginPath();
  const turns = 120;
  for (let i = 0; i <= turns; i++) {
    const u = i / turns;
    const ang = u * Math.PI * 3.6 + t * 0.25;
    const rad = Math.pow(u, 1.45) * maxR;
    const x = scx + Math.cos(ang) * rad;
    const y = scy + Math.sin(ang) * rad;
    if (i === 0) ctx.moveTo(x, y);
    else ctx.lineTo(x, y);
  }
  ctx.stroke();

  // Plot yielded terms on the spiral
  for (let i = 0; i < n; i++) {
    const u = (i + 1) / n;
    const ang = u * Math.PI * 3.6 + t * 0.25;
    const rad = Math.pow(u, 1.45) * maxR;
    const x = scx + Math.cos(ang) * rad;
    const y = scy + Math.sin(ang) * rad;
    if (i === activeIdx) {
      drawGlowDot(ctx, x, y, 4.5, C.mint, 0.45);
    } else {
      ctx.fillStyle = i < activeIdx ? C.gold : hexToRgba(C.muted, 0.55);
      ctx.beginPath();
      ctx.arc(x, y, 2.3, 0, Math.PI * 2);
      ctx.fill();
    }
  }
  ctx.restore();

  // Right: Log-scaled curve + bars of yielded values
  const px = w * 0.46;
  const py = 36;
  const pw = w - px - 14;
  const ph = h - 54;
  fillRoundRect(ctx, px, py, pw, ph, 6, C.panel, C.border, 1);

  const maxV = Math.max(1, ...series.map((v) => Math.abs(v)));
  const maxLog = Math.log1p(maxV);
  const pad = 12;
  const iw = pw - pad * 2;
  const ih = ph - 26;

  ctx.save();
  ctx.strokeStyle = C.sky;
  ctx.lineWidth = 1.8;
  ctx.beginPath();
  series.forEach((v, i) => {
    const x = px + pad + (n > 1 ? (i / (n - 1)) * iw : iw / 2);
    const norm = Math.log1p(Math.abs(v)) / (maxLog || 1);
    const y = py + ph - 14 - norm * ih;
    if (i === 0) ctx.moveTo(x, y);
    else ctx.lineTo(x, y);
  });
  ctx.stroke();

  series.forEach((v, i) => {
    const x = px + pad + (n > 1 ? (i / (n - 1)) * iw : iw / 2);
    const norm = Math.log1p(Math.abs(v)) / (maxLog || 1);
    const y = py + ph - 14 - norm * ih;
    const isAct = i === activeIdx;

    ctx.strokeStyle = isAct ? C.mint : hexToRgba(C.gold, 0.35);
    ctx.lineWidth = isAct ? 2.5 : 1.5;
    ctx.beginPath();
    ctx.moveTo(x, py + ph - 14);
    ctx.lineTo(x, y);
    ctx.stroke();

    if (isAct) {
      drawGlowDot(ctx, x, y, 4, C.mint, 0.4);
      ctx.font = `700 9.5px ${MONO}`;
      ctx.fillStyle = C.mint;
      ctx.textAlign = 'left';
      ctx.fillText(`yield(#${i + 1}) = ${v}`, px + 10, py + 14);
    }
  });
  ctx.restore();
}

// ---------------------------------------------------------------------------
// 10. 10_multishot_choose — Pythagorean right-triangle & one-shot [1,1] guard
// ---------------------------------------------------------------------------

function render10MultishotChoose(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);
  drawHeader(
    ctx,
    w,
    broken ? 'ONE-SHOT CONTINUATION GUARD' : 'PYTHAGOREAN SEARCH  a² + b² = c²',
    broken ? 'E0301 MULTI-SHOT' : 'ONE-SHOT [1, 1]',
    broken ? C.red : C.mint
  );

  if (broken) {
    const x0 = w * 0.17;
    const xMid = w * 0.47;
    const xEnd = w * 0.80;
    const cy = h * 0.46;

    drawBoxNode(ctx, x0 - 38, cy - 16, 76, 32, 'flip(k)', 'k: [1, 1]', C.gold, true);
    drawBoxNode(ctx, xMid - 38, cy - 36, 76, 26, 'k(true)', 'branch A', C.mint, false);
    drawBoxNode(ctx, xMid - 38, cy + 10, 76, 26, 'k(false)', '2nd resume!', C.red, true);
    drawBoxNode(ctx, xEnd - 40, cy - 18, 80, 36, '[1, 1] LOCK', 'linear safe', C.red, true);

    drawArrow(ctx, x0 + 38, cy - 4, xMid - 38, cy - 23, C.mint, 1.5);
    drawArrow(ctx, x0 + 38, cy + 4, xMid - 38, cy + 23, C.red, 1.6, true);
    drawArrow(ctx, xMid + 38, cy + 23, xEnd - 40, cy + 6, C.red, 1.5);

    drawSpark(ctx, xMid - 50, cy + 16, t, C.red, 8, 13);
    drawErrorBadge(
      ctx,
      w,
      h,
      extractErrorCode(state.diagnostics, 'E0301'),
      'resumption k used twice — violates one-shot linearity',
      t
    );
    return;
  }

  const triples = [...state.output.matchAll(/(\d+)\^2\s*\+\s*(\d+)\^2\s*=\s*(\d+)\^2/g)].map((m) => ({
    a: parseInt(m[1], 10),
    b: parseInt(m[2], 10),
    c: parseInt(m[3], 10),
  }));
  if (triples.length === 0) {
    triples.push(
      { a: 3, b: 4, c: 5 },
      { a: 6, b: 8, c: 10 },
      { a: 5, b: 12, c: 13 },
      { a: 9, b: 12, c: 15 },
      { a: 8, b: 15, c: 17 },
      { a: 12, b: 16, c: 20 }
    );
  }

  const idx = Math.floor(t * 0.65) % triples.length;
  const cur = triples[idx];

  // Left: Right-triangle geometry scaled cleanly
  const boxX = 28;
  const boxY = 38;
  const boxW = w * 0.44;
  const boxH = h - 54;
  const scale = Math.min((boxW - 36) / cur.b, (boxH - 24) / cur.a);
  const bw = cur.b * scale;
  const ah = cur.a * scale;
  const ox = boxX + (boxW - bw) / 2;
  const oy = boxY + boxH - 12;

  ctx.save();
  // Triangle fill + stroke
  ctx.beginPath();
  ctx.moveTo(ox, oy);
  ctx.lineTo(ox + bw, oy);
  ctx.lineTo(ox, oy - ah);
  ctx.closePath();
  ctx.fillStyle = hexToRgba(C.sky, 0.14);
  ctx.fill();
  ctx.strokeStyle = C.sky;
  ctx.lineWidth = 2;
  ctx.stroke();

  // Hypotenuse highlight
  ctx.strokeStyle = C.gold;
  ctx.lineWidth = 2.4;
  ctx.beginPath();
  ctx.moveTo(ox, oy - ah);
  ctx.lineTo(ox + bw, oy);
  ctx.stroke();

  // Right angle marker
  const sq = Math.min(10, bw * 0.2, ah * 0.2);
  ctx.strokeStyle = C.mint;
  ctx.lineWidth = 1.2;
  ctx.strokeRect(ox, oy - sq, sq, sq);

  // Side labels
  ctx.font = `600 10px ${MONO}`;
  ctx.fillStyle = C.mint;
  ctx.textAlign = 'right';
  ctx.fillText(`a=${cur.a}`, ox - 5, oy - ah / 2);
  ctx.fillStyle = C.sky;
  ctx.textAlign = 'center';
  ctx.fillText(`b=${cur.b}`, ox + bw / 2, oy + 12);
  ctx.fillStyle = C.gold;
  ctx.textAlign = 'left';
  ctx.fillText(`c=${cur.c}`, ox + bw / 2 + 6, oy - ah / 2 - 4);
  ctx.restore();

  // Right: Search results branch list
  const rx = w * 0.56;
  const rw = w - rx - 12;
  fillRoundRect(ctx, rx, 32, rw, h - 42, 6, C.panel, C.border, 1);

  const visible = triples.slice(0, 6);
  const rowH = Math.min(19, (h - 54) / Math.max(1, visible.length));
  visible.forEach((tr, i) => {
    const ry = 40 + i * rowH;
    const isAct = i === idx % visible.length;
    if (isAct) {
      fillRoundRect(ctx, rx + 5, ry - 2, rw - 10, rowH - 1, 3, hexToRgba(C.gold, 0.18), hexToRgba(C.gold, 0.5), 1);
    }
    ctx.save();
    ctx.font = `${isAct ? '700' : '500'} 9.5px ${MONO}`;
    ctx.fillStyle = isAct ? C.gold : C.muted;
    ctx.textAlign = 'left';
    ctx.textBaseline = 'middle';
    ctx.fillText(`(${tr.a}, ${tr.b}, ${tr.c})  ${tr.a}²+${tr.b}²=${tr.c}²`, rx + 10, ry + rowH * 0.45);
    ctx.restore();
  });
}

// ---------------------------------------------------------------------------
// 11. 11_zero_color_async — Multi-lane fiber/task work-stealing Gantt timeline
// ---------------------------------------------------------------------------

function render11ZeroColorAsync(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  const sleeps = [...state.output.matchAll(/fiber\s+(\w+)\s+woke after\s+(\d+)ms/g)].map((m) => ({
    name: `fiber ${m[1]}`,
    ms: parseInt(m[2], 10),
  }));
  const tasksMatch = state.output.match(/inline=(-?\d+)\s+pool=(-?\d+)/);
  const inlineVal = tasksMatch ? tasksMatch[1] : '46368';
  const poolVal = tasksMatch ? tasksMatch[2] : '46368';

  const fA = sleeps.find((s) => /A/i.test(s.name)) || { name: 'fiber A', ms: 25 };
  const fB = sleeps.find((s) => /B/i.test(s.name)) || { name: 'fiber B', ms: 10 };
  const maxMs = Math.max(30, fA.ms + 5, fB.ms + 5);

  drawHeader(ctx, w, 'ZERO-COLOR REACTOR + WORK-STEALING POOL', `join = ${poolVal}`, C.sky);

  const labelW = 68;
  const gx = labelW + 10;
  const gw = w - gx - 14;
  const lanes = [
    { name: fB.name, start: 0.04, end: fB.ms / maxMs, col: C.mint, tag: `wake ${fB.ms}ms` },
    { name: fA.name, start: 0.04, end: fA.ms / maxMs, col: C.sky, tag: `wake ${fA.ms}ms` },
    { name: 'pool #0', start: 0.14, end: 0.72, col: C.gold, tag: 't1: fib(22)' },
    { name: 'pool #1', start: 0.18, end: 0.84, col: C.violet, tag: 't2: fib(23)' },
  ];

  const topY = 32;
  const rowH = (h - 52) / lanes.length;
  const play = (t * 0.28) % 1;

  lanes.forEach((ln, i) => {
    const ry = topY + i * rowH;
    const by = ry + 4;
    const bh = Math.max(14, rowH - 8);

    // Lane track
    fillRoundRect(ctx, gx, by, gw, bh, 4, C.panel, C.border, 1);

    ctx.save();
    ctx.font = `600 9.5px ${MONO}`;
    ctx.fillStyle = C.muted;
    ctx.textAlign = 'right';
    ctx.textBaseline = 'middle';
    ctx.fillText(ln.name, labelW, by + bh / 2 + 0.5);
    ctx.restore();

    // Active execution bar
    const sx = gx + ln.start * gw;
    const fullW = Math.max(24, (ln.end - ln.start) * gw);
    const progW = clamp((play - ln.start) / Math.max(0.05, ln.end - ln.start), 0, 1) * fullW;

    fillRoundRect(ctx, sx, by + 2, fullW, bh - 4, 3, hexToRgba(ln.col, 0.12), hexToRgba(ln.col, 0.45), 1);
    if (progW > 1) {
      fillRoundRect(ctx, sx, by + 2, progW, bh - 4, 3, hexToRgba(ln.col, 0.35), null, 0);
    }

    ctx.save();
    ctx.font = `600 8.5px ${MONO}`;
    ctx.fillStyle = C.text;
    ctx.textAlign = 'left';
    ctx.textBaseline = 'middle';
    ctx.fillText(ln.tag, sx + 5, by + bh / 2 + 0.5);
    ctx.restore();

    if (play >= ln.end) {
      drawGlowDot(ctx, sx + fullW, by + bh / 2, 3.2, ln.col, 0.4);
    }
  });

  // Playhead vertical line
  const px = gx + play * gw;
  ctx.save();
  ctx.strokeStyle = hexToRgba(C.gold, 0.8);
  ctx.lineWidth = 1.4;
  ctx.beginPath();
  ctx.moveTo(px, topY);
  ctx.lineTo(px, topY + lanes.length * rowH);
  ctx.stroke();

  // Footer parity check
  ctx.font = `600 9px ${MONO}`;
  ctx.fillStyle = C.mint;
  ctx.textAlign = 'right';
  ctx.fillText(`inline=${inlineVal} == pool=${poolVal}  (0 async/await)`, w - 14, h - 8);
  ctx.restore();
}

// ---------------------------------------------------------------------------
// 12. 12_spread_tuples — 3D rotating polyhedron + (H, ..R) tuple pipeline
// ---------------------------------------------------------------------------

function render12SpreadTuples(ctx, w, h, t, state, pointer) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  const arities = [...state.output.matchAll(/arity\((\d+)\)/g)].map((m) => parseInt(m[1], 10));
  const maxArity = arities.length ? Math.max(...arities) : 14;
  const nums = parseAllInts(state.output).slice(0, 8);
  const seed = nums.reduce((a, b) => a + Math.abs(b), 0) || 21;

  drawHeader(ctx, w, `VARIADIC SPREAD (H, ..R)  arity(${maxArity})`, '> RUST 12-LIMIT', C.gold);

  // Left: 3D rotating wireframe cube/octahedron transformed by tuple values
  const cx = w * 0.27;
  const cy = h * 0.56;
  const scale = Math.min(w * 0.16, h * 0.30) * (0.9 + 0.08 * Math.sin(t * 1.6));
  const ax = 0.48 + Math.sin(t * 0.6) * 0.25 + (pointer.active ? (pointer.ny - 0.5) * 0.8 : 0);
  const ay = t * 0.75 + (seed % 7) * 0.3 + (pointer.active ? (pointer.nx - 0.5) * 1.1 : 0);
  const az = Math.cos(t * 0.45) * 0.18;

  const verts = [
    [-1, -1, -1], [1, -1, -1], [1, 1, -1], [-1, 1, -1],
    [-1, -1, 1], [1, -1, 1], [1, 1, 1], [-1, 1, 1],
  ];
  const edges = [
    [0, 1], [1, 2], [2, 3], [3, 0],
    [4, 5], [5, 6], [6, 7], [7, 4],
    [0, 4], [1, 5], [2, 6], [3, 7],
  ];
  const faces = [
    [0, 1, 2, 3], [4, 5, 6, 7], [0, 1, 5, 4],
    [2, 3, 7, 6], [1, 2, 6, 5], [0, 3, 7, 4],
  ];

  const proj = verts.map((v) => project3D(rotate3D(v, ax, ay, az), cx, cy, scale, 4.0));

  // Subtle shaded back-to-front faces
  const sortedFaces = faces
    .map((f, fi) => ({
      f,
      fi,
      z: f.reduce((acc, vi) => acc + proj[vi].z, 0) / 4,
    }))
    .sort((a, b) => a.z - b.z);

  sortedFaces.forEach(({ f, fi }) => {
    ctx.beginPath();
    ctx.moveTo(proj[f[0]].x, proj[f[0]].y);
    for (let i = 1; i < f.length; i++) ctx.lineTo(proj[f[i]].x, proj[f[i]].y);
    ctx.closePath();
    ctx.fillStyle = hexToRgba(fi % 2 === 0 ? C.sky : C.gold, 0.08);
    ctx.fill();
  });

  // Crisp wireframe edges
  ctx.save();
  ctx.lineWidth = 1.4;
  edges.forEach(([i, j]) => {
    const depth = (proj[i].z + proj[j].z) * 0.5;
    ctx.strokeStyle = depth > 0 ? C.gold : hexToRgba(C.sky, 0.65);
    ctx.beginPath();
    ctx.moveTo(proj[i].x, proj[i].y);
    ctx.lineTo(proj[j].x, proj[j].y);
    ctx.stroke();
  });
  proj.forEach((p, i) => {
    drawGlowDot(ctx, p.x, p.y, p.z > 0 ? 2.8 : 2, i % 2 === 0 ? C.gold : C.sky, 0.25);
  });
  ctx.restore();

  // Right: Heterogeneous tuple stream ribbon (H, ..R)
  const rx = w * 0.49;
  const rw = w - rx - 12;
  fillRoundRect(ctx, rx, 32, rw, h - 42, 6, C.panel, C.border, 1);

  const tokens = [
    { k: 'ok', v: 'true', col: C.mint },
    { k: 'a', v: String(nums[3] ?? 1), col: C.gold },
    { k: 'b', v: String(nums[4] ?? 2), col: C.gold },
    { k: 'c', v: String(nums[5] ?? 3), col: C.sky },
    { k: 'd', v: String(nums[6] ?? 4), col: C.sky },
    { k: 'e', v: String(nums[7] ?? 5), col: C.violet },
    { k: '..R', v: `(${maxArity})`, col: C.mint },
  ];

  ctx.save();
  ctx.font = `600 9px ${MONO}`;
  ctx.fillStyle = C.muted;
  ctx.textAlign = 'left';
  ctx.fillText('unrolled (H, ..R) tuple stream:', rx + 10, 47);

  const active = Math.floor(t * 2.5) % tokens.length;
  let tx = rx + 10;
  let ty = 58;
  tokens.forEach((tk, i) => {
    const label = `${tk.k}:${tk.v}`;
    const tw = label.length * 6.1 + 12;
    if (tx + tw > rx + rw - 8) {
      tx = rx + 10;
      ty += 24;
    }
    const isAct = i === active;
    fillRoundRect(
      ctx,
      tx,
      ty,
      tw,
      19,
      4,
      isAct ? hexToRgba(tk.col, 0.24) : C.bg,
      isAct ? tk.col : hexToRgba(tk.col, 0.4),
      isAct ? 1.4 : 1
    );
    ctx.font = `600 9px ${MONO}`;
    ctx.fillStyle = isAct ? C.text : tk.col;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(label, tx + tw / 2, ty + 10);
    tx += tw + 5;
  });

  // Bottom output preview line
  const firstLine = (state.output.split('\n')[0] || 'arity(6): %3 = add i64 %1, %2').slice(0, 32);
  ctx.font = `500 8.5px ${MONO}`;
  ctx.fillStyle = C.sky;
  ctx.textAlign = 'left';
  ctx.fillText(firstLine, rx + 10, h - 20);
  ctx.restore();
}

// ---------------------------------------------------------------------------
// 13. 13_comptime_lut — Comptime LUT curve + WireHeader ABI byte-size ruler
// ---------------------------------------------------------------------------

function render13ComptimeLut(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);

  const primeLine = state.output.match(/primes:\s*([\d,\s]+)/i);
  const primes = primeLine ? parseAllInts(primeLine[1]) : [2, 3, 5, 7, 11, 13, 17, 19];
  const sizeMatch = state.output.match(/size=(\d+)B\s+align=(\d+)B/);
  const actualSize = sizeMatch ? parseInt(sizeMatch[1], 10) : 16;
  const alignVal = sizeMatch ? parseInt(sizeMatch[2], 10) : 8;
  const expMatch = (state.source + ' ' + state.diagnostics).match(/==\s*(\d+)usize|exactly\s+(\d+)\s*bytes/);
  const expectedSize = expMatch ? parseInt(expMatch[1] || expMatch[2], 10) : broken ? 12 : actualSize;

  drawHeader(
    ctx,
    w,
    'COMPTIME PRIME LUT + STATIC ABI LAYOUT',
    broken ? 'ABI MISMATCH' : `${actualSize}B / ${alignVal}B ALIGN`,
    broken ? C.red : C.mint
  );

  // Top half: Prime LUT curve (or compile-time abort overlay when broken)
  const plotX = 16;
  const plotY = 28;
  const plotW = w - 32;
  const plotH = broken ? 42 : Math.max(46, h * 0.42);

  fillRoundRect(ctx, plotX, plotY, plotW, plotH, 5, C.panel, broken ? hexToRgba(C.red, 0.5) : C.border, 1);

  if (broken) {
    ctx.save();
    ctx.font = `600 10px ${MONO}`;
    ctx.fillStyle = C.red;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(
      `comptime_assert(size_of::<WireHeader>() == ${expectedSize})  FAILED (actual ${actualSize}B)`,
      w / 2,
      plotY + plotH / 2
    );
    ctx.restore();
  } else {
    const n = primes.length;
    const maxP = Math.max(1, ...primes);
    const active = Math.floor(t * 2.2) % n;

    ctx.save();
    ctx.strokeStyle = C.sky;
    ctx.lineWidth = 1.8;
    ctx.beginPath();
    primes.forEach((p, i) => {
      const x = plotX + 18 + (n > 1 ? (i / (n - 1)) * (plotW - 36) : 0);
      const y = plotY + plotH - 12 - (p / maxP) * (plotH - 26);
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    });
    ctx.stroke();

    primes.forEach((p, i) => {
      const x = plotX + 18 + (n > 1 ? (i / (n - 1)) * (plotW - 36) : 0);
      const y = plotY + plotH - 12 - (p / maxP) * (plotH - 26);
      const isAct = i === active;
      drawGlowDot(ctx, x, y, isAct ? 4 : 2.6, isAct ? C.gold : C.sky, isAct ? 0.4 : 0.2);
      ctx.font = `600 8.5px ${MONO}`;
      ctx.fillStyle = isAct ? C.gold : C.muted;
      ctx.textAlign = 'center';
      ctx.fillText(String(p), x, y - 7);
    });
    ctx.restore();
  }

  // Bottom half: WireHeader 16-byte ABI layout ruler
  const rulerY = plotY + plotH + 18;
  const rulerH = 26;
  const maxBytes = Math.max(actualSize, expectedSize, 16);
  const fields = [
    { name: 'magic:u32', bytes: 4, col: C.gold },
    { name: 'ver:u16', bytes: 2, col: C.sky },
    { name: 'flg:u16', bytes: 2, col: C.violet },
    { name: 'payload_len:u64', bytes: 8, col: C.mint },
  ];

  let bx = plotX;
  fields.forEach((f) => {
    const fw = (f.bytes / maxBytes) * plotW;
    fillRoundRect(ctx, bx, rulerY, fw - 2, rulerH, 4, hexToRgba(f.col, 0.16), hexToRgba(f.col, 0.65), 1);
    ctx.save();
    ctx.font = `600 8.5px ${MONO}`;
    ctx.fillStyle = C.text;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(fw > 52 ? `${f.name} (${f.bytes}B)` : `${f.bytes}B`, bx + fw / 2 - 1, rulerY + rulerH / 2 + 0.5);
    ctx.restore();
    bx += fw;
  });

  if (broken) {
    // Expected cutoff marker + red overhang highlight
    const cutX = plotX + (expectedSize / maxBytes) * plotW;
    const overhangW = plotX + (actualSize / maxBytes) * plotW - cutX;
    if (overhangW > 0) {
      fillRoundRect(
        ctx,
        cutX,
        rulerY - 2,
        overhangW,
        rulerH + 4,
        3,
        hexToRgba(C.red, 0.25 + 0.12 * Math.sin(t * 7)),
        C.red,
        1.6
      );
    }
    ctx.save();
    ctx.strokeStyle = C.red;
    ctx.lineWidth = 1.8;
    ctx.beginPath();
    ctx.moveTo(cutX, rulerY - 8);
    ctx.lineTo(cutX, rulerY + rulerH + 6);
    ctx.stroke();
    ctx.restore();

    drawErrorBadge(
      ctx,
      w,
      h,
      'COMPTIME',
      `WireHeader is ${actualSize}B, asserted ${expectedSize}B`,
      t
    );
  } else {
    ctx.save();
    ctx.font = `500 8.5px ${MONO}`;
    ctx.fillStyle = C.muted;
    ctx.textAlign = 'left';
    ctx.fillText('0B', plotX, rulerY + rulerH + 11);
    ctx.textAlign = 'center';
    ctx.fillText('8B (align)', plotX + plotW * 0.5, rulerY + rulerH + 11);
    ctx.textAlign = 'right';
    ctx.fillText(`${actualSize}B  [0 loops in SSA]`, plotX + plotW, rulerY + rulerH + 11);
    ctx.restore();
  }
}

// ---------------------------------------------------------------------------
// 14. 14_reflect_for_fields — Live 3D/2D entity cards parsed from JSON output
// ---------------------------------------------------------------------------

function render14ReflectForFields(ctx, w, h, t, state, pointer) {
  drawGrid(ctx, w, h, 20, state.isBroken);
  drawHeader(ctx, w, 'ZERO-DERIVE for_fields AUTO-JSON', '0 RUNTIME RTTI', C.mint);

  // Parse lines like: `User (3 fields): {"id": 1, "name": "Ada Lovelace", "active": true}`
  const entities = [];
  const lines = state.output.split('\n');
  for (const line of lines) {
    const m = line.match(/^\s*([A-Za-z_][\w:]*)\s*\((\d+)\s*fields?\):\s*(\{.*\})\s*$/);
    if (m) {
      try {
        const obj = JSON.parse(m[3]);
        entities.push({ name: m[1], count: parseInt(m[2], 10), fields: Object.entries(obj) });
      } catch {
        // Fallback if JSON is slightly malformed while editing
      }
    }
  }
  if (entities.length === 0) {
    entities.push(
      { name: 'User', count: 3, fields: [['id', 1], ['name', 'Ada Lovelace'], ['active', true]] },
      { name: 'Metric', count: 3, fields: [['tag', 'render_pass'], ['fps', 240], ['ok', true]] }
    );
  }

  const count = Math.min(2, entities.length);
  const gap = 12;
  const cardW = (w - 28 - gap * (count - 1)) / count;
  const cardH = h - 48;
  const baseY = 34;

  // Subtle 3D tilt hover offset
  const tiltX = pointer.active ? (pointer.nx - 0.5) * 6 : Math.sin(t * 0.9) * 2.5;
  const tiltY = pointer.active ? (pointer.ny - 0.5) * 4 : Math.cos(t * 0.7) * 1.5;

  entities.slice(0, count).forEach((ent, ci) => {
    const cx = 14 + ci * (cardW + gap) + tiltX * (ci === 0 ? 0.5 : -0.5);
    const cy = baseY + tiltY * (ci === 0 ? 0.5 : -0.5);
    const accent = ci === 0 ? C.sky : C.gold;

    // Subtle 3D depth shadow
    fillRoundRect(ctx, cx + 4, cy + 4, cardW, cardH, 7, hexToRgba('#000000', 0.35), null, 0);
    fillRoundRect(ctx, cx, cy, cardW, cardH, 7, C.panel, hexToRgba(accent, 0.55), 1.2);

    // Card header bar
    fillRoundRect(ctx, cx + 1, cy + 1, cardW - 2, 22, 6, hexToRgba(accent, 0.14), null, 0);
    ctx.save();
    ctx.font = `700 10px ${MONO}`;
    ctx.fillStyle = accent;
    ctx.textAlign = 'left';
    ctx.textBaseline = 'middle';
    ctx.fillText(ent.name, cx + 8, cy + 12);
    ctx.font = `500 8.5px ${MONO}`;
    ctx.fillStyle = C.muted;
    ctx.textAlign = 'right';
    ctx.fillText(`${ent.count} fields`, cx + cardW - 8, cy + 12);
    ctx.restore();

    // Animated compile-time reflection scan beam
    const scanIdx = Math.floor(t * 2.1 + ci * 1.5) % Math.max(1, ent.fields.length);

    ent.fields.slice(0, 4).forEach(([k, v], fi) => {
      const fy = cy + 30 + fi * 23;
      const isScan = fi === scanIdx;
      const vType = typeof v;
      const vCol = vType === 'boolean' ? (v ? C.mint : C.red) : vType === 'number' ? C.gold : C.sky;

      if (isScan) {
        fillRoundRect(ctx, cx + 5, fy - 3, cardW - 10, 19, 4, hexToRgba(accent, 0.12), hexToRgba(accent, 0.4), 1);
      }

      ctx.save();
      ctx.font = `600 9px ${MONO}`;
      ctx.textBaseline = 'middle';
      ctx.textAlign = 'left';
      ctx.fillStyle = C.muted;
      ctx.fillText(`.${k}`, cx + 9, fy + 6.5);

      ctx.textAlign = 'right';
      ctx.fillStyle = vCol;
      const vs = vType === 'string' ? `"${v}"` : String(v);
      const maxC = Math.max(8, Math.floor((cardW - 56) / 5.5));
      ctx.fillText(vs.length > maxC ? vs.slice(0, maxC - 2) + '..' : vs, cx + cardW - 9, fy + 6.5);
      ctx.restore();
    });
  });
}

// ---------------------------------------------------------------------------
// 15. 15_gpu_kernel_saxpy — 64-thread GPU workgroup grid + animated a*x+y wave
// ---------------------------------------------------------------------------

function render15GpuKernelSaxpy(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  const aMatch = state.output.match(/a=(-?\d+(?:\.\d+)?)/) || state.source.match(/saxpy_host_check\(\s*(-?\d+(?:\.\d+)?)/);
  const aVal = aMatch ? parseFloat(aMatch[1]) : 2.5;
  const yMatch = state.output.match(/y\s*=\s*\[([^\]]+)\]/);
  const yVals = yMatch ? parseAllFloats(yMatch[1]) : [12.5, 25, 37.5, 50];

  drawHeader(ctx, w, `#[gpu_kernel] SAXPY  a=${aVal}`, 'PTX + WGSL', C.gold);

  // Left: 8x8 = 64 GPU threads workgroup grid
  const gx = 14;
  const gy = 32;
  const gridSide = Math.min(w * 0.36, h - 46);
  const cell = gridSide / 8;
  const warpPhase = (t * 2.2) % 8;

  for (let row = 0; row < 8; row++) {
    const wave = Math.max(0, 1 - Math.abs(row - warpPhase) * 0.65);
    for (let col = 0; col < 8; col++) {
      const cx = gx + col * cell;
      const cy = gy + row * cell;
      const isWarp0 = row < 4;
      const baseCol = isWarp0 ? C.sky : C.gold;
      fillRoundRect(
        ctx,
        cx + 1,
        cy + 1,
        cell - 2,
        cell - 2,
        2,
        hexToRgba(baseCol, 0.14 + wave * 0.55),
        hexToRgba(baseCol, 0.35 + wave * 0.5),
        0.8
      );
    }
  }
  ctx.save();
  ctx.font = `500 8.5px ${MONO}`;
  ctx.fillStyle = C.muted;
  ctx.textAlign = 'center';
  ctx.fillText('workgroup(64,1,1)', gx + gridSide / 2, gy + gridSide + 10);
  ctx.restore();

  // Right: Animated fma(a, x, y) output bars & continuous waveform
  const rx = gx + gridSide + 18;
  const ry = 32;
  const rw = w - rx - 14;
  const rh = h - 48;
  fillRoundRect(ctx, rx, ry, rw, rh, 6, C.panel, C.border, 1);

  const maxY = Math.max(10, ...yVals.map((v) => Math.abs(v)));
  const bw = (rw - 24) / Math.max(1, yVals.length);

  // Background FMA wave
  ctx.save();
  ctx.strokeStyle = hexToRgba(C.mint, 0.65);
  ctx.lineWidth = 1.6;
  ctx.beginPath();
  for (let i = 0; i <= 40; i++) {
    const u = i / 40;
    const wx = rx + 10 + u * (rw - 20);
    const val = (aVal * (u * 4 + 1) + (u * 30 + 10)) / (maxY * 1.15);
    const osc = Math.sin(u * 10 - t * 3.5) * 0.04;
    const wy = ry + rh - 18 - clamp(val + osc, 0.05, 0.92) * (rh - 30);
    if (i === 0) ctx.moveTo(wx, wy);
    else ctx.lineTo(wx, wy);
  }
  ctx.stroke();

  yVals.forEach((v, i) => {
    const bx = rx + 12 + i * bw + bw * 0.15;
    const barW = bw * 0.7;
    const norm = clamp(Math.abs(v) / (maxY * 1.15), 0.06, 0.88);
    const bh = norm * (rh - 30);
    const by = ry + rh - 18 - bh;
    fillRoundRect(ctx, bx, by, barW, bh, 3, hexToRgba(C.gold, 0.24), C.gold, 1);
    ctx.font = `600 8.5px ${MONO}`;
    ctx.fillStyle = C.text;
    ctx.textAlign = 'center';
    ctx.fillText(String(v), bx + barW / 2, by - 5);
    ctx.fillStyle = C.muted;
    ctx.fillText(`y[${i}]`, bx + barW / 2, ry + rh - 6);
  });

  ctx.font = `600 8.5px ${MONO}`;
  ctx.fillStyle = C.sky;
  ctx.textAlign = 'left';
  ctx.fillText('fma.rn.f32', rx + 8, ry + 12);
  ctx.restore();
}

// ---------------------------------------------------------------------------
// 16. 16_unified_simd — 3D rotating SIMD prism + 4-lane F32x4 bars
// ---------------------------------------------------------------------------

function render16UnifiedSimd(ctx, w, h, t, state, pointer) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  const vecMatch = state.output.match(/\[([^\]]+)\]/);
  const lanes = vecMatch ? parseAllFloats(vecMatch[1]).slice(0, 4) : [0, 16, 3, 6];
  while (lanes.length < 4) lanes.push(0);
  const redMatch = state.output.match(/reduce_add\s*=\s*(-?\d+(?:\.\d+)?)/);
  const dotMatch = state.output.match(/dot\(x,\s*y\)\s*=\s*(-?\d+(?:\.\d+)?)/);
  const reduceVal = redMatch ? redMatch[1] : String(lanes.reduce((a, b) => a + b, 0));
  const dotVal = dotMatch ? dotMatch[1] : '-3';

  drawHeader(ctx, w, 'UNIFIED SIMD  F32x4 ReLU(a*x+y)', `sum=${reduceVal} dot=${dotVal}`, C.sky);

  // Left: 3D rotating 4-lane rectangular SIMD prism
  const cx = w * 0.25;
  const cy = h * 0.56;
  const scale = Math.min(w * 0.14, h * 0.27);
  const ax = 0.42 + Math.sin(t * 0.7) * 0.2 + (pointer.active ? (pointer.ny - 0.5) * 0.7 : 0);
  const ay = t * 0.85 + (pointer.active ? (pointer.nx - 0.5) * 1.1 : 0);

  const prismVerts = [
    [-1.4, -0.75, -0.75], [1.4, -0.75, -0.75],
    [1.4, 0.75, -0.75], [-1.4, 0.75, -0.75],
    [-1.4, -0.75, 0.75], [1.4, -0.75, 0.75],
    [1.4, 0.75, 0.75], [-1.4, 0.75, 0.75],
  ];
  const proj = prismVerts.map((v) => project3D(rotate3D(v, ax, ay, 0.15), cx, cy, scale, 4.3));

  const endEdges = [[0, 3], [3, 7], [7, 4], [4, 0], [1, 2], [2, 6], [6, 5], [5, 1]];
  const laneRibs = [[0, 1], [3, 2], [7, 6], [4, 5]];
  const laneCols = [C.muted, C.gold, C.sky, C.mint];

  ctx.save();
  ctx.strokeStyle = hexToRgba(C.border, 0.9);
  ctx.lineWidth = 1.2;
  endEdges.forEach(([i, j]) => {
    ctx.beginPath();
    ctx.moveTo(proj[i].x, proj[i].y);
    ctx.lineTo(proj[j].x, proj[j].y);
    ctx.stroke();
  });

  laneRibs.forEach(([i, j], li) => {
    const active = lanes[li] > 0;
    const col = active ? laneCols[li] : C.dim;
    ctx.strokeStyle = col;
    ctx.lineWidth = active ? 2.4 : 1.1;
    ctx.beginPath();
    ctx.moveTo(proj[i].x, proj[i].y);
    ctx.lineTo(proj[j].x, proj[j].y);
    ctx.stroke();

    // Pulse gliding down active SIMD lane
    if (active) {
      const p = (t * 0.9 + li * 0.2) % 1;
      drawGlowDot(ctx, lerp(proj[i].x, proj[j].x, p), lerp(proj[i].y, proj[j].y, p), 3, col, 0.35);
    }
  });
  ctx.restore();

  // Right: 4 synchronized F32x4 lane bars + Mask4 bits
  const rx = w * 0.48;
  const rw = w - rx - 14;
  const maxL = Math.max(1, ...lanes.map((v) => Math.abs(v)));
  const laneNames = ['x', 'y', 'z', 'w'];
  const barH = Math.min(20, (h - 56) / 4 - 4);

  lanes.forEach((v, i) => {
    const by = 34 + i * (barH + 6);
    const active = v > 0;
    const col = active ? laneCols[i] : C.dim;
    const trackX = rx + 24;
    const trackW = rw - 60;

    ctx.save();
    ctx.font = `700 9.5px ${MONO}`;
    ctx.fillStyle = C.muted;
    ctx.textAlign = 'left';
    ctx.textBaseline = 'middle';
    ctx.fillText(`.${laneNames[i]}`, rx, by + barH / 2 + 0.5);

    fillRoundRect(ctx, trackX, by, trackW, barH, 4, C.panel, C.border, 1);
    const fw = active ? Math.max(8, (Math.abs(v) / maxL) * trackW) : 0;
    if (fw > 0) {
      const shimmer = 0.24 + 0.08 * Math.sin(t * 3 + i);
      fillRoundRect(ctx, trackX, by, fw, barH, 4, hexToRgba(col, shimmer), col, 1.2);
    }

    ctx.font = `600 9.5px ${MONO}`;
    ctx.fillStyle = active ? C.text : C.dim;
    ctx.textAlign = 'right';
    ctx.fillText(String(v), rx + rw - 20, by + barH / 2 + 0.5);

    // Mask4 bit pill
    fillRoundRect(
      ctx,
      rx + rw - 15,
      by + 2,
      15,
      barH - 4,
      3,
      active ? hexToRgba(C.mint, 0.2) : C.panel,
      active ? C.mint : C.border,
      1
    );
    ctx.font = `700 8.5px ${MONO}`;
    ctx.fillStyle = active ? C.mint : C.dim;
    ctx.textAlign = 'center';
    ctx.fillText(active ? '1' : '0', rx + rw - 7.5, by + barH / 2 + 0.5);
    ctx.restore();
  });
}

// ---------------------------------------------------------------------------
// 17. 17_soavec_columns — Live 2D SoA particle swarm + 64B AVX2 column strips
// ---------------------------------------------------------------------------

function render17SoavecColumns(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  const p0Match = state.output.match(/p\[0\]\.px=(-?\d+)/);
  const p7Match = state.output.match(/p\[7\]\.px=(-?\d+)/);
  const aligned = !/false/i.test(state.output);
  const p0x = p0Match ? parseInt(p0Match[1], 10) : 2;
  const p7x = p7Match ? parseInt(p7Match[1], 10) : 72;

  drawHeader(
    ctx,
    w,
    `SoaVec<Particle>  p[0].px=${p0x}  p[7].px=${p7x}`,
    aligned ? '64B AVX2' : 'UNALIGNED',
    aligned ? C.mint : C.red
  );

  // Top: 2D particle swarm orbiting smoothly
  const topY = 28;
  const swarmH = Math.max(46, h * 0.40);
  fillRoundRect(ctx, 14, topY, w - 28, swarmH, 5, C.panel, C.border, 1);

  const count = 8;
  for (let i = 0; i < count; i++) {
    const baseU = (i + 0.5) / count;
    const px = 28 + ((baseU + t * 0.08 * (1 + (i % 3) * 0.15)) % 1) * (w - 56);
    const py = topY + swarmH * 0.5 + Math.sin(t * 2.1 + i * 0.85) * (swarmH * 0.28);
    // Velocity trail
    ctx.save();
    ctx.strokeStyle = hexToRgba(C.sky, 0.45);
    ctx.lineWidth = 1.4;
    ctx.beginPath();
    ctx.moveTo(px - 10, py + Math.cos(t * 2.1 + i * 0.85) * 3);
    ctx.lineTo(px, py);
    ctx.stroke();
    ctx.restore();
    drawGlowDot(ctx, px, py, 3.2, i === 0 || i === 7 ? C.gold : C.sky, 0.3);
  }

  // Bottom: Contiguous column memory strips (px[], py[], vx[], vy[]) with AVX2 F32x8 sweep
  const cols = [
    { name: 'px[]', col: C.gold, active: true },
    { name: 'py[]', col: C.sky, active: false },
    { name: 'vx[]', col: C.mint, active: true },
    { name: 'vy[]', col: C.violet, active: false },
  ];
  const stripY0 = topY + swarmH + 10;
  const rowH = Math.max(12, (h - stripY0 - 8) / 4);
  const labelW = 46;
  const cellsX = labelW + 10;
  const cellsW = w - cellsX - 16;
  const cellW = cellsW / 8;
  const sweep = (t * 0.85) % 1;

  cols.forEach((c, ci) => {
    const ry = stripY0 + ci * rowH;
    ctx.save();
    ctx.font = `600 8.5px ${MONO}`;
    ctx.fillStyle = c.col;
    ctx.textAlign = 'right';
    ctx.textBaseline = 'middle';
    ctx.fillText(c.name, labelW, ry + rowH / 2);

    for (let j = 0; j < 8; j++) {
      const cx = cellsX + j * cellW;
      const pulse = c.active ? Math.max(0, 1 - Math.abs(j / 8 - sweep) * 2.5) : 0;
      fillRoundRect(
        ctx,
        cx + 1,
        ry + 1,
        cellW - 2,
        rowH - 2,
        2,
        hexToRgba(c.col, 0.10 + pulse * 0.34),
        hexToRgba(c.col, 0.35 + pulse * 0.55),
        0.9
      );
    }
    ctx.restore();
  });
}

// ---------------------------------------------------------------------------
// 18. 18_gpusoa_vram — 3D orbital N-body mini-scene + 256B warp-32 VRAM strobe
// ---------------------------------------------------------------------------

function render18GpusoaVram(ctx, w, h, t, state, pointer) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);

  const lenMatch = state.output.match(/len=(\d+)/);
  const capMatch = state.output.match(/capacity=(\d+)/);
  const htodMatch = state.output.match(/HtoD=(\d+)B/);
  const dtohMatch = state.output.match(/DtoH\(col0\)=(\d+)B/);
  const len = lenMatch ? parseInt(lenMatch[1], 10) : 50;
  const cap = capMatch ? parseInt(capMatch[1], 10) : 64;
  const htod = htodMatch ? htodMatch[1] : '800';
  const dtoh = dtohMatch ? dtohMatch[1] : '200';

  drawHeader(
    ctx,
    w,
    `LINEAR GpuSoa<Body>  len=${len} -> cap=${cap}`,
    broken ? 'E0302 VRAM LEAK' : '256B WARP-32',
    broken ? C.red : C.mint
  );

  // Left: 3D orbital N-body ring
  const cx = w * 0.27;
  const cy = broken ? h * 0.47 : h * 0.56;
  const scale = Math.min(w * 0.17, h * 0.30);
  const ay = t * (broken ? 0.15 : 0.65) + (pointer.active ? (pointer.nx - 0.5) * 0.8 : 0);
  const ax = 0.55 + (pointer.active ? (pointer.ny - 0.5) * 0.5 : 0);

  const nBodies = clamp(len, 16, 48);
  const pts = [];
  for (let i = 0; i < nBodies; i++) {
    const phi = (i / nBodies) * Math.PI * 2 + t * (broken ? 0.05 : 0.45) * (1 + (i % 3) * 0.15);
    const ring = 0.55 + (i % 5) * 0.13;
    const yOff = Math.sin(i * 1.7) * 0.24;
    const p3 = rotate3D([Math.cos(phi) * ring, yOff, Math.sin(phi) * ring], ax, ay, 0);
    pts.push({ ...project3D(p3, cx, cy, scale, 4.0), idx: i });
  }
  pts.sort((a, b) => a.z - b.z);

  // Central core
  drawGlowDot(ctx, cx, cy, 4.5, broken ? C.red : C.gold, 0.32);

  pts.forEach((p) => {
    const r = clamp(1.3 + p.s * 1.3, 1.2, 3.2);
    const col = broken ? C.red : p.idx % 3 === 0 ? C.gold : C.sky;
    ctx.fillStyle = hexToRgba(col, clamp(0.35 + (p.z + 1) * 0.35, 0.25, 0.95));
    ctx.beginPath();
    ctx.arc(p.x, p.y, r, 0, Math.PI * 2);
    ctx.fill();
  });

  // Right: 256B Warp-32 VRAM block strobe
  const rx = w * 0.50;
  const ry = 32;
  const rw = w - rx - 14;
  const rh = broken ? h - 72 : h - 44;
  fillRoundRect(ctx, rx, ry, rw, rh, 6, C.panel, broken ? C.red : C.border, broken ? 1.4 : 1);

  const strobe = (t * 2.8) % 32;
  const cellW = (rw - 16) / 16;
  const cellH = 12;
  for (let i = 0; i < 32; i++) {
    const row = Math.floor(i / 16);
    const col = i % 16;
    const x = rx + 8 + col * cellW;
    const y = ry + 10 + row * (cellH + 3);
    const isPad = i >= Math.round((len / Math.max(1, cap)) * 32);
    const hit = Math.max(0, 1 - Math.abs(i - strobe) * 0.45);
    const c = broken ? C.red : isPad ? C.dim : C.mint;
    fillRoundRect(
      ctx,
      x + 0.5,
      y,
      cellW - 1.5,
      cellH,
      2,
      hexToRgba(c, isPad ? 0.14 : 0.18 + hit * 0.55),
      hexToRgba(c, 0.5),
      0.8
    );
  }

  ctx.save();
  ctx.font = `600 9px ${MONO}`;
  ctx.textAlign = 'left';
  if (broken) {
    ctx.fillStyle = C.red;
    ctx.fillText('gpu.free() MISSING!', rx + 10, ry + 54);
    ctx.fillStyle = C.muted;
    ctx.fillText('live_vram_leaks = 1', rx + 10, ry + 70);
  } else {
    ctx.fillStyle = C.sky;
    ctx.fillText(`HtoD: ${htod}B  (all cols)`, rx + 10, ry + 52);
    ctx.fillStyle = C.gold;
    ctx.fillText(`DtoH: ${dtoh}B  (col0 only)`, rx + 10, ry + 68);
    ctx.fillStyle = C.mint;
    ctx.fillText('live_vram_leaks: 0  (freed)', rx + 10, ry + 84);
  }
  ctx.restore();

  if (broken) {
    drawErrorBadge(
      ctx,
      w,
      h,
      extractErrorCode(state.diagnostics, 'E0302'),
      'linear GpuSoa<Body> leaked — must call gpu.free()',
      t
    );
  }
}

// ---------------------------------------------------------------------------
// 19. 19_gpu_arena_warp — 32-lane warp reduction tree + Hostcall ring buffer
// ---------------------------------------------------------------------------

function render19GpuArenaWarp(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  const usedMatch = state.output.match(/used=(\d+)B/);
  const rpcsMatch = state.output.match(/served=(\d+)\s+echo=(\d+)/);
  const usedBytes = usedMatch ? usedMatch[1] : '576';
  const rpcs = rpcsMatch ? rpcsMatch[1] : '3';
  const echoVal = rpcsMatch ? rpcsMatch[2] : '2026';

  drawHeader(ctx, w, `WARP-32 ARENA (${usedBytes}B) + HOSTCALL`, `RPCs=${rpcs} echo=${echoVal}`, C.gold);

  // Left: 5-shuffle warp reduction tree (32 -> 16 -> 8 -> 4 -> 2 -> 1 atomic!)
  const tx = 14;
  const tw = w * 0.56;
  const levels = [32, 16, 8, 4, 2, 1];
  const topY = 34;
  const rowGap = (h - 54) / (levels.length - 1);
  const stage = (t * 2.0) % levels.length;

  levels.forEach((cnt, li) => {
    const y = topY + li * rowGap;
    const active = Math.abs(li - stage) < 0.9;
    const col = li === levels.length - 1 ? C.gold : active ? C.mint : C.sky;
    const dots = Math.min(cnt, 16);
    const step = tw / (dots + 1);

    // Connecting tree branches to next level
    if (li < levels.length - 1) {
      const nextDots = Math.min(levels[li + 1], 16);
      const nextStep = tw / (nextDots + 1);
      const ny = topY + (li + 1) * rowGap;
      ctx.save();
      ctx.strokeStyle = hexToRgba(active ? C.mint : C.border, active ? 0.65 : 0.7);
      ctx.lineWidth = active ? 1.2 : 0.8;
      for (let i = 0; i < dots; i++) {
        const x0 = tx + (i + 1) * step;
        const x1 = tx + (Math.floor(i / (dots / nextDots)) + 1) * nextStep;
        ctx.beginPath();
        ctx.moveTo(x0, y);
        ctx.lineTo(x1, ny);
        ctx.stroke();
      }
      ctx.restore();
    }

    for (let i = 0; i < dots; i++) {
      const x = tx + (i + 1) * step;
      if (li === levels.length - 1) {
        drawGlowDot(ctx, x, y, 4.5, C.gold, 0.42);
      } else {
        ctx.fillStyle = col;
        ctx.beginPath();
        ctx.arc(x, y, active ? 2.5 : 1.7, 0, Math.PI * 2);
        ctx.fill();
      }
    }

    ctx.save();
    ctx.font = `600 8px ${MONO}`;
    ctx.fillStyle = active ? col : C.dim;
    ctx.textAlign = 'left';
    ctx.textBaseline = 'middle';
    ctx.fillText(li === levels.length - 1 ? '1 atomic!' : `${cnt}`, tx + tw + 2, y);
    ctx.restore();
  });

  // Right: HostcallServer ring-buffer packet stream
  const rx = w * 0.67;
  const rw = w - rx - 12;
  const rcx = rx + rw / 2;
  const rcy = h * 0.56;
  const rr = Math.min(rw * 0.36, h * 0.27);

  ctx.save();
  ctx.strokeStyle = C.border;
  ctx.lineWidth = 6;
  ctx.beginPath();
  ctx.arc(rcx, rcy, rr, 0, Math.PI * 2);
  ctx.stroke();

  const slots = 8;
  const head = Math.floor(t * 2.6) % slots;
  for (let i = 0; i < slots; i++) {
    const a = (i / slots) * Math.PI * 2 - Math.PI / 2;
    const sx = rcx + Math.cos(a) * rr;
    const sy = rcy + Math.sin(a) * rr;
    const isAct = i === head || i === (head + 7) % slots;
    drawGlowDot(ctx, sx, sy, isAct ? 3.8 : 2.3, i === head ? C.gold : isAct ? C.mint : C.muted, isAct ? 0.35 : 0.1);
  }

  const pktNames = ['println!', `nop(${echoVal})`, 'exit(0)'];
  ctx.font = `600 8.5px ${MONO}`;
  ctx.fillStyle = C.text;
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillText('RING', rcx, rcy - 5);
  ctx.fillStyle = C.gold;
  ctx.fillText(pktNames[head % pktNames.length], rcx, rcy + 7);
  ctx.restore();
}

// ---------------------------------------------------------------------------
// 20. 20_pure_crypto_sha256 — 16x16 SHA-256 bit-matrix identicon from real hex
// ---------------------------------------------------------------------------

function render20PureCryptoSha256(ctx, w, h, t, state) {
  drawGrid(ctx, w, h, 20, state.isBroken);

  const matches = [...state.output.matchAll(/sha256\("([^"]*)"\)\s*=\s*([0-9a-fA-F]{64})/g)].map((m) => ({
    msg: m[1],
    hex: m[2].toLowerCase(),
  }));
  if (matches.length === 0) {
    matches.push(
      { msg: 'abc', hex: 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad' },
      { msg: 'glorious', hex: '8748cb435202bd382f3470f023ca62138a0cd5f6400bfab9f2a2069cca722336' }
    );
  }

  // Compute real bit-flip avalanche % when 2 digests are present
  let diffBits = 0;
  if (matches.length >= 2) {
    for (let i = 0; i < 64; i++) {
      let x = parseInt(matches[0].hex[i], 16) ^ parseInt(matches[1].hex[i], 16);
      while (x) { diffBits += x & 1; x >>= 1; }
    }
  }
  const avPct = matches.length >= 2 ? ((diffBits / 256) * 100).toFixed(1) : '50.0';

  drawHeader(
    ctx,
    w,
    'PURE-GLORIOUS SHA-256  16×16 BIT MATRIX',
    matches.length >= 2 ? `DIFF ${avPct}%` : '256-BIT',
    C.gold
  );

  const show = matches.slice(0, 2);
  const side = Math.min(h - 52, (w - 56) / show.length - 16, 112);
  const cell = side / 16;
  const totalW = show.length * side + (show.length - 1) * 32;
  const startX = (w - totalW) / 2;
  const topY = 30;
  const scanRow = Math.floor(t * 6) % 16;

  show.forEach((item, mi) => {
    const mx = startX + mi * (side + 32);
    const accent = mi === 0 ? C.gold : C.sky;

    fillRoundRect(ctx, mx - 3, topY - 3, side + 6, side + 6, 5, C.panel, hexToRgba(accent, 0.55), 1.1);

    for (let bitIdx = 0; bitIdx < 256; bitIdx++) {
      const nib = parseInt(item.hex[bitIdx >> 2], 16) || 0;
      const bit = (nib >> (3 - (bitIdx & 3))) & 1;
      const row = bitIdx >> 4;
      const col = bitIdx & 15;
      const x = mx + col * cell;
      const y = topY + row * cell;
      const isScan = row === scanRow;

      if (bit) {
        const hiCol = (nib & 3) === 3 ? C.mint : accent;
        ctx.fillStyle = hexToRgba(hiCol, isScan ? 1.0 : 0.78);
        ctx.fillRect(x + 0.5, y + 0.5, cell - 1, cell - 1);
      } else {
        ctx.fillStyle = isScan ? '#262630' : '#1b1b21';
        ctx.fillRect(x + 0.5, y + 0.5, cell - 1, cell - 1);
      }
    }

    ctx.save();
    ctx.font = `600 9px ${MONO}`;
    ctx.fillStyle = accent;
    ctx.textAlign = 'center';
    ctx.fillText(`"${item.msg}"`, mx + side / 2, topY + side + 12);
    ctx.font = `500 8px ${MONO}`;
    ctx.fillStyle = C.muted;
    ctx.fillText(`${item.hex.slice(0, 10)}..${item.hex.slice(-4)}`, mx + side / 2, topY + side + 22);
    ctx.restore();
  });
}

// ---------------------------------------------------------------------------
// 21. 21_covey_static_safety — Orbiting Covey ECS entities & alias cross-hairs
// ---------------------------------------------------------------------------

function render21CoveyStaticSafety(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);

  const posMatch = state.output.match(/pos\.x\s*=\s*(-?\d+)/);
  const dxMatch = state.source.match(/dx:\s*(-?\d+)/);
  const posX = posMatch ? parseInt(posMatch[1], 10) : 15;
  const dx = dxMatch ? parseInt(dxMatch[1], 10) : 5;

  drawHeader(
    ctx,
    w,
    broken ? 'COVEY ECS QUERY ALIAS REJECTED' : `COVEY ECS DISJOINT QUERY  pos.x=${posX}`,
    broken ? 'E0200 ALIAS' : '0 RUNTIME LOCKS',
    broken ? C.red : C.mint
  );

  // Left: Orbiting ECS entities
  const cx = w * 0.29;
  const cy = broken ? h * 0.47 : h * 0.55;
  const orbitR = Math.min(w * 0.17, h * 0.30);

  // Orbit track
  ctx.save();
  ctx.strokeStyle = broken ? hexToRgba(C.red, 0.35) : hexToRgba(C.border, 0.9);
  ctx.lineWidth = 1.2;
  ctx.beginPath();
  ctx.arc(cx, cy, orbitR, 0, Math.PI * 2);
  ctx.stroke();
  ctx.restore();

  const speed = clamp(Math.abs(dx) * 0.16, 0.35, 2.2) * (dx < 0 ? -1 : 1);
  const nEnt = 6;
  for (let i = 0; i < nEnt; i++) {
    const ang = (i / nEnt) * Math.PI * 2 + t * (broken ? 0.1 : speed);
    const r = orbitR * (i % 2 === 0 ? 1 : 0.62);
    const ex = cx + Math.cos(ang) * r;
    const ey = cy + Math.sin(ang) * r;

    // Velocity trail arc
    ctx.save();
    ctx.strokeStyle = hexToRgba(broken ? C.red : C.sky, 0.55);
    ctx.lineWidth = 1.6;
    ctx.beginPath();
    ctx.arc(cx, cy, r, ang - 0.35 * Math.sign(speed || 1), ang);
    ctx.stroke();
    ctx.restore();

    drawGlowDot(ctx, ex, ey, 3.6, broken ? C.red : i % 2 === 0 ? C.gold : C.mint, 0.32);
  }

  // Alias cross-hair when broken
  if (broken) {
    const pulse = 1 + 0.12 * Math.sin(t * 7);
    ctx.save();
    ctx.strokeStyle = C.red;
    ctx.lineWidth = 1.6;
    ctx.beginPath();
    ctx.arc(cx, cy, 18 * pulse, 0, Math.PI * 2);
    ctx.moveTo(cx - 26, cy); ctx.lineTo(cx + 26, cy);
    ctx.moveTo(cx, cy - 26); ctx.lineTo(cx, cy + 26);
    ctx.stroke();
    ctx.restore();
  }

  // Right: Component column access table
  const rx = w * 0.54;
  const rw = w - rx - 14;
  const colY1 = 36;
  const colY2 = broken ? 76 : 84;

  drawBoxNode(ctx, rx, colY1, rw, 34, 'Write<Pos>', broken ? 'CONFLICT!' : `pos.x = ${posX}`, broken ? C.red : C.gold, true);
  drawBoxNode(
    ctx,
    rx,
    colY2,
    rw,
    34,
    broken ? 'Read<Pos>' : 'Read<Vel>',
    broken ? 'same column Pos' : `dx = ${dx} (disjoint)`,
    broken ? C.red : C.sky,
    broken
  );

  if (broken) {
    drawSpark(ctx, rx + rw - 18, (colY1 + 34 + colY2) / 2, t, C.red, 8, 12);
    drawErrorBadge(
      ctx,
      w,
      h,
      extractErrorCode(state.diagnostics, 'E0200'),
      '(Pos, Pos) does not implement DistinctComponents',
      t
    );
  } else {
    drawPill(ctx, rx, colY2 + 42, 'DistinctComponents(Pos, Vel) ✓', C.mint, 0.14, 9);
  }
}

// ---------------------------------------------------------------------------
// 22. 22_unsafe_intrinsics — 64-bit AtomicU64 CAS bit-lanes + unaligned cursor
// ---------------------------------------------------------------------------

function render22UnsafeIntrinsics(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);

  const casMatch = state.output.match(/CAS:\s*(\d+)\s*->\s*(\d+)/);
  const oldV = casMatch ? parseInt(casMatch[1], 10) : 41;
  const nowV = casMatch ? parseInt(casMatch[2], 10) : 42;
  const popMatch = state.output.match(/popcnt[^=]*=\s*(\d+)/);
  const popcnt = popMatch ? popMatch[1] : '8';
  const u32Match = state.output.match(/0x([0-9a-fA-F]+)/);
  const hexU32 = u32Match ? `0x${u32Match[1]}` : '0x12345678';

  drawHeader(
    ctx,
    w,
    'SAFE AtomicU64 CAS vs unsafe RAW PTR',
    broken ? 'E0200 UNSAFE GATE' : `popcnt=${popcnt}`,
    broken ? C.red : C.sky
  );

  // Top: 16-bit low window of AtomicU64 transitioning oldV -> nowV
  const padX = 14;
  const stripW = w - 28;
  const showAfter = Math.floor(t * 0.9) % 2 === 1;
  const curVal = showAfter ? nowV : oldV;

  ctx.save();
  ctx.font = `600 9px ${MONO}`;
  ctx.fillStyle = C.sky;
  ctx.textAlign = 'left';
  ctx.fillText(`AtomicU64 CAS: ${oldV} -> ${nowV}  (live=${curVal})`, padX, 34);
  ctx.restore();

  const bits = 16;
  const bw = (stripW - (bits - 1) * 2) / bits;
  const bitY = 40;
  for (let i = 0; i < bits; i++) {
    const bitPos = bits - 1 - i;
    const bVal = (curVal >> bitPos) & 1;
    const flipped = (((oldV ^ nowV) >> bitPos) & 1) === 1;
    const x = padX + i * (bw + 2);
    const col = flipped ? C.gold : bVal ? C.mint : C.dim;
    fillRoundRect(
      ctx,
      x,
      bitY,
      bw,
      20,
      3,
      bVal ? hexToRgba(col, 0.25) : C.panel,
      flipped ? C.gold : bVal ? col : C.border,
      flipped ? 1.4 : 0.9
    );
    ctx.save();
    ctx.font = `700 9px ${MONO}`;
    ctx.fillStyle = bVal ? col : C.dim;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(String(bVal), x + bw / 2, bitY + 10.5);
    ctx.restore();
  }

  // Bottom: 6-byte unaligned u32 read window [00, 78, 56, 34, 12, 00]
  const bytes = ['00', '78', '56', '34', '12', '00'];
  const memY = broken ? 78 : 88;
  const byteW = Math.min(48, (stripW - 110) / 6);
  const memX = padX;

  ctx.save();
  ctx.font = `600 9px ${MONO}`;
  ctx.fillStyle = broken ? C.red : C.gold;
  ctx.textAlign = 'left';
  ctx.fillText(
    broken ? 'read_unaligned_u32(addr + 1)  [NO unsafe BLOCK!]' : `unsafe { read_unaligned_u32(+1) } -> ${hexU32}`,
    memX,
    memY - 6
  );
  ctx.restore();

  bytes.forEach((b, i) => {
    const x = memX + i * (byteW + 4);
    const inWin = i >= 1 && i <= 4;
    const col = broken && inWin ? C.red : inWin ? C.gold : C.border;
    fillRoundRect(
      ctx,
      x,
      memY,
      byteW,
      26,
      4,
      inWin ? hexToRgba(col, 0.16) : C.panel,
      col,
      inWin ? 1.4 : 1
    );
    ctx.save();
    ctx.font = `600 9.5px ${MONO}`;
    ctx.fillStyle = inWin ? C.text : C.dim;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(`0x${b}`, x + byteW / 2, memY + 13.5);
    ctx.restore();
  });

  // Unaligned cursor bracket over bytes[1..4]
  const winX = memX + (byteW + 4) - 2;
  const winW = 4 * (byteW + 4);
  const gateCol = broken ? C.red : C.mint;
  ctx.save();
  ctx.strokeStyle = gateCol;
  ctx.lineWidth = 1.8;
  ctx.strokeRect(winX, memY - 2, winW, 30);

  // Right status box: unsafe gate
  const gx = memX + 6 * (byteW + 4) + 8;
  const gw = Math.max(66, w - gx - 14);
  drawBoxNode(
    ctx,
    gx,
    memY - 2,
    gw,
    30,
    broken ? 'LOCKED' : 'unsafe {}',
    broken ? 'safe fn!' : 'explicit',
    gateCol,
    true
  );
  ctx.restore();

  if (broken) {
    drawSpark(ctx, winX + winW / 2, memY + 13, t, C.red, 8, 13);
    drawErrorBadge(
      ctx,
      w,
      h,
      extractErrorCode(state.diagnostics, 'E0200'),
      'read_unaligned_u32 requires an unsafe block',
      t
    );
  }
}

// ---------------------------------------------------------------------------
// Generic Fallback Renderer (for preview IDs or future micro-examples)
// ---------------------------------------------------------------------------

function renderFallback(ctx, w, h, t, state) {
  const broken = state.isBroken;
  drawGrid(ctx, w, h, 20, broken);
  drawHeader(ctx, w, 'GLORIOUS LIVE RUNTIME', broken ? 'ERROR' : 'OK', broken ? C.red : C.mint);

  const seed = hashString(state.output + state.source);
  ctx.save();
  ctx.strokeStyle = broken ? C.red : C.sky;
  ctx.lineWidth = 1.8;
  ctx.beginPath();
  for (let i = 0; i <= 48; i++) {
    const u = i / 48;
    const x = 16 + u * (w - 32);
    const y = h * 0.54 + Math.sin(u * 8 + t * 2.2 + (seed % 7)) * 22 * Math.sin(u * Math.PI);
    if (i === 0) ctx.moveTo(x, y);
    else ctx.lineTo(x, y);
  }
  ctx.stroke();
  ctx.restore();

  if (broken) {
    drawErrorBadge(ctx, w, h, extractErrorCode(state.diagnostics, 'ERROR'), extractErrorSnippet(state.diagnostics), t);
  }
}

// ---------------------------------------------------------------------------
// Registry — ALL 22 manifest.json IDs matched 100% verbatim
// ---------------------------------------------------------------------------

const RENDERERS = {
  '01_linear_resource': render01LinearResource,
  '02_library_if_else': render02LibraryIfElse,
  '03_scoped_labels': render03ScopedLabels,
  '04_custom_control_flow': render04CustomControlFlow,
  '05_custom_operators': render05CustomOperators,
  '06_maybe_uninit': render06MaybeUninit,
  '07_pure_vs_effects': render07PureVsEffects,
  '08_swap_handler': render08SwapHandler,
  '09_yield_generator': render09YieldGenerator,
  '10_multishot_choose': render10MultishotChoose,
  '11_zero_color_async': render11ZeroColorAsync,
  '12_spread_tuples': render12SpreadTuples,
  '13_comptime_lut': render13ComptimeLut,
  '14_reflect_for_fields': render14ReflectForFields,
  '15_gpu_kernel_saxpy': render15GpuKernelSaxpy,
  '16_unified_simd': render16UnifiedSimd,
  '17_soavec_columns': render17SoavecColumns,
  '18_gpusoa_vram': render18GpusoaVram,
  '19_gpu_arena_warp': render19GpuArenaWarp,
  '20_pure_crypto_sha256': render20PureCryptoSha256,
  '21_covey_static_safety': render21CoveyStaticSafety,
  '22_unsafe_intrinsics': render22UnsafeIntrinsics,
  // Preview fallback aliases from landing.js
  'preview-linear-tx': render01LinearResource,
  'preview-effects': render07PureVsEffects,
  'preview-gpu-saxpy': render15GpuKernelSaxpy,
};

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

export function mountMicroVisual(id, canvas, initialState = {}) {
  if (!canvas || typeof canvas.getContext !== 'function') {
    return { update() {}, destroy() {} };
  }

  const ctx = canvas.getContext('2d');
  if (!ctx) {
    return { update() {}, destroy() {} };
  }

  const renderer = RENDERERS[id] || renderFallback;
  let state = normalizeState(initialState);
  let destroyed = false;
  let visible = typeof IntersectionObserver === 'undefined';
  let rafId = null;
  let startTime = typeof performance !== 'undefined' ? performance.now() : Date.now();
  let lastUpdateTime = startTime;
  let cssW = 420;
  let cssH = 176;
  let drawW = 420;
  let drawH = 176;
  let uiScale = 1;

  const pointer = { x: 0, y: 0, nx: 0.5, ny: 0.5, active: false };

  function syncCanvasSize() {
    const dpr = Math.min(2, (typeof window !== 'undefined' && window.devicePixelRatio) || 1);
    const rectW = canvas.clientWidth || (typeof canvas.getBoundingClientRect === 'function' ? canvas.getBoundingClientRect().width : 0);
    const rectH = canvas.clientHeight || (typeof canvas.getBoundingClientRect === 'function' ? canvas.getBoundingClientRect().height : 0);
    cssW = Math.max(180, Math.round(rectW || canvas.width || 420));
    cssH = Math.max(120, Math.round(rectH || canvas.height || 176));
    uiScale = clamp(cssW / 440, 0.9, 3.5);
    drawW = cssW / uiScale;
    drawH = cssH / uiScale;

    const targetW = Math.round(cssW * dpr);
    const targetH = Math.round(cssH * dpr);
    if (canvas.width !== targetW || canvas.height !== targetH) {
      canvas.width = targetW;
      canvas.height = targetH;
    }
    if (typeof ctx.setTransform === 'function') {
      ctx.setTransform(dpr * uiScale, 0, 0, dpr * uiScale, 0, 0);
    }
  }

  function drawFrame(nowMs) {
    if (destroyed) return;
    syncCanvasSize();
    const t = Math.max(0, (nowMs - startTime) * 0.001);
    const pulse = clamp(1 - (nowMs - lastUpdateTime) / 650, 0, 1);

    ctx.save();
    renderer(ctx, drawW, drawH, t, state, pointer);
    drawPulseOverlay(ctx, drawW, drawH, pulse, state.isBroken);
    ctx.restore();
  }

  function tick(nowMs) {
    if (destroyed || !visible) {
      rafId = null;
      return;
    }
    drawFrame(nowMs);
    if (typeof requestAnimationFrame === 'function') {
      rafId = requestAnimationFrame(tick);
    }
  }

  function startLoop() {
    if (destroyed || !visible || rafId !== null) return;
    if (typeof requestAnimationFrame === 'function') {
      rafId = requestAnimationFrame(tick);
    }
  }

  function stopLoop() {
    if (rafId !== null && typeof cancelAnimationFrame === 'function') {
      cancelAnimationFrame(rafId);
      rafId = null;
    }
  }

  // Viewport visibility gating via IntersectionObserver
  let io = null;
  if (typeof IntersectionObserver !== 'undefined') {
    io = new IntersectionObserver(
      (entries) => {
        for (const entry of entries) {
          visible = entry.isIntersecting;
          if (visible) startLoop();
          else stopLoop();
        }
      },
      { threshold: 0.02 }
    );
    io.observe(canvas);
  }

  // Responsive ResizeObserver
  let ro = null;
  if (typeof ResizeObserver !== 'undefined') {
    ro = new ResizeObserver(() => {
      if (!destroyed) drawFrame(typeof performance !== 'undefined' ? performance.now() : Date.now());
    });
    ro.observe(canvas);
  }

  // Subtle interactive pointer hover
  function onPointerMove(ev) {
    if (typeof canvas.getBoundingClientRect !== 'function') return;
    const r = canvas.getBoundingClientRect();
    if (r.width <= 0 || r.height <= 0) return;
    pointer.x = ev.clientX - r.left;
    pointer.y = ev.clientY - r.top;
    pointer.nx = clamp(pointer.x / r.width, 0, 1);
    pointer.ny = clamp(pointer.y / r.height, 0, 1);
    pointer.active = true;
  }

  function onPointerLeave() {
    pointer.active = false;
    pointer.nx = 0.5;
    pointer.ny = 0.5;
  }

  if (typeof canvas.addEventListener === 'function') {
    canvas.addEventListener('pointermove', onPointerMove, { passive: true });
    canvas.addEventListener('pointerleave', onPointerLeave, { passive: true });
  }

  // Immediate first render so the card is crisp before scroll/RAF
  drawFrame(startTime);
  if (visible) startLoop();

  return {
    update(newState) {
      if (destroyed) return;
      state = normalizeState(newState);
      lastUpdateTime = typeof performance !== 'undefined' ? performance.now() : Date.now();
      drawFrame(lastUpdateTime);
    },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      stopLoop();
      if (io) {
        io.disconnect();
        io = null;
      }
      if (ro) {
        ro.disconnect();
        ro = null;
      }
      if (typeof canvas.removeEventListener === 'function') {
        canvas.removeEventListener('pointermove', onPointerMove);
        canvas.removeEventListener('pointerleave', onPointerLeave);
      }
    },
  };
}
