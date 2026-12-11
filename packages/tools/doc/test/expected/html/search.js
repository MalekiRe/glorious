(function () {
  'use strict';
  var root = (document.body && document.body.getAttribute('data-root')) || '';
  // Theme toggle
  var themeBtn = document.getElementById('theme-toggle');
  function applyTheme(t) {
    document.documentElement.setAttribute('data-theme', t);
    if (themeBtn) {
      themeBtn.textContent = t === 'light' ? '\u263E' : '\u2600';
      themeBtn.title = t === 'light' ? 'Switch to dark theme' : 'Switch to light theme';
    }
  }
  var savedTheme = null;
  try { savedTheme = localStorage.getItem('glorious-doc-theme'); } catch (e) {}
  applyTheme(savedTheme || (window.matchMedia && window.matchMedia('(prefers-color-scheme: light)').matches ? 'light' : 'dark'));
  if (themeBtn) {
    themeBtn.addEventListener('click', function () {
      var next = document.documentElement.getAttribute('data-theme') === 'light' ? 'dark' : 'light';
      applyTheme(next);
      try { localStorage.setItem('glorious-doc-theme', next); } catch (e) {}
    });
  }
  // Mobile sidebar toggle
  var menuBtn = document.getElementById('menu-toggle');
  var sidebar = document.querySelector('.sidebar');
  if (menuBtn && sidebar) {
    menuBtn.addEventListener('click', function () { sidebar.classList.toggle('open'); });
  }
  // Fuzzy search engine
  var box = document.getElementById('search');
  var panel = document.getElementById('search-panel');
  var pageBody = document.getElementById('page-content');
  var list = document.getElementById('results');
  var countEl = document.getElementById('search-count');
  if (!box || !list || typeof SEARCH_INDEX === 'undefined') return;
  var selectedIdx = 0;
  var currentHits = [];
  function isInput(el) {
    if (!el) return false;
    var tag = el.tagName;
    return tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || el.isContentEditable;
  }
  function fuzzyScore(needle, hay) {
    if (!needle) return 1;
    if (hay === needle) return 1000;
    var idx = hay.indexOf(needle);
    if (idx === 0) return 800 - hay.length;
    if (idx > 0) {
      var prev = hay.charAt(idx - 1);
      var boundary = (prev === ':' || prev === '_' || prev === '.' || prev === ' ');
      return (boundary ? 650 : 500) - idx - hay.length * 0.2;
    }
    // Subsequence match
    var ni = 0, score = 0, streak = 0;
    for (var hi = 0; hi < hay.length && ni < needle.length; hi++) {
      if (hay.charAt(hi) === needle.charAt(ni)) {
        streak++;
        score += 10 + streak * 6;
        if (hi === 0 || hay.charAt(hi - 1) === ':' || hay.charAt(hi - 1) === '_') score += 15;
        ni++;
      } else {
        streak = 0;
      }
    }
    return ni === needle.length ? Math.max(1, 200 + score - hay.length) : 0;
  }
  function parseQuery(raw) {
    var tokens = raw.trim().split(/\s+/).filter(function (t) { return t.length > 0; });
    var kinds = [], effects = [], linearities = [], terms = [];
    var knownKinds = { fn: 1, struct: 1, enum: 1, trait: 1, effect: 1, const: 1, let: 1, type: 1, module: 1, mod: 1, method: 1, op: 1, field: 1, variant: 1 };
    for (var i = 0; i < tokens.length; i++) {
      var tok = tokens[i];
      var low = tok.toLowerCase();
      if (tok.charAt(0) === '/' && tok.length > 1) {
        effects.push(low.slice(1));
      } else if (low.indexOf('effect:') === 0 && low.length > 7) {
        effects.push(low.slice(7));
      } else if (low.indexOf('use:') === 0 && low.length > 4) {
        linearities.push(low.slice(4));
      } else if (tok.indexOf(':') > 0 && tok.indexOf('::') < 0) {
        var p = tok.indexOf(':');
        var k = tok.slice(0, p).toLowerCase();
        var rest = tok.slice(p + 1);
        if (knownKinds[k]) {
          kinds.push(k === 'mod' ? 'module' : k);
          if (rest) terms.push(rest.toLowerCase());
        } else {
          terms.push(low);
        }
      } else if (i === 0 && tokens.length > 1 && knownKinds[low]) {
        kinds.push(low === 'mod' ? 'module' : low);
      } else {
        terms.push(low);
      }
    }
    return { kinds: kinds, effects: effects, linearities: linearities, terms: terms };
  }
  function matchesEffect(e, want) {
    var effs = e.effects || [];
    if (want === 'pure') return !!e.pure;
    if (e.kind === 'effect' && e.name.toLowerCase().indexOf(want) >= 0) return true;
    for (var i = 0; i < effs.length; i++) {
      if (effs[i].toLowerCase().indexOf(want) >= 0) return true;
    }
    return false;
  }
  function matchesLinearity(e, want) {
    if (want === 'drop') return !!e.drop;
    if (e.linearity && e.linearity.toLowerCase().indexOf(want) >= 0) return true;
    if (want === 'affine' && e.drop) return true;
    return false;
  }
  function scoreEntry(e, q) {
    if (q.kinds.length > 0 && q.kinds.indexOf(e.kind) < 0) return 0;
    for (var i = 0; i < q.effects.length; i++) {
      if (!matchesEffect(e, q.effects[i])) return 0;
    }
    for (var j = 0; j < q.linearities.length; j++) {
      if (!matchesLinearity(e, q.linearities[j])) return 0;
    }
    if (q.terms.length === 0) return 100;
    var nameLow = e.name.toLowerCase();
    var pathLow = e.path.toLowerCase();
    var docLow = (e.doc || '').toLowerCase();
    var total = 0;
    for (var t = 0; t < q.terms.length; t++) {
      var w = q.terms[t];
      var s = fuzzyScore(w, nameLow) * 2;
      var sp = fuzzyScore(w, pathLow);
      if (sp > s) s = sp;
      if (s === 0 && (w === 'linear' || w === 'affine' || w === 'drop' || w === 'copy' || w === 'relevant') && matchesLinearity(e, w)) s = 700;
      if (s === 0 && w === 'pure' && e.pure) s = 600;
      if (s === 0 && matchesEffect(e, w)) s = 550;
      if (s === 0 && docLow.indexOf(w) >= 0) s = 120;
      if (s === 0) return 0;
      total += s;
    }
    return total;
  }
  function mkSpan(cls, txt) {
    var s = document.createElement('span');
    s.className = cls;
    s.textContent = txt;
    return s;
  }
  function updateSelection() {
    var items = list.children;
    for (var i = 0; i < items.length; i++) {
      if (i === selectedIdx) {
        items[i].classList.add('selected');
        items[i].scrollIntoView({ block: 'nearest' });
      } else {
        items[i].classList.remove('selected');
      }
    }
  }
  function closeSearch() {
    if (panel) panel.classList.remove('open');
    if (pageBody) pageBody.style.display = '';
    list.textContent = '';
    currentHits = [];
  }
  function runSearch() {
    var raw = box.value.trim();
    if (!raw) { closeSearch(); return; }
    if (panel) panel.classList.add('open');
    if (pageBody) pageBody.style.display = 'none';
    var q = parseQuery(raw);
    var hits = [];
    for (var i = 0; i < SEARCH_INDEX.length; i++) {
      var sc = scoreEntry(SEARCH_INDEX[i], q);
      if (sc > 0) hits.push({ e: SEARCH_INDEX[i], s: sc });
    }
    hits.sort(function (a, b) { return b.s - a.s || a.e.path.localeCompare(b.e.path); });
    currentHits = hits.slice(0, 80);
    selectedIdx = 0;
    if (countEl) countEl.textContent = hits.length + (hits.length === 1 ? ' result' : ' results') + (hits.length > 80 ? ' (showing top 80)' : '');
    list.textContent = '';
    for (var k = 0; k < currentHits.length; k++) {
      var e = currentHits[k].e;
      var li = document.createElement('li');
      if (k === 0) li.className = 'selected';
      var a = document.createElement('a');
      a.className = 'res-link';
      a.href = root + e.href;
      var top = document.createElement('div');
      top.className = 'res-top';
      top.appendChild(mkSpan('kind-tag kind-' + e.kind, e.kind));
      top.appendChild(mkSpan('res-path', e.path));
      if (e.linearity === 'linear') top.appendChild(mkSpan('badge badge-linear', 'Linear Use<[1, 1]>'));
      else if (e.linearity === 'affine' && e.drop) top.appendChild(mkSpan('badge badge-affine', 'Affine / Drop'));
      else if (e.linearity === 'affine') top.appendChild(mkSpan('badge badge-affine', 'Affine Use<[0, 1]>'));
      else if (e.drop) top.appendChild(mkSpan('badge badge-affine', 'Affine / Drop'));
      else if (e.linearity === 'copy') top.appendChild(mkSpan('badge badge-copy', 'Copy'));
      else if (e.linearity === 'relevant') top.appendChild(mkSpan('badge badge-relevant', 'Relevant Use<[1, *]>'));
      if (e.pure) top.appendChild(mkSpan('pill pill-pure', 'pure'));
      if (e.effects && e.effects.length > 0) {
        for (var m = 0; m < e.effects.length; m++) {
          var ef = e.effects[m];
          var shortEf = ef.indexOf('<') < 0 && ef.lastIndexOf('::') >= 0 ? ef.slice(ef.lastIndexOf('::') + 2) : ef;
          top.appendChild(mkSpan('pill pill-eff', '/ ' + shortEf));
        }
      }
      a.appendChild(top);
      if (e.doc) {
        var d = document.createElement('div');
        d.className = 'res-doc';
        d.textContent = e.doc;
        a.appendChild(d);
      }
      li.appendChild(a);
      list.appendChild(li);
    }
  }
  box.addEventListener('input', runSearch);
  box.addEventListener('keydown', function (ev) {
    if (ev.key === 'ArrowDown') {
      ev.preventDefault();
      if (currentHits.length > 0) { selectedIdx = (selectedIdx + 1) % currentHits.length; updateSelection(); }
    } else if (ev.key === 'ArrowUp') {
      ev.preventDefault();
      if (currentHits.length > 0) { selectedIdx = (selectedIdx - 1 + currentHits.length) % currentHits.length; updateSelection(); }
    } else if (ev.key === 'Enter') {
      if (currentHits.length > 0 && currentHits[selectedIdx]) {
        ev.preventDefault();
        window.location.href = root + currentHits[selectedIdx].e.href;
      }
    } else if (ev.key === 'Escape') {
      box.value = '';
      closeSearch();
      box.blur();
    }
  });
  document.addEventListener('keydown', function (ev) {
    if ((ev.key === '/' || ev.key === 's') && !ev.ctrlKey && !ev.metaKey && !ev.altKey && !isInput(document.activeElement)) {
      ev.preventDefault();
      box.focus();
      box.select();
    } else if (ev.key === 'Escape' && panel && panel.classList.contains('open')) {
      box.value = '';
      closeSearch();
      box.blur();
    }
  });
  var hints = document.querySelectorAll('.search-hints code');
  for (var h = 0; h < hints.length; h++) {
    hints[h].addEventListener('click', function () {
      box.value = this.textContent;
      box.focus();
      runSearch();
    });
  }
})();
