(function () {
  var box = document.getElementById('search');
  var list = document.getElementById('results');
  if (!box || !list || typeof SEARCH_INDEX === 'undefined') return;
  box.addEventListener('input', function () {
    var words = box.value.toLowerCase().split(/\s+/).filter(function (w) { return w; });
    list.textContent = '';
    if (words.length === 0) return;
    var shown = 0;
    for (var i = 0; i < SEARCH_INDEX.length && shown < 100; i++) {
      var e = SEARCH_INDEX[i];
      var path = e.path.toLowerCase();
      if (!words.every(function (w) { return path.indexOf(w) >= 0; })) continue;
      var li = document.createElement('li');
      var a = document.createElement('a');
      a.href = e.href;
      a.textContent = e.path;
      li.appendChild(document.createTextNode(e.kind + ' '));
      li.appendChild(a);
      if (e.doc) li.appendChild(document.createTextNode(' — ' + e.doc));
      list.appendChild(li);
      shown++;
    }
  });
})();
