/* Undo: the shell. One cloud of dots is shared by every room; rooms only
   say where the dots should be, and the cloud flows from one to the next. */
var U = (function () {
  'use strict';
  const $ = id => document.getElementById(id);
  const calm = matchMedia('(prefers-reduced-motion: reduce)');
  const MAX = 1900;
  const cv = $('sky'), cx = cv.getContext('2d', { alpha: false });
  const stageEl = $('stage'), undoBtn = $('undo');

  // night to day
  const PAL = {
    dark:       { bg: '#131015', ink: '#efe9ee', dot: '#efe9ee', hot: '#ff8f7a', on: '#131015' },
    thing:      { bg: '#4a1024', ink: '#ffe9ea', dot: '#ffc9c9', hot: '#ffb3a0', on: '#33071a' },
    way:        { bg: '#cf3a22', ink: '#fffaf6', dot: '#ffe3d2', hot: '#2b0a12', on: '#fff1ea' },
    arrow:      { bg: '#f6b62e', ink: '#24130a', dot: '#24130a', hot: '#a81838', on: '#fff4df' },
    forgetting: { bg: '#f3f6f8', ink: '#12141c', dot: '#12141c', hot: '#2a3cff', on: '#ffffff' }
  };
  PAL.return = PAL.dark;
  const rgb = h => [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16));
  for (const k in PAL) for (const c in PAL[k]) if (typeof PAL[k][c] === 'string') PAL[k][c] = rgb(PAL[k][c]);
  const css = c => 'rgb(' + c.map(v => Math.round(v)).join(',') + ')';
  const mix = (a, b, t) => a.map((v, i) => v + (b[i] - v) * t);
  const lerp = (a, b, t) => a + (b - a) * t, clamp = (v, a, b) => Math.max(a, Math.min(b, v));
  const ease = t => t < 0 ? 0 : t > 1 ? 1 : 1 - Math.pow(1 - t, 3), swing = t => t < 0 ? 0 : t > 1 ? 1 : t * t * (3 - 2 * t);

  const D = { // the cloud: position, radius, opacity, warmth
    x: new Float32Array(MAX), y: new Float32Array(MAX), r: new Float32Array(MAX), a: new Float32Array(MAX), c: new Float32Array(MAX),
    fx: new Float32Array(MAX), fy: new Float32Array(MAX), fr: new Float32Array(MAX), fa: new Float32Array(MAX), fc: new Float32Array(MAX)
  };
  const U = { $, D, MAX, cx, stageEl, undoBtn, lerp, clamp, ease, swing, mix, css, PAL, calm: () => calm.matches, S: { x: 0, y: 0, w: 1, h: 1, cx: 0, cy: 0, s: 1 }, rooms: [], moves: 0, snaps: [], t: 0, pal: { ...PAL.dark } };

  let morph = 1, morphLen = 1.5, palFrom = PAL.dark, palTo = PAL.dark, palT = 1, room = null, W = 0, H = 0, dpr = 1, last = 0, touched = false, snapClock = 0;

  U.set = (i, x, y, r, a, c) => { D.x[i] = x; D.y[i] = y; D.r[i] = r; D.a[i] = a; D.c[i] = c || 0; };
  U.hideFrom = i => { for (; i < MAX; i++) { D.a[i] = 0; D.r[i] = 0; D.x[i] = U.S.cx + (i % 40 - 20) * U.S.s * .02; D.y[i] = U.S.cy + ((i * 7) % 40 - 20) * U.S.s * .02; } };
  U.flow = len => { // begin a morph from what is on screen now
    D.fx.set(shown.x); D.fy.set(shown.y); D.fr.set(shown.r); D.fa.set(shown.a); D.fc.set(shown.c);
    morph = calm.matches ? 1 : 0; morphLen = len || 1.5;
  };
  const shown = { x: new Float32Array(MAX), y: new Float32Array(MAX), r: new Float32Array(MAX), a: new Float32Array(MAX), c: new Float32Array(MAX) };
  U.shown = shown; U.arrived = () => swing((morph - .45) / .55);

  U.paint = function (name, len) { palFrom = { ...U.pal }; palTo = typeof name === 'string' ? PAL[name] : name; palT = calm.matches ? 1 : 0; U.palLen = len || 1.5; if (palT === 1) applyPal(1); };
  function applyPal(t) {
    for (const k of ['bg', 'ink', 'dot', 'hot', 'on']) U.pal[k] = mix(palFrom[k], palTo[k], t);
    const s = document.documentElement.style;
    s.setProperty('--bg', css(U.pal.bg)); s.setProperty('--ink', css(U.pal.ink)); s.setProperty('--hot', css(U.pal.hot)); s.setProperty('--on-hot', css(U.pal.on));
    s.colorScheme = U.pal.bg[1] > 128 ? 'light' : 'dark';
  }
  U.inkA = a => 'rgba(' + U.pal.ink.map(Math.round).join(',') + ',' + a + ')';
  U.hotA = a => 'rgba(' + U.pal.hot.map(Math.round).join(',') + ',' + a + ')';

  function size() {
    W = innerWidth; H = innerHeight; dpr = Math.min(2, devicePixelRatio || 1);
    cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
    const b = stageEl.getBoundingClientRect(), S = U.S;
    S.x = b.left; S.y = b.top; S.w = Math.max(60, b.width); S.h = Math.max(60, b.height); S.cx = b.left + b.width / 2; S.cy = b.top + b.height / 2; S.s = Math.min(S.w, S.h);
    if (room && room.resize) room.resize();
  }

  const STEPS = 5, buckets = new Map();
  function drawDots() {
    const S = shown; buckets.clear();
    for (let i = 0; i < MAX; i++) {
      const a = S.a[i]; if (a < .02 || S.r[i] < .15) continue;
      const k = Math.round(S.c[i] * STEPS) * 20 + Math.round(clamp(a, 0, 1) * 10);
      let b = buckets.get(k); if (!b) buckets.set(k, b = []); b.push(i);
    }
    for (const [k, b] of buckets) {
      const c = mix(U.pal.dot, U.pal.hot, Math.floor(k / 20) / STEPS);
      cx.fillStyle = css(c); cx.globalAlpha = (k % 20) / 10; cx.beginPath();
      for (const i of b) { const r = S.r[i]; cx.moveTo(S.x[i] + r, S.y[i]); cx.arc(S.x[i], S.y[i], r, 0, 6.2832); }
      cx.fill();
    }
    cx.globalAlpha = 1;
  }

  U.snap = function () { // remember this moment, so the last room can take it back
    if (U.replaying) return;
    const S = U.S, n = MAX, m = { p: room.pal || room.id, x: new Float32Array(n), y: new Float32Array(n), r: shown.r.slice(), a: shown.a.slice(), c: shown.c.slice(), moves: U.moves };
    for (let i = 0; i < n; i++) { m.x[i] = (shown.x[i] - S.cx) / S.s; m.y[i] = (shown.y[i] - S.cy) / S.s; m.r[i] /= S.s; }
    U.snaps.push(m);
    if (U.snaps.length > 72) U.snaps = U.snaps.filter((_, i) => i % 2 === 0 || i > 60);
  };
  U.act = n => { U.moves += n || 1; touched = true; };

  function frame(now) {
    const dt = Math.min(.05, (now - last) / 1000 || .016); last = now; U.t += dt;
    if (palT < 1) { palT = Math.min(1, palT + dt / U.palLen); applyPal(swing(palT)); }
    cx.setTransform(dpr, 0, 0, dpr, 0, 0); cx.globalAlpha = 1; cx.fillStyle = css(U.pal.bg); cx.fillRect(0, 0, W, H);
    if (room) {
      room.frame(dt);
      if (morph < 1) {
        morph = Math.min(1, morph + dt / morphLen);
        for (let i = 0; i < MAX; i++) {
          const e = swing(clamp(morph * 1.45 - (i * 37 % 100) / 222, 0, 1));
          shown.x[i] = lerp(D.fx[i], D.x[i], e); shown.y[i] = lerp(D.fy[i], D.y[i], e); shown.r[i] = lerp(D.fr[i], D.r[i], e); shown.a[i] = lerp(D.fa[i], D.a[i], e); shown.c[i] = lerp(D.fc[i], D.c[i], e);
        }
      } else { shown.x.set(D.x); shown.y.set(D.y); shown.r.set(D.r); shown.a.set(D.a); shown.c.set(D.c); }
      cx.save(); if (room.under) room.under(cx, U.arrived()); cx.restore();
      drawDots();
      cx.save(); if (room.over) room.over(cx, U.arrived()); cx.restore();
      snapClock += dt; if (touched && snapClock > 1.1 && morph === 1) { snapClock = 0; touched = false; U.snap(); }
    }
    requestAnimationFrame(frame);
  }

  /* words and controls */
  U.say = function (html, acts) {
    $('say').innerHTML = html; const go = $('go'); go.textContent = '';
    for (const [label, fn, kind] of acts || []) {
      const b = document.createElement('button'); b.type = 'button'; b.className = kind === 'quiet' ? 'quiet' : 'act' + (kind ? ' ' + kind : ''); b.textContent = label; b.onclick = fn; go.append(b);
    }
    $('text').scrollTop = 0;
  };
  U.extra = html => { $('extra').innerHTML = html || ''; return $('extra'); };
  U.undo = function (fn, look) { // fn null hides it
    undoBtn.hidden = !fn; U.onUndo = fn; undoBtn.disabled = false; undoBtn.className = look || ''; undoBtn.firstChild.textContent = 'Undo';
  };
  undoBtn.onclick = () => { if (U.onUndo) U.onUndo(); };
  U.dockButton = function (where, label, fn, cls) { const b = document.createElement('button'); b.type = 'button'; b.className = cls || 'act'; b.textContent = label; b.onclick = fn; $(where).append(b); return b; };

  /* four marks, with no hint of what they mean */
  const MARKS = [
    ['ring', '<circle cx="12" cy="12" r="8.5"/>'], ['cross', '<path d="M4.5 4.5l15 15M19.5 4.5l-15 15"/>'],
    ['wave', '<path d="M2 12c3.3-8 6.700-8 10 0s6.700 8 10 0"/>'], ['grain', '<path d="M12 4.500v.01M4.800 18v.01M19.200 18v.01" stroke-width="5.500"/>']
  ];
  U.MOVE = [[1, 0], [0, 1], [-1, 0], [0, -1]]; // known to the code, never told to the visitor
  U.marks = i => '<em>' + MARKS[i][0] + '</em>';
  U.pads = function (press) {
    $('hand').textContent = ''; $('hand2').textContent = '';
    U.padEls = MARKS.map(([name, svg], i) => {
      const b = document.createElement('button'); b.type = 'button'; b.className = 'pad'; b.setAttribute('aria-label', name); b.title = name + ' (key ' + (i + 1) + ')'; b.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true">' + svg + '</svg>';
      b.onclick = () => { b.classList.add('down'); setTimeout(() => b.classList.remove('down'), 150); press(i); };
      $(i < 2 ? 'hand' : 'hand2').append(b); return b;
    });
  };
  U.clearDock = () => { $('hand').textContent = ''; $('hand2').textContent = ''; U.padEls = null; U.undo(null); };

  /* sound: the same place always sounds the same */
  let ac = null, out = null, soundOn = true;
  try { soundOn = localStorage.getItem('undo.sound') !== 'off'; } catch (e) {}
  const SCALE = [0, 2, 4, 7, 9];
  U.note = n => 174.6 * Math.pow(2, (Math.floor(n / 5) * 12 + SCALE[((n % 5) + 5) % 5]) / 12);
  U.tone = function (f, o) {
    if (!soundOn || !ac) return; o = o || {};
    const t = ac.currentTime + (o.at || 0), g = ac.createGain(), os = ac.createOscillator(), len = o.len || .9, v = (o.vol || .07);
    os.type = o.type || 'sine'; os.frequency.setValueAtTime(f, t); if (o.to) os.frequency.exponentialRampToValueAtTime(o.to, t + len);
    g.gain.setValueAtTime(0.0001, t);
    if (o.back) { g.gain.exponentialRampToValueAtTime(v, t + len * .92); g.gain.linearRampToValueAtTime(0.0001, t + len); } // struck in reverse
    else { g.gain.exponentialRampToValueAtTime(v, t + .012); g.gain.exponentialRampToValueAtTime(0.0001, t + len); }
    os.connect(g); g.connect(out); os.start(t); os.stop(t + len + .05);
  };
  U.chord = (ns, o) => ns.forEach((n, i) => U.tone(U.note(n), { len: 2.2, vol: .045, at: i * .07, ...o }));
  function wake() {
    if (!soundOn) return;
    if (!ac) {
      const A = window.AudioContext || window.webkitAudioContext; if (!A) return;
      try {
        ac = new A(); out = ac.createGain(); out.gain.value = .9;
        const n = ac.sampleRate * 2.4, b = ac.createBuffer(2, n, ac.sampleRate); // a soft room
        for (let c = 0; c < 2; c++) { const d = b.getChannelData(c); for (let i = 0; i < n; i++) d[i] = (Math.random() * 2 - 1) * Math.pow(1 - i / n, 3); }
        const v = ac.createConvolver(), w = ac.createGain(); v.buffer = b; w.gain.value = .35; out.connect(ac.destination); out.connect(v); v.connect(w); w.connect(ac.destination);
      } catch (e) { ac = null; return; }
    }
    if (ac.state === 'suspended') ac.resume().catch(() => {});
  }
  const showSound = () => { $('sound').setAttribute('aria-pressed', soundOn); };
  $('sound').onclick = () => { soundOn = !soundOn; showSound(); if (soundOn) { wake(); U.chord([5, 7]); } else if (ac) ac.suspend(); try { localStorage.setItem('undo.sound', soundOn ? 'on' : 'off'); } catch (e) {} };
  for (const e of ['pointerdown', 'keydown']) addEventListener(e, wake, true);

  /* moving between rooms */
  let been = new Set();
  try { been = new Set(JSON.parse(localStorage.getItem('undo.been') || '[]')); } catch (e) {}
  U.enter = function (id, quiet) {
    const next = U.rooms.find(r => r.id === id) || U.rooms[0];
    if (room) { if (U.moves && !quiet) U.snap(); if (room.leave) room.leave(); }
    room = U.room = next; been.add(next.id); try { localStorage.setItem('undo.been', JSON.stringify([...been])); } catch (e) {}
    U.clearDock(); U.extra(''); stageEl.className = ''; stageEl.setAttribute('aria-label', next.aria);
    $('room').textContent = next.name; U.paint(next.pal || next.id); U.flow(1.7);
    for (const b of $('rooms').children) { b.classList.toggle('been', been.has(b.dataset.id)); b.toggleAttribute('aria-current', b.dataset.id === next.id); }
    if (location.hash.slice(1) !== next.id && (location.hash || next !== U.rooms[0])) location.hash = next.id;
    next.enter(); size();
  };
  U.go = id => () => U.enter(id);

  const local = e => ({ x: e.clientX, y: e.clientY });
  stageEl.addEventListener('pointerdown', e => { try { stageEl.setPointerCapture(e.pointerId); } catch (_) {} if (room.down) room.down(local(e)); U.held = true; });
  stageEl.addEventListener('pointermove', e => { if (room.move) room.move(local(e), U.held); });
  for (const n of ['pointerup', 'pointercancel']) stageEl.addEventListener(n, e => { U.held = false; if (room.up) room.up(local(e)); });
  addEventListener('keydown', e => {
    if ($('sheet').open || /INPUT/.test(e.target.tagName)) return;
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z') { e.preventDefault(); if (!undoBtn.hidden && !undoBtn.disabled) undoBtn.click(); return; }
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    if (U.padEls && '1234'.includes(e.key)) { U.padEls[+e.key - 1].click(); return; }
    if (room.key && e.key.startsWith('Arrow') && document.activeElement !== $('text')) { e.preventDefault(); room.key(e.key.slice(5)); }
  });
  addEventListener('keyup', e => { if (room && room.keyup && e.key.startsWith('Arrow')) room.keyup(e.key.slice(5)); });

  U.start = function () {
    $('rooms').innerHTML = U.rooms.map(r => '<button type="button" data-id="' + r.id + '" aria-label="' + r.name + '" title="' + r.name + '"><i></i></button>').join('');
    for (const b of $('rooms').children) b.onclick = () => U.enter(b.dataset.id);
    $('mark').onclick = () => U.enter('dark');
    $('notes').onclick = () => { $('sheet-body').innerHTML = U.notes[room.id]; $('sheet').showModal(); $('sheet').scrollTop = 0; };
    $('sheet').addEventListener('click', e => { if (e.target === $('sheet')) { const b = $('sheet').getBoundingClientRect(); if (e.clientX < b.left) $('sheet').close(); } });
    addEventListener('hashchange', () => { const id = location.hash.slice(1) || 'dark'; if (id !== room.id && U.rooms.some(r => r.id === id)) U.enter(id); });
    const ro = new ResizeObserver(size); ro.observe(stageEl); addEventListener('resize', size);
    showSound(); applyPal(1); size();
    const boot = d => { if (d && d.word) U.word = d.word; const h = location.hash.slice(1); U.enter((d && d.room) || (U.rooms.some(r => r.id === h) ? h : 'dark')); morph = 1; requestAnimationFrame(frame); };
    const hot = window.claude && window.claude.hot;
    if (hot && hot.snapshot) hot.snapshot(() => ({ room: room && room.id, word: U.word }));
    if (hot && hot.ready) hot.ready(boot); else boot(hot && hot.data);
  };
  return U;
})();
