/* Room 3. The way round: come home by another road and something has turned. */
(function () {
  'use strict';
  const L = Laws, N = 1700, { lerp } = U, G = Math.PI * (3 - Math.sqrt(5));
  const ball = Array.from({ length: N }, (_, i) => { const z = 1 - 2 * (i + .5) / N, s = Math.sqrt(1 - z * z); return [s * Math.cos(i * G), s * Math.sin(i * G), z]; });
  const disc = Array.from({ length: N }, (_, i) => { const q = Math.sqrt((i + .5) / N) * 1.0; return [q * Math.cos(i * G), q * Math.sin(i * G), 0]; });
  const HOME = L.unit([-.42, .18, .88]), T0 = L.unit(L.carry([0, 1, 0], [0, 0, 1], HOME));
  let homeBtn, round, view, me, arrow, path, closed, inside, goal, auto, beat, log, got, len, home, t0, curl, back, keys, warm, shape;

  const flatIn = p => [p[0], p[1], 0];
  function begin() { me = home.slice(); arrow = t0.slice(); path = [me]; closed = null; len = 0; auto = null; goal = null; back = false; }
  function ground(b) { round = b; home = b ? HOME : [-.4, -.35, 0]; t0 = b ? T0 : [0, 1, 0]; view = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]; begin(); }
  const see = p => [L.dot(view[0], p), L.dot(view[1], p), L.dot(view[2], p)];
  const unsee = p => [0, 1, 2].map(k => view[0][k] * p[0] + view[1][k] * p[1] + view[2][k] * p[2]);
  function goTo(q) { // one short step; the arrow is carried, never turned
    if (round) { arrow = L.carry(arrow, me, q); len += Math.acos(Math.min(1, L.dot(me, q))); } else len += Math.hypot(q[0] - me[0], q[1] - me[1]);
    me = q; path.push(q);
  }
  function toward(target, d) {
    if (round) { const c = L.cross(me, target), s = Math.hypot(...c), a = Math.atan2(s, L.dot(me, target)); if (a < 1e-5) return true; if (s < 1e-6) return true; goTo(L.unit(L.spin(me, c.map(v => v / s), Math.min(a, d)))); return a <= d; }
    const x = target[0] - me[0], y = target[1] - me[1], a = Math.hypot(x, y); if (a < 1e-5) return true; const k = Math.min(1, d / a); let q = [me[0] + x * k, me[1] + y * k, 0]; const h = Math.hypot(q[0], q[1]); if (h > .97) q = q.map(v => v * .97 / h); goTo(q); return a <= d;
  }
  const away = () => round ? Math.acos(Math.min(1, L.dot(me, home))) : Math.hypot(me[0] - home[0], me[1] - home[1]);
  function close() {
    while (!toward(home, .02)); goal = null; auto = null; U.held = false; U.act();
    if (!round) { closed = { turn: 0, share: 0 }; inside = new Set(); disc.forEach((p, i) => { let w = false; for (let a = 0, b = path.length - 1; a < path.length; b = a++) { const A = path[a], B = path[b]; if ((A[1] > p[1]) !== (B[1] > p[1]) && p[0] < (B[0] - A[0]) * (p[1] - A[1]) / (B[1] - A[1]) + A[0]) w = !w; } if (w) inside.add(i); }); U.chord([5, 7, 9]); flatHome(); return; }
    const e = L.enclosed(path), s = Math.atan2(L.dot(home, L.cross(t0, arrow)), L.dot(t0, arrow)); inside = new Set(); ball.forEach((p, i) => { if (L.isInside(p, path, e.pole)) inside.add(i); });
    // the turn is read off the arrow itself; the area is worked out separately
    const share = Math.abs(e.area) / (4 * Math.PI), sg = Math.sign(e.area) || 1, turn = L.mod(sg * s, 2 * Math.PI) * 180 / Math.PI;
    closed = { turn: Math.round(turn) % 360, share, sg }; log.unshift(closed); log.length = Math.min(3, log.length); U.chord([5, 5 + Math.round(turn / 36), 12], { len: 2.6 });
    if (Math.abs(turn - 90) < 6) got.quarter = 1; if (Math.abs(turn - 180) < 8) got.half = 1; if (share > .44 && (turn < 14 || turn > 346)) got.none = 1; tell();
  }
  const retrace = [['Walk another loop', () => { begin(); U.act(); if (beat < 2) sayWalk(); else tell(true); }]];
  function open() { U.say('<h1>Carry this arrow for me.</h1><p>Hold and drag to walk. Take it anywhere on this field and bring it back to the open circle. One rule: never turn it.</p><p>You can’t break the rule. It stays exactly as it was, step after step.</p>', [['Walk it for me', () => walk([[.3, -.5, 0], [.45, .3, 0], [-.2, .45, 0]]), 'quiet']]); }
  function flatHome() { beat = 1; U.say('<h2>It came home unchanged.</h2><p>Of course it did. You never turned it.</p><p>Now the same field, the same dots, the same rule. Only the ground will be different.</p>', [['Bend the ground', bend, 'main']]); }
  function bend() { curl = 0; ground(true); U.flow(2.4); U.chord([0, 4, 7, 11], { len: 3 }); beat = 1.5; sayWalk(); }
  function sayWalk() { U.say('<h2>A small planet.</h2><p>Walk a good wide loop and come home. The arrow is still never turned: at every step it points the way it did the step before.</p>', [['Walk it for me', () => walk(quarter()), 'quiet']]); }
  function quarter() { const a = L.unit(L.spin(HOME, L.unit(L.cross(HOME, T0)), Math.PI / 2)); return [a, L.unit(L.cross(HOME, a)).map(v => v)]; }
  function walk(stops) { begin(); auto = stops.concat([home]); }
  function tell(fresh) {
    if (beat < 2 && !fresh) {
      beat = 2; U.say('<h2>' + (closed.turn < 4 ? 'It has barely turned.' : 'It has turned ' + closed.turn + '°.') + '</h2><p>' + (closed.turn < 4 ? 'Walk a wider loop, and look again.' : 'No one turned it. There was no moment when it happened. You were careful at every step, and the whole of the walk was still not nothing.') + '</p><p>Press undo and retrace each step: the arrow comes right. Go home by another way and it doesn’t.</p>', [['Walk another loop', () => { begin(); beat = 3; tell(true); }, 'main']]);
    } else {
      if (beat < 3) beat = 3; const n = Object.keys(got).length;
      U.say(closed ? '<h2>' + (closed.turn ? 'Turned ' + closed.turn + '°.' : 'Not turned at all.') + '</h2>' + (got.none && closed.share > .44 ? '<p>Half a planet walked round, and nothing to show for it: a full 360°, which looks like none.</p>' : '<p>Watch the share of the planet you walked round. The turn follows it exactly.</p>') : '<h2>What decides the turn?</h2><p>Three loops to look for. Drag, and come home.</p>',
        [...(closed ? retrace : []), n >= 1 || log.length > 2 ? ['What this means', mean, 'main'] : ['Walk a quarter for me', () => walk(quarter()), 'quiet']]);
    }
    const T = (k, t) => '<li' + (got[k] ? ' class="got"' : '') + '>' + t + '</li>';
    U.extra(beat >= 3 ? '<ul class="goals">' + T('quarter', 'A quarter turn') + T('half', 'Upside down') + T('none', 'Huge, but no turn') + '</ul><ul class="rows">' + log.map(l => '<li><span>' + (l.share * 100).toFixed(1) + '% walked round</span><span>' + l.turn + '° turned</span><div class="bar"><b style="width:' + (l.share * 200).toFixed(1) + '%"></b></div></li>').join('') + '</ul>' : '');
  }
  function mean() {
    U.extra(''); beat = 4; U.say('<h2>You just measured the ground without leaving it.</h2><p>An eighth of the planet is worth a quarter turn, always. No view from outside is needed: carry an arrow round, and what fails to come back tells you how the ground is bent.</p><p>In the dark room, order never mattered: two moves, then both undone in any order, and you were home, the same. That is how you could have known your ring of a world was flat.</p>', [['And here on Earth?', earth, 'main'], ['Keep walking', () => { begin(); beat = 3; tell(true); }, 'quiet']]);
  }
  function earth() { U.say('<h2>It is happening under you.</h2><p>A heavy pendulum in Paris keeps its swing as faithfully as your arrow. The planet carries it round once a day, and by next morning it has swung about 271° away. Nothing pushed it.</p><p>Every step undone, and the journey still there. Worth remembering when you “go back to how things were”.</p>', [['Next room', U.go('arrow'), 'main'], ['Keep walking', () => { begin(); beat = 3; tell(true); }, 'quiet']]); }

  function aim(p) { // the point of ground under the finger
    const s = U.S.s * .46, x = (p.x - U.S.cx) / s, y = -(p.y - U.S.cy) / s, h = Math.hypot(x, y);
    if (!round) return [x, y, 0]; const k = h > .985 ? .985 / h : 1; return L.unit(unsee([x * k, y * k, Math.sqrt(Math.max(0, 1 - x * x * k * k - y * y * k * k))]));
  }
  const XY = q => [U.S.cx + q[0] * U.S.s * .46, U.S.cy - q[1] * U.S.s * .46];
  function needle(cx, p, t, col, w, size) {
    const a = see(p), n = 14; cx.strokeStyle = col; cx.lineWidth = w; cx.lineCap = 'round'; cx.lineJoin = 'round'; cx.beginPath(); let e, f; const l = size || .24;
    for (let i = 0; i <= n; i++) { const u = (i / n - .32) * l, q = round ? p.map((v, k) => v * Math.cos(u) + t[k] * Math.sin(u)) : p.map((v, k) => v + t[k] * u), [x, y] = XY(see(q)); i ? cx.lineTo(x, y) : cx.moveTo(x, y); f = e; e = [x, y]; }
    const A = Math.atan2(e[1] - f[1], e[0] - f[0]), h = U.S.s * .026; for (const s of [2.55, -2.55]) { cx.moveTo(e[0], e[1]); cx.lineTo(e[0] + Math.cos(A + s) * h, e[1] + Math.sin(A + s) * h); } if (a[2] > -.05) cx.stroke();
  }
  U.rooms.push({
    id: 'way', name: 'The way round', aria: 'An arrow standing on the ground. Drag, or use the arrow keys, to carry it on a walk.',
    enter() { log = []; got = {}; keys = {}; curl = 1; beat = 0; warm = new Float32Array(N); shape = 0; inside = new Set(); ground(false); homeBtn = U.dockButton('hand', 'Head home', () => { goal = null; auto = [home]; U.act(); }); homeBtn.disabled = true; U.stageEl.className = 'grab'; U.undo(() => { if (path.length > 1 && !auto) { back = true; closed = null; U.act(); U.tone(U.note(10), { to: U.note(3), len: 1.4, vol: .035, back: true }); } }); open(); },
    down(p) { if (closed) { if (beat === 1 || (beat === 2)) return; begin(); tell(true); } back = false; if (!auto) goal = p; }, move(p, held) { if (held && goal) goal = p; }, up() { goal = null; if (path.length > 1) U.act(); },
    key(d) { if (closed) return; keys[d] = 1; back = false; }, keyup(d) { delete keys[d]; },
    frame(dt) {
      const off = !!(closed || auto || back || len < (round ? .7 : .8)); if (homeBtn.disabled !== off) homeBtn.disabled = off;
      const sp = dt * (round ? 1.25 : .85);
      if (back) { const n = Math.max(1, Math.round(path.length * dt * .9)) + 1; for (let i = 0; i < n && path.length > 1; i++) { const q = path[path.length - 2]; if (round) arrow = L.carry(arrow, me, q); me = q; path.pop(); } if (path.length < 2) { begin(); } }
      else if (auto) { if (toward(auto[0], sp)) { auto.shift(); if (!auto.length) close(); } }
      else if (!closed) {
        let g = goal && aim(goal); const kx = (keys.Right ? 1 : 0) - (keys.Left ? 1 : 0), ky = (keys.Up ? 1 : 0) - (keys.Down ? 1 : 0);
        if (kx || ky) { const c = see(me); g = round ? L.unit(unsee([c[0] + kx * .3, c[1] + ky * .3, Math.max(.2, c[2])])) : [me[0] + kx * .3, me[1] + ky * .3, 0]; }
        if (g) { toward(g, sp); if (len > (round ? .7 : .8) && away() < .1) close(); }
      }
      if (round) { // the view rolls to follow, by the smallest turn, so the carried arrow looks still
        const c = see(me), f = Math.acos(Math.min(1, Math.max(-1, c[2]))), k = closed ? 0 : Math.max(0, f - .3) * (1 - Math.exp(-dt * 5)), x = L.cross(c, [0, 0, 1]), s = Math.hypot(...x);
        if (s > 1e-6 && k > 1e-6) { const ax = L.unit(unsee(x.map(v => v / s))); view = view.map(v => L.spin(v, ax, -k)); }
      }
      const sc = U.S.s * .46, pr = round ? ball : disc, r0 = U.S.s * .0042;
      for (let i = 0; i < N; i++) {
        const q = see(pr[i]), on = closed && inside.has(i) ? 1 : 0; warm[i] += (on - warm[i]) * (1 - Math.exp(-dt * 4)); const z = round ? q[2] : .7;
        U.set(i, U.S.cx + q[0] * sc, U.S.cy - q[1] * sc, r0 * (round ? .55 + .6 * Math.max(0, z) : .85) * (1 + warm[i] * .7), z < 0 ? .13 + warm[i] * .12 : .35 + .55 * z, warm[i]);
      }
      U.hideFrom(N);
    },
    over(cx, a) {
      cx.globalAlpha = a; const h = see(home), [hx, hy] = XY(h);
      if (round) { cx.strokeStyle = U.inkA(.35); cx.lineWidth = 1; cx.beginPath(); cx.arc(U.S.cx, U.S.cy, U.S.s * .463, 0, 7); cx.stroke(); }
      cx.lineWidth = 2.6; cx.lineJoin = 'round'; for (const front of [0, 1]) { cx.strokeStyle = front ? U.inkA(.95) : U.inkA(.25); cx.beginPath(); let pen = false; for (const p of path) { const q = see(p), v = !round || (q[2] >= 0) === !!front; if (v) { const [x, y] = XY(q); pen ? cx.lineTo(x, y) : cx.moveTo(x, y); } pen = v; } cx.stroke(); if (!round) break; }
      if (h[2] >= -.02) { cx.strokeStyle = U.inkA(1); cx.lineWidth = 2; cx.beginPath(); cx.arc(hx, hy, U.S.s * .03, 0, 7); cx.stroke(); }
      if (path.length > 1 && h[2] > -.02) needle(cx, home, t0, U.inkA(.95), 3, .36);
      if (closed && closed.turn && round) { // the angle nobody made
        cx.fillStyle = U.hotA(.28); cx.beginPath(); cx.moveTo(hx, hy); const A = closed.sg * closed.turn * Math.PI / 180;
        for (let i = 0; i <= 40; i++) { const d = L.spin(t0, home, A * i / 40), q = home.map((v, k) => v * Math.cos(.17) + d[k] * Math.sin(.17)), [x, y] = XY(see(q)); cx.lineTo(x, y); } cx.fill();
      }
      needle(cx, me, arrow, U.css(U.pal.hot), 5.5, .36);
    }
  });
})();
