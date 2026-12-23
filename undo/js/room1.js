/* Room 1. The dark: space as the set of changes you can take back. */
(function () {
  'use strict';
  const L = Laws, N = 49, NM = L.W * L.H, { lerp, clamp } = U;
  const world0 = L.makeWorld(12), other = L.makeWorld(6), perm = L.wiring(77);
  const scatter = (() => { // where the lights sit before anything is known
    const r = L.rng(4), P = [];
    for (let i = 0; i < N; i++) { const q = Math.sqrt((i + .6) / N), a = i * 2.39996 + (r() - .5) * .5; P.push([q * Math.cos(a) + (r() - .5) * .07, q * Math.sin(a) + (r() - .5) * .07]); }
    for (let it = 0; it < 60; it++) for (let i = 0; i < N; i++) for (let j = 0; j < i; j++) { // nudge apart, keep it irregular
      const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d = Math.hypot(dx, dy); if (d < .165) { const k = (.165 - d) / d / 2; P[i][0] += dx * k; P[i][1] += dy * k; P[j][0] -= dx * k; P[j][1] -= dy * k; }
    }
    return P;
  })();

  /* the eye; the last room borrows it */
  const eye = U.eye = {
    world: world0, x: 3, y: 4, v: new Float32Array(N), ring: null, sorted: null, k: 0, kTo: 0, pulse: 0, dim: 1,
    reset() { Object.assign(eye, { world: world0, x: 3, y: 4, sorted: null, k: 0, kTo: 0, pulse: 0, dim: 1 }); eye.ring = eye.read(); eye.v.set(eye.ring); },
    read() { return L.sense(eye.world, eye.x, eye.y, perm); },
    key() { return L.keyOf(eye.read()); },
    move(i, quiet) {
      eye.x = L.mod(eye.x + U.MOVE[i][0], L.W); eye.y = L.mod(eye.y + U.MOVE[i][1], L.H); if (!quiet) U.act();
    },
    sing(o) { U.chord([eye.x % 7 + 3, eye.y + 7], { len: 1.5, vol: .04, ...o }); },
    frame(dt, at) {
      const t = eye.read(), q = 1 - Math.exp(-dt * 16), S = U.S;
      eye.k += (eye.kTo - eye.k) * (1 - Math.exp(-dt * 1.6)); eye.pulse = Math.max(0, eye.pulse - dt * .9);
      for (let i = 0; i < N; i++) {
        eye.v[i] += (t[i] - eye.v[i]) * q; const b = eye.v[i];
        const [x, y] = eye.at(i, at); U.set(i, x, y, at.s * (.008 + .056 * b), (.3 + .7 * b) * eye.dim, eye.pulse > .02 ? Math.min(1, eye.pulse * 1.6) : 0);
      }
    },
    at(i, g) { const a = scatter[i], b = eye.sorted ? eye.sorted[i] : a, k = U.swing(eye.k); return [g.x + lerp(a[0], b[0], k) * g.s, g.y + lerp(a[1], b[1], k) * g.s]; },
    rings(cx, g, alpha) {
      if (!eye.ring) return; cx.strokeStyle = U.inkA(.34 * alpha); cx.lineWidth = 1;
      for (let i = 0; i < N; i++) { const [x, y] = eye.at(i, g); cx.beginPath(); cx.arc(x, y, g.s * (.008 + .056 * eye.ring[i]) + 2.5, 0, 7); cx.stroke(); }
    }
  };

  let beat, hist, pairs, web, ids, seen, presses, wander, squeeze, yaw, pitch, scale, gl, gm, streak, since, moved, looped, tried;
  const placeL = { full: () => [U.S.cx, U.S.cy, U.S.s * .45], small: () => { const s = U.S.s * .13; return [U.S.x + s + 6, U.S.y + U.S.h - s - 6, s]; } };
  let wantL = 'full', wantM = 0, far = 1;

  function visit(from) {
    const k = eye.key(); let id = ids.get(k);
    if (id === undefined) { id = web.add(from); ids.set(k, id); seen.push(eye.read()); }
    return id;
  }
  function link(a, b, axis) { const k = a < b ? a + '-' + b : b + '-' + a; if (a !== b && !web.has.has(k)) { web.has.add(k); web.link(a, b); web.axis.push(axis); } }

  function press(i, quiet) {
    if (wander && !quiet) return;
    const from = beat < 7 ? visit(null) : 0; eye.move(i, quiet); presses++; since++;
    const k = eye.key();
    if (beat < 7) link(from, visit(from), i % 2);
    if (quiet) return;
    eye.sing();
    streak = hist.length && hist[hist.length - 1].i === i ? streak + 1 : 1;
    const back = hist.length >= 1 && hist[hist.length - 1].before === k;
    if (back && beat < 2 && pairs[i] === undefined) {
      const j = hist[hist.length - 1].i; pairs[i] = j; pairs[j] = i; eye.pulse = 1; U.chord([10, 12, 14], { at: .1 }); bonds();
      Object.keys(pairs).length === 2 ? first(i, j) : both();
    } else if (beat === 0 && presses === 12) hint();
    if (beat === 2 && streak === (i % 2 ? L.H : L.W) && !looped) { looped = true; eye.pulse = 1; U.chord([5, 7, 9, 12]); home(i); }
    if (beat === 4 && since >= 4) slid();
    if (beat === 5) { if (k === L.keyOf(eye.ring)) { eye.pulse = 1; U.chord([5, 9, 12]); putBack(); } }
    if (beat === 6 && ++tried === 6) giveUp();
    hist.push({ i, before: hist.length ? hist[hist.length - 1].k : null, k }); if (hist.length === 1) hist[0].before = start;
  }
  let start;
  function bonds() { let n = 0; const cls = ['met', 'met2'], done = {}; for (const a in pairs) { const p = Math.min(a, pairs[a]); if (done[p] === undefined) done[p] = n++; U.padEls[a].className = 'pad ' + cls[done[p]]; } }
  const unpress = () => { const h = hist.pop(); if (!h || wander) return; const j = pairs[h.i]; const f = beat < 7 ? visit(null) : 0; eye.move(j); if (beat < 7) link(f, visit(f), j % 2); streak = 0; eye.sing({ back: true, len: .8 }); since++; if (beat === 5 && eye.key() === L.keyOf(eye.ring)) { eye.pulse = 1; putBack(); } if (beat === 6 && ++tried === 6) giveUp(); };

  function open() { U.say('<h1>You are somewhere.</h1><p>These forty-nine lights are all you will ever know of it. The four marks below do something. Nobody will tell you what.</p><p>Press them. The thin rings remember how the lights looked when you arrived.</p>'); }
  function hint() { U.say('<h1>You are somewhere.</h1><p>Try this: press one mark, then a different one straight after it. Watch for the moment when every light goes back to exactly what it was.</p>'); }
  function first(i, j) { beat = 1; U.say('<h2>Everything just came back.</h2><p>You still have no idea what ' + U.marks(j) + ' does. But you know something certain about it: ' + U.marks(i) + ' takes it back.</p><p>Is there a second pair?</p>'); }
  function both() {
    beat = 1.5; U.undo(unpress, 'born');
    U.say('<h2>You have invented undo.</h2><p>Two pairs of marks, each cancelling the other. That is knowledge without a single picture, and it is enough to build on. The button is yours now; it will follow you through every room.</p><p>Let’s keep notes. Each pattern you have met becomes a dot. Each press that led from one to another becomes a thread.</p>', [['Start the map', map, 'main']]);
  }
  function map() {
    beat = 2; wantL = 'small'; wantM = 1; U.stageEl.className = 'grab'; streak = 0; hist = [];start = eye.key();
    U.say('<h2>A map of what leads to what.</h2><p>It holds only this: which pattern followed which press. No positions, no distances, no directions.</p><p>Keep pressing. Try the same mark many times in a row.</p>', [['Let it wander', roam]]);
  }
  function home(i) { U.say('<h2>You never turned back, and you’re home.</h2><p>' + (i % 2 ? 'Nine' : 'Fourteen') + ' presses of ' + U.marks(i) + ', nothing taken back, and the lights are exactly as they were.</p><p>What kind of place does that?</p>', [['Let it wander', roam, 'main']]); }
  function roam() {
    U.say('<h2>A map of what leads to what.</h2><p>Wandering, and noting every pattern it meets…</p>'); wander = []; U.undo(null);
    for (let y = 0; y < L.H; y++) { for (let x = 0; x < L.W; x++) wander.push(0); wander.push(1); }
    for (let x = 0; x < L.W; x++) { for (let y = 0; y < L.H; y++) wander.push(1); wander.push(0); }
  }
  function whole() {
    beat = 3; wander = null; hist = []; start = eye.key(); U.undo(unpress); U.chord([0, 5, 7, 10, 12]); for (let i = 0; i < 4; i++) { pairs[i] = (i + 2) % 4; } bonds();
    U.say('<h2>This is where you are.</h2><p>126 patterns. Every thread pulled to the same short length, and this is the shape they settled into. Go far enough any way and you return.</p><p>Nothing drew you this ring. It came out of which presses undo, and which presses commute. Turn it. Then press a mark and watch yourself move.</p>', [['Now look at the lights again', sort, 'main']]);
  }
  function sort() {
    U.say('<h2>The lights were never in order.</h2><p>Your eye arrived scrambled. But in 126 patterns, some lights nearly always agree, and others don’t.</p><p>Put the ones that agree side by side. That is all this will do.</p>', [['Sort by agreement', () => {
      beat = 4; since = 0; wantL = 'full'; wantM = 0; eye.sorted = L.arrange(seen).map(p => [p[0] * 1.02, p[1] * 1.02]); eye.kTo = 1; eye.ring = null; U.stageEl.className = '';
      U.say('<h2>Now press a mark.</h2><p>The same lights. The same presses.</p>');
    }, 'main']]);
  }
  function slid() {
    beat = 4.5; U.say('<h2>It slides.</h2><p>What was flicker is now a scene passing by. You would call it <em>moving</em>, and call what you move through <em>space</em>.</p><p>But you only ever had lights, and presses that cancel. One question is left: how would you tell your own moving from the world’s?</p>', [['Look away for a second', away, 'main']]);
  }
  function blink(fn) { let t = 0; eye.fade = dt => { t += dt; eye.dim = t < .5 ? 1 - t * 2 : t < .9 ? 0 : Math.min(1, (t - .9) * 2); if (t >= .6 && fn) { fn(); fn = null; } if (t > 1.5) { eye.dim = 1; eye.fade = null; } }; if (U.calm()) { fn(); fn = null; eye.dim = 1; eye.fade = null; } }
  function away() {
    U.say('<h2>…</h2>'); blink(() => {
      eye.ring = eye.read(); eye.x = L.mod(eye.x + 2, L.W); eye.y = L.mod(eye.y + 1, L.H); hist = []; start = eye.key(); beat = 5; since = 0;
      U.say('<h2>Something happened.</h2><p>The rings show the scene before you looked away. Can you put it back?</p>', [['Do it for me', () => { const g = () => { if (beat !== 5) return; press(homeward()); if (beat === 5) setTimeout(g, 420); }; g(); }, 'quiet']]);
    });
  }
  function homeward() { const T = L.keyOf(eye.ring), q = [[eye.x, eye.y, -1]], S = new Set([eye.x + ',' + eye.y]); while (q.length) { const [x, y, f] = q.shift(); if (L.keyOf(L.sense(eye.world, x, y, perm)) === T) return Math.max(0, f); for (let i = 0; i < 4; i++) { const a = L.mod(x + U.MOVE[i][0], L.W), b = L.mod(y + U.MOVE[i][1], L.H), k = a + ',' + b; if (!S.has(k)) { S.add(k); q.push([a, b, f < 0 ? i : f]); } } } return 0; }
  function putBack() { beat = 5.5; U.say('<h2>You put it back.</h2><p>Did the world shift, or did you? From in here the two are the same event, and there is no fact you could check.</p>', [['Look away again', again, 'main']]); }
  function again() {
    U.say('<h2>…</h2>'); blink(() => {
      eye.ring = eye.read(); eye.world = world0.map((v, i) => lerp(v, other[i], .55)); hist = []; start = eye.key(); beat = 6; tried = 0;
      U.say('<h2>And now?</h2><p>Put it back.</p>', [['It won’t go back', giveUp, 'quiet']]);
    });
  }
  function giveUp() {
    beat = 7; U.say('<h2>Nothing you press will fix it.</h2><p>So this was a different kind of event. The first change you could cancel from where you stood: something <em>moved</em>. The second you can’t: something <em>changed</em>.</p><p>You were never shown space. You found it, as the family of changes that can be taken back.</p>', [['Next room', U.go('thing'), 'main'], ['Stay a while', stay, 'quiet']]);
  }
  function stay() { eye.world = world0; eye.ring = null; U.say('<h2>Stay as long as you like.</h2><p>Forty-nine lights, four marks, one ring of a world.</p>', [['Next room', U.go('thing'), 'main']]); }

  U.rooms.push({
    id: 'dark', name: 'The dark', aria: 'Forty-nine lights. Press the four marks to change them.',
    enter() {
      eye.reset(); eye.fade = null; beat = 0; hist = []; pairs = {}; web = new L.Web(); web.has = new Set(); web.axis = []; ids = new Map(); seen = []; presses = 0; wander = null; squeeze = 0; yaw = .4; pitch = .9; scale = 6; streak = 0; since = 0; looped = false; tried = 0; gl = null; gm = 0; wantL = 'full'; wantM = 0;
      start = eye.key(); U.pads(i => press(i)); open();
    },
    leave() { eye.fade = null; },
    down(p) { this.p = p; }, move(p, held) { if (held && this.p && wantM) { yaw += (p.x - this.p.x) * .008; pitch += (p.y - this.p.y) * .008; } this.p = p; },
    key(d) { if (wantM) { if (d === 'Left') yaw -= .15; if (d === 'Right') yaw += .15; if (d === 'Up') pitch -= .15; if (d === 'Down') pitch += .15; } },
    frame(dt) {
      if (eye.fade) eye.fade(dt);
      if (wander) { for (let i = 0; i < (wander.length > 240 ? 1 : 2) && wander.length; i++) press(wander.shift(), true); if (U.t * 8 % 1 < dt * 8) eye.sing({ vol: .015 }); if (!wander.length && squeeze > 1.6) whole();  }
      const T = placeL[wantL](); if (!gl) gl = { x: T[0], y: T[1], s: T[2] }; const q = 1 - Math.exp(-dt * 3); gl.x = lerp(gl.x, T[0], q); gl.y = lerp(gl.y, T[1], q); gl.s = lerp(gl.s, T[2], q); gm = lerp(gm, wantM, q);
      eye.frame(dt, gl);
      if (beat >= 1.5 && (web.heat > 1e-5 || squeeze < 3)) { for (let k = 0; k < 3; k++) web.step(squeeze); if (web.n.length === NM) squeeze = Math.min(3, squeeze + dt * .8); }
      if (!U.calm() && wantM && !U.held) yaw += dt * .13;
      const me = ids.get(eye.key()), cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch); far = 1;
      web.q = web.n.map(({ p }) => { far = Math.max(far, Math.hypot(p[0], p[1], p[2])); const x = p[0] * cy + p[2] * sy, z = -p[0] * sy + p[2] * cy; return [x, p[1] * cp - z * sp, p[1] * sp + z * cp]; });
      scale = lerp(scale, U.S.s * .44 / (far + .4), q); const s = scale * Math.max(.02, gm);
      for (let i = 0; i < web.n.length; i++) { const [x, y, z] = web.q[i], d = 1 + z / far * .35; const X = U.S.cx + x * s * (1 + z / far * .12), Y = U.S.cy + y * s * (1 + z / far * .12); web.q[i].X = X; web.q[i].Y = Y; U.set(N + i, X, Y, (i === me ? 7 : 2.9 * d) * gm, gm * clamp(.14 + .86 * (z / far + 1) / 2, .14, 1), i === me ? 1 : 0); if (i === me) U.D.a[N + i] = gm; }
      U.hideFrom(N + web.n.length);
    },
    under(cx, a) {
      eye.rings(cx, gl, a * (1 - .8 * gm) * eye.dim);
      if (gm > .02 && web.q) for (let ax = 0; ax < 2; ax++) for (let near = 0; near < 3; near++) {
        const lit = [.16, .42, .95][near] * gm; cx.strokeStyle = ax ? U.inkA(lit * .75) : U.hotA(lit); cx.lineWidth = .8 + near * .35; cx.beginPath();
        web.e.forEach(([i, j], k) => { if (web.axis[k] === ax && web.q[i] && web.q[j] && near === clamp(Math.floor((web.q[i][2] + web.q[j][2]) / far / 2 * 2 + 1.5), 0, 2)) { cx.moveTo(web.q[i].X, web.q[i].Y); cx.lineTo(web.q[j].X, web.q[j].Y); } }); cx.stroke();
      }
    }
  });
})();
