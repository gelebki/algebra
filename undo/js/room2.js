/* Room 2. The thing: a form that is in no single frame, only in what stays the same. */
(function () {
  'use strict';
  const L = Laws, N = 1500, R = 1, r = L.rng(8), ORDER = ['hare', 'chair', 'hand'], NAME = { hare: 'a hare', chair: 'a chair', hand: 'a hand' };
  const P = Array.from({ length: N }, () => ({})); // each dot rides the thing, or belongs to nothing
  let which, yaw, spun, beat, idle, frames, clock, trust, back, seenAll, vel, unravel, low;
  const sdf = () => L.THINGS[ORDER[which]];

  function born(p, life) { // every birth is uniform over the disc: a still frame carries no trace of the form
    const a = r() * 6.2832, q = Math.sqrt(r()) * R; p.x = q * Math.cos(a); p.y = q * Math.sin(a); p.life = life == null ? .1 + r() * .3 : life;
    p.on = null; p.dx = 0; p.dy = 0;
    const hit = L.look(sdf(), p.x / 1.02, -p.y / 1.02, yaw);
    if (hit) { if (r() < trust) p.on = hit; else { const t = r() * 6.2832; p.dx = Math.cos(t) * .5; p.dy = Math.sin(t) * .5; } } // same speed, no agreement
  }
  function turn(d) {
    if (!d) return; yaw += d; spun += Math.abs(d); idle = 0;
    for (const p of P) {
      p.life -= Math.abs(d);
      if (p.on) { const e = L.toEye(p.on.p, yaw), n = L.toEye(p.on.n, yaw); p.x = e[0] * 1.02; p.y = -e[1] * 1.02; if (n[2] < .05) p.life = 0; }
      else { p.x += p.dx * d; p.y += p.dy * d; }
      if (p.life <= 0 || p.x * p.x + p.y * p.y > 1) born(p);
    }
  }
  function deal() { for (const p of P) born(p, r() * .4); }
  function open() { U.say('<h1>There is something in here.</h1><p>It is in front of you, in full view, lit and facing you. Look as hard as you like.</p><p>Then drag across the dots.</p>'); }
  function stop() { beat = 1; U.say('<h2>There. Now stop.</h2><p>Let go, and hold still.</p>'); }
  function gone() {
    beat = 2; U.say('<h2>Where did it go?</h2><p>Nothing was removed. These are six frames from the last few seconds, exactly as you saw them. Find ' + NAME[ORDER[which]] + ' in any one.</p>', [['It isn’t there', nowhere, 'main'], ['Something else is hiding', next, 'quiet']]);
    U.extra('<canvas id="sheet-strip" role="img" aria-label="Six still frames, each showing only evenly scattered dots"></canvas>'); strip();
  }
  function strip() {
    const c = U.$('sheet-strip'); if (!c) return; const w = c.clientWidth || 400, k = Math.min(2, devicePixelRatio || 1); c.width = w * k; c.height = w * k * 2 / 3; const g = c.getContext('2d'); g.scale(k, k); g.fillStyle = U.css(U.PAL.thing.dot);
    frames.slice(-6).forEach((f, i) => { const s = w / 6, X = (i % 3) * 2 * s + s, Y = Math.floor(i / 3) * 2 * s + s; g.beginPath(); for (let j = 0; j < f.length; j += 2) { g.moveTo(X + f[j] * s * .92 + .8, Y + f[j + 1] * s * .92); g.arc(X + f[j] * s * .92, Y + f[j + 1] * s * .92, .8, 0, 7); } g.fill(); });
  }
  function next() { which = (which + 1) % 3; seenAll++; reset(); U.extra(''); U.say('<h2>Something else, then.</h2><p>Drag until you have it. Then hold still.</p>'); }
  function reset() { spun = 0; beat = 0; frames = []; U.flow(.9); deal(); }
  function nowhere() {
    beat = 3; U.extra(''); U.say('<h2>It was never in any frame.</h2><p>You did not see dots and then add ' + NAME[ORDER[which]] + '. You saw what <em>held together</em> while everything on the screen changed.</p><p>Try to look at an ordinary object that way: not as stuff in a place, but as whatever survives when you walk around it.</p>', [['How little agreement is enough?', dial, 'main'], ['Something else is hiding', next, 'quiet']]);
  }
  function dial() {
    beat = 4; low = 100;
    U.say('<h2>Loosen it.</h2><p>Lower the share of its dots that move as one, and keep turning it. Stop when you can no longer say what it is.</p>', [['That’s my limit', limit, 'main']]);
    U.extra('<div class="dial"><div><label for="agree">Dots that move together</label><output id="agree-out">100%</output></div><input id="agree" type="range" min="0" max="100" value="100"></div>');
    U.$('agree').oninput = e => { trust = e.target.value / 100; low = +e.target.value; U.$('agree-out').textContent = low + '%'; U.act(); deal(); };
  }
  function limit() {
    const n = low; trust = 1; deal(); U.extra(''); beat = 5;
    U.say('<h2>' + (n >= 95 ? 'You kept it whole.' : n <= 3 ? 'You let go of all of it.' : 'You held on down to ' + n + '%.') + '</h2><p>' + (n >= 95 || n <= 3 ? 'Somewhere between everything and nothing there is a point where the thing stops being there.' : 'That line is not in the dots. The other ' + (100 - n) + '% were noise, and you overruled them.') + ' It moves with practice, attention and what you expect to find.</p><p>In the dark, space was what you can take back. A thing is what you never have to.</p>', [['Next room', U.go('way'), 'main'], ['Something else is hiding', next, 'quiet']]);
  }
  function undo() { if (!back && Math.abs(yaw - .5) > .02) { back = true; U.act(); U.tone(U.note(9), { to: U.note(4), len: .8, vol: .04, back: true }); } }

  U.rooms.push({
    id: 'thing', name: 'The thing', aria: 'A disc of scattered dots. Drag, or use the left and right arrow keys, to turn what is hidden in it.',
    enter() { which = which == null ? 0 : which; yaw = .5; trust = 1; seenAll = 0; vel = 0; back = false; idle = 0; clock = 0; spun = 0; beat = 0; frames = []; deal(); U.stageEl.className = 'grab'; U.undo(undo); open(); },
    down(p) { this.p = p; vel = 0; back = false; }, up() { },
    move(p, held) { if (held && this.p) { const d = (p.x - this.p.x) / U.S.s * 3.2; vel += d; if (Math.random() < .3) U.act(); } this.p = p; },
    key(d) { back = false; if (d === 'Left') vel -= .16; if (d === 'Right') vel += .16; U.act(); },
    resize() { if (beat === 2) strip(); },
    frame(dt) {
      if (back) { const g = .5 - yaw, s = Math.sign(g) * Math.min(Math.abs(g), dt * 2.4); turn(s); if (Math.abs(.5 - yaw) < .001) back = false; }
      else if (Math.abs(vel) > .0004) { const s = vel * (1 - Math.exp(-dt * 22)); vel -= s; turn(s); } else { vel = 0; idle += dt; }
      clock += dt; if (idle === 0 && clock > .16) { clock = 0; frames.push(Float32Array.from(P.flatMap(p => [p.x, p.y]))); if (frames.length > 6) frames.shift(); U.tone(U.note(5 + Math.round(Math.abs(yaw) * 3) % 5), { len: .5, vol: .012 }); }
      if (beat === 0 && spun > 2.6 && frames.length >= 6) stop(); if (beat === 1 && idle > 1.5) gone();
      const s = U.S.s * .485, q = Math.max(1.25, U.S.s * .0036); for (let i = 0; i < N; i++) U.set(i, U.S.cx + P[i].x * s, U.S.cy + P[i].y * s, q, .95, 0); U.hideFrom(N);
    }
  });
})();
