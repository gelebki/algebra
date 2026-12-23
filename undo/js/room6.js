/* Room 6. The return: take all of it back, and see what won't go. */
(function () {
  'use strict';
  const { D, lerp } = U; let mode, clock, seq, total, presses, dims, count, asked;
  const eye = U.eye;
  function open() {
    if (U.snaps.length < 4) {
      mode = 'empty'; U.say('<h1>There is nothing to undo yet.</h1><p>This room takes back everything you have done here since you arrived. Go and do something first.</p>', [['To the first room', U.go('dark'), 'main']]); return;
    }
    mode = 'wait'; U.undo(all, 'born'); setTimeout(() => { if (mode === 'wait') U.undoBtn.className = 'vast'; }, 1400);
    U.say('<h1>One last undo.</h1><p>Since you arrived you have done <span id="count">' + U.moves + '</span> things. Every press, every drag, every step.</p><p>Take it all back.</p>');
  }
  function all() {
    if (mode !== 'wait') return; mode = 'rewind'; U.replaying = true; U.undoBtn.disabled = true; clock = 0; seq = U.snaps.slice().reverse(); total = U.moves; asked = null;
    U.say('<h2><span id="count">' + total + '</span></h2>'); U.tone(U.note(2), { to: U.note(14), len: 9, vol: .03, back: true }); for (let i = 0; i < 10; i++) U.tone(U.note(14 - i), { at: 8 * Math.sqrt(i / 10), len: 1, vol: .03, back: true });
  }
  function dark() {
    mode = 'dark'; U.$('room').textContent = 'The dark'; U.replaying = false; U.snaps = []; U.moves = 0; presses = 0; U.undo(null); eye.reset(); U.paint('dark', 1.2); U.flow(1.8); U.pads(press); U.stageEl.className = ''; $say('<h1>You are somewhere.</h1><p>These forty-nine lights are all you will ever know of it. The four marks below do something.</p><p>It is all undone: the same lights, the same places, the same four marks, to the last dot. Press one.</p>');
  }
  const $say = (h, a) => { U.say(h, a); U.extra(''); };
  function press(i) {
    eye.move(i); eye.sing(); presses++; if (mode !== 'dark') return;
    if (presses === 1) $say('<h2>You moved.</h2><p>The first time, that was noise.</p>');
    if (presses === 4) { U.chord([5, 9, 12], { len: 3 }); $say('<h2>Try to see it the old way.</h2><p>Try to have no idea what the marks do. Every dot on this screen went back. The room went back.</p><p>You didn’t. The one who first stood here is a past with no way to it, and what replaced them can’t be taken back by anything in this place.</p>', [['Take something with you', keep, 'main']]); }
  }
  function keep() {
    mode = 'keep'; U.say('<h2>Five questions to carry out of here.</h2>', [['Begin again', U.go('dark'), 'quiet']]);
    U.extra('<ul class="keep">' + [
      ['When something changes:', 'could I cancel this by moving? Then perhaps I only moved.'],
      ['When you call it a thing:', 'which changes does it survive?'],
      ['When you are back where you began:', 'what turned, while I was so careful not to turn it?'],
      ['When something is lost:', 'is it destroyed, or only spread too thin for me to read?'],
      ['When you finally understand:', 'which differences did I just agree to forget?']
    ].map(([a, b], i) => '<li style="animation-delay:' + (.3 + i * .35) + 's"><b>' + a + '</b> ' + b + '</li>').join('') + '</ul>');
  }
  U.rooms.push({
    id: 'return', name: 'The return', aria: 'Everything you have done, about to be undone.',
    enter() { mode = 'wait'; clock = 0; count = 0; dims = 0; open(); },
    leave() { U.replaying = false; if (mode === 'keep' || mode === 'dark') { U.snaps = []; } },
    frame(dt) {
      const S = U.S;
      if (mode === 'rewind') {
        const n = seq.length, len = U.calm() ? 2.5 : Math.min(11, 4 + n * .16); clock += dt; const u = Math.min(1, clock / len), f = (u * u * .55 + u * .45) * (n - 1), i = Math.min(n - 2, Math.floor(f)), a = seq[i], b = seq[i + 1], e = U.swing(f - i);
        for (let k = 0; k < U.MAX; k++) { const r = lerp(a.r[k], b.r[k], e); U.set(k, S.cx + lerp(a.x[k], b.x[k], e) * S.s, S.cy + lerp(a.y[k], b.y[k], e) * S.s, r * S.s, lerp(a.a[k], b.a[k], e), lerp(a.c[k], b.c[k], e)); }
        if (a.p !== asked) { asked = a.p; U.paint(a.p, .6); } const c = U.$('count'); if (c) c.textContent = Math.round(total * (1 - u));
        if (u >= 1) dark(); return;
      }
      if (mode === 'dark' || mode === 'keep') { eye.frame(dt, { x: S.cx, y: S.cy, s: S.s * .45 }); U.hideFrom(49); return; }
      clock += dt; // waiting: every dot in a slow ring around the one button left
      for (let i = 0; i < U.MAX; i++) { const g = i * 2.39996 - (U.calm() ? 0 : clock * .05), q = .5 + .5 * Math.sqrt(i / U.MAX), w = .5 + .5 * Math.sin(i * 12.9); U.set(i, S.cx + Math.cos(g) * q * S.s * .47, S.cy + Math.sin(g) * q * S.s * .47, S.s * (.0012 + .0026 * w), mode === 'empty' ? .18 : .25 + .6 * w, 0); }
    },
    under(cx, a) { if (mode === 'dark' || mode === 'keep') eye.rings(cx, { x: U.S.cx, y: U.S.cy, s: U.S.s * .45 }, a); }
  });
})();
