/* Room 4. The arrow: laws that run both ways, and a word that doesn't. */
(function () {
  'use strict';
  const L = Laws, T = 1500, { lerp } = U;
  let gas, dir, beat, word, nudged, trace, speed, aspect, n, flash, limit, low;

  function letters(text) { // set the word in dots, just touching, so that at first nothing pushes
    const c = document.createElement('canvas'); c.width = 900; c.height = Math.round(900 * aspect); const g = c.getContext('2d', { willReadFrequently: true });
    let px = 520; const font = () => { g.font = '500 ' + px + 'px Newsreader, Georgia, serif'; }; font(); while (px > 20 && (g.measureText(text).width > 780 || px > c.height * .72)) { px -= 6; font(); }
    g.textAlign = 'center'; g.textBaseline = 'alphabetic'; const m = g.measureText(text); g.fillText(text, 450, c.height / 2 + (m.actualBoundingBoxAscent - m.actualBoundingBoxDescent) / 2);
    const im = g.getImageData(0, 0, c.width, c.height).data; let d = 1 / 130, P;
    for (;;) {
      P = []; const s = d * 1.01; for (let j = 0, y = s; y < aspect - s; y += s * .8661, j++) for (let x = s + (j % 2) * s / 2; x < 1 - s; x += s) if (im[(Math.min(c.height - 1, Math.round(y * 900)) * 900 + Math.round(x * 900)) * 4 + 3] > 110) P.push([x, y]);
      if (P.length <= 760 || d > .05) break; d *= 1.04;
    }
    return { P, d };
  }
  function set(text) { const { P, d } = letters(text); gas = new L.Gas(P, d, aspect, 7); n = gas.n; dir = 0; nudged = -1; low = gas.spread(); trace = new Map([[0, low]]); }
  const box = () => { const S = U.S, h = S.h - 74, w = Math.min(S.w, h / aspect); return { x: S.cx - w / 2, y: S.y + 6, w, h: w * aspect }; };

  function open() {
    U.say('<h1>Write one word you would hate to lose.</h1>');
    const e = U.extra('<form class="word"><label for="word">It stays on this page.</label><input id="word" maxlength="9" autocomplete="off" autocapitalize="off" spellcheck="false" value="' + '"><button class="act main">Let it go</button></form>');
    const inp = U.$('word'); inp.value = U.word || 'home'; inp.oninput = () => { const v = inp.value.trim(); if (v) { set(v); U.flow(.7); } };
    e.firstChild.onsubmit = ev => { ev.preventDefault(); word = U.word = inp.value.trim() || 'home'; set(word); inp.blur(); release(); };
  }
  function release() {
    beat = 1; dir = 1; limit = T; U.act(); U.extra(''); U.chord([12, 9, 7, 4], { len: 2.8 });
    U.say('<h2>…</h2><p>Every dot obeys one simple law: keep going, and push away whatever you touch.</p>');
  }
  function lost() { beat = 2; dir = 0; U.undo(unrun, 'born'); U.say('<h2>Is it gone?</h2><p>I’ve stopped the clock. ' + n + ' dots, thousands of collisions. Look for “' + safe(word) + '” in there.</p><p>Say what you think will happen. Then press undo: the same law, run the other way.</p>'); }
  const safe = s => s.replace(/[&<>"]/g, c => '&#' + c.charCodeAt(0) + ';');
  function unrun() { if (dir || beat === 1) return; dir = -1; U.act(); U.undoBtn.disabled = true; U.tone(U.note(4), { to: U.note(12), len: 5, vol: .03, back: true }); limit = beat === 6 ? -T : 0; if (beat === 2) U.say('<h2>…</h2>'); if (beat === 4.5) { beat = 5; U.say('<h2>…</h2><p>One dot in ' + n + ', out by a billionth. Every step taken back exactly.</p>'); } if (beat === 6) U.say('<h2>…</h2><p>Straight past the first moment, and out the other side.</p>'); }
  function returned() { beat = 3; U.undo(null); U.chord([5, 9, 12, 14], { len: 3 }); U.say('<h2>It was never gone.</h2><p>Every dot, back in its place exactly. The word was in there the whole time, spread through the positions and speeds of all ' + n + ' at once, where no eye could read it.</p><p>So why doesn’t the world do this?</p>', [['Let it go again', second, 'main']]); }
  function second() { set(word); U.flow(.4); beat = 3.5; dir = 1; limit = T; U.act(); U.undo(null); U.say('<h2>Once more.</h2><p>Same word, same dots, same law.</p>'); }
  function choose() { beat = 4; dir = 0; U.stageEl.className = 'tap'; U.say('<h2>Now touch one dot.</h2><p>Only one. I will move it by a billionth of the width of this box: far less than you could ever see.</p>', [['Pick one for me', () => nudge(Math.floor(n * .37)), 'quiet']]); }
  function nudge(i) { nudged = i; gas.x[i] += 1; beat = 4.5; flash = 1; U.act(); U.stageEl.className = ''; U.tone(U.note(16), { len: .5, vol: .05 }); U.undo(unrun); U.say('<h2>That’s all.</h2><p>Nothing looks different. Now undo.</p>'); }
  function ruined() {
    const h = gas.home(); beat = 5.5; U.undo(null); U.tone(U.note(-3), { len: 3, vol: .06 });
    U.say('<h2>' + (h > n * .5 ? 'Something of it survived.' : h ? h + ' of ' + n + ' found their way back.' : 'Not one of ' + n + ' found its way back.') + '</h2><p>This is the first instant again. The word should be here.</p><p>Nothing forbids the way back. It is just so narrow that one dot, a billionth out of place, is enough to miss it. The way into disorder is as wide as everything else.</p>', [['Then what came before the word?', ask, 'main']]);
  }
  function ask() { set(word); U.flow(1); beat = 6; U.undo(unrun); U.say('<h2>Here is the word at the start.</h2><p>Untouched, clock at zero. So far undo has always led back to it. Press it now, and go earlier than the beginning.</p>'); }
  function both() {
    beat = 7; dir = 0; U.undo(null);
    U.say('<h2>It falls apart into the past, too.</h2><p>The law has no favourite direction. From an orderly moment, disorder lies both ways. You can’t get yesterday out of the law alone.</p><p>What makes a past is that the world was once, long ago, extraordinarily neat, and we are all still falling out of that word.</p><p>That, as far as anyone can tell, is why you remember yesterday and not tomorrow.</p>', [['Next room', U.go('forgetting'), 'main'], ['Another word', restart, 'quiet']]);
    dir = 1; limit = T; U.chord([2, 4, 7, 11], { len: 3 });
  }
  function restart() { beat = 0; U.undo(null); set(U.word || 'home'); U.flow(.8); open(); }

  U.rooms.push({
    id: 'arrow', name: 'The arrow', aria: 'A box of moving dots that begins as a word.',
    enter() {
      const S = U.S; aspect = U.clamp((S.h - 74) / S.w, .45, .85); flash = 0; speed = 0; beat = 0; set(U.word || 'home'); open();
      if (document.fonts && document.fonts.load) document.fonts.load('500 200px Newsreader').then(() => { if (U.room.id === 'arrow' && beat === 0) set(U.$('word') && U.$('word').value.trim() || 'home'); }).catch(() => {});
    },
    down(p) { if (beat !== 4) return; const b = box(), x = (p.x - b.x) / b.w * L.BOX, y = (p.y - b.y) / b.w * L.BOX; let k = 0, m = Infinity; for (let i = 0; i < n; i++) { const d = Math.hypot(gas.x[i] - x, gas.y[i] - y); if (d < m) { m = d; k = i; } } nudge(k); },
    key() { if (beat === 4) nudge(Math.floor(n * .37)); },
    frame(dt) {
      if (dir) {
        const left = Math.abs(limit - gas.t), k = Math.min(left, Math.max(1, Math.round(dt * 60 * (dir > 0 ? 4 : left < 160 ? 2.4 : 5))));
        for (let i = 0; i < k; i++) { dir > 0 ? gas.forward() : gas.back(); if (gas.t % 12 === 0) trace.set(gas.t, gas.spread()); }
        if (gas.t === limit) { dir = 0; if (beat === 1) lost(); else if (beat === 2) returned(); else if (beat === 3.5) choose(); else if (beat === 5) ruined(); else if (beat === 6) both(); }
      }
      flash = Math.max(0, flash - dt * .5); const b = box(), r = gas.d / L.BOX * b.w * .43;
      for (let i = 0; i < n; i++) U.set(i, b.x + gas.x[i] / L.BOX * b.w, b.y + gas.y[i] / L.BOX * b.w, i === nudged ? r * (1.5 + flash * 2) : r, 1, i === nudged ? 1 : 0); U.hideFrom(n);
    },
    under(cx, a) {
      const b = box(); cx.strokeStyle = U.inkA(.8 * a); cx.lineWidth = 1.5; cx.strokeRect(b.x, b.y, b.w, b.h);
      if (beat < 1 || !trace) return; // how scattered things are, against time, both ways from the word
      const y = b.y + b.h + 14, h = 30, X = t => b.x + b.w * (.5 + t / T / 2), lo = low, Y = s => y + h - Math.max(0, Math.min(1, (s - lo) / (.95 - lo))) * h;
      cx.globalAlpha = a; cx.strokeStyle = U.inkA(.3); cx.lineWidth = 1; cx.beginPath(); cx.moveTo(b.x, y + h + .5); cx.lineTo(b.x + b.w, y + h + .5); cx.stroke();
      cx.strokeStyle = U.inkA(1); cx.lineWidth = 2; cx.beginPath(); [...trace.keys()].sort((p, q) => p - q).forEach((t, i) => i ? cx.lineTo(X(t), Y(trace.get(t))) : cx.moveTo(X(t), Y(trace.get(t)))); cx.stroke();
      cx.fillStyle = U.css(U.pal.hot); cx.beginPath(); cx.arc(X(gas.t), Y(gas.spread()), 5, 0, 7); cx.fill();
      cx.fillStyle = U.css(U.pal.ink); cx.font = '500 13px "Hanken Grotesk", Arial, sans-serif'; cx.textAlign = 'center'; cx.fillText('the word', X(0), y + h + 17); cx.textAlign = 'left'; cx.fillText('earlier', b.x, y + h + 17); cx.textAlign = 'right'; cx.fillText('later', b.x + b.w, y + h + 17);
    }
  });
})();
