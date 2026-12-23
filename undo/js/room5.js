/* Room 5. The forgetting: laws under which "before" stops being a question with one answer. */
(function () {
  'use strict';
  const L = Laws, M = L.MOMENTS, KEEP = 154, LOSE = 78, { lerp } = U;
  let R, now, hist, beat, mode, from, to, t, dur, heap, hover, all, steps, cand, turns, everBtn, stepBtn, warm, oldP, rt;
  const cells = s => { let h = ''; for (let i = L.CELLS - 1; i >= 0; i--) h += '<i' + ((s >> i) & 1 ? ' class="on"' : '') + '></i>'; return '<span class="cells" aria-hidden="true">' + h + '</span>'; };
  const spell = s => s.toString(2).padStart(9, '0');
  const WORD = ['No', 'One', 'Two', 'Three', 'Four', 'Five', 'Six', 'Seven', 'Eight', 'Nine'], word = n => WORD[n] || n;
  const many = (n, a, b) => n + ' ' + (n === 1 ? a : b);

  function law(rule, soft) { oldP = R && R.P; R = L.river(rule); all = null; cand = null; hist = []; steps = 0; rt = soft ? 0 : 1; if (soft) U.act(); }
  function panel(switches) {
    let h = '<p class="cap big">Now&ensp;' + cells(now) + '</p>';
    if (cand) h += '<p class="cap">' + word(cand.length) + ' moments lead here. Which one was it?</p><div class="pasts">' + cand.slice(0, 6).map(s => '<button type="button" data-s="' + s + '" aria-label="' + spell(s) + '">' + cells(s) + '</button>').join('') + '</div>';
    else if (switches) h += '<p class="cap" style="margin-top:18px">The law: a cell and its two neighbours, and what the cell does next. Flip any of them.</p><div class="law">' + [7, 6, 5, 4, 3, 2, 1, 0].map(k => '<button type="button" data-k="' + k + '" aria-pressed="' + !!((R.rule >> k) & 1) + '" aria-label="When the three cells are ' + k.toString(2).padStart(3, '0') + '"><span class="cells">' + [2, 1, 0].map(b => '<i' + ((k >> b) & 1 ? ' class="on"' : '') + '></i>').join('') + '</span><b></b></button>').join('') + '</div><p class="cap" style="margin-top:12px">' + facts() + '</p>';
    const e = U.extra(h); mode = switches;
    e.querySelectorAll('[data-s]').forEach(b => { b.onclick = () => { const s = +b.dataset.s; cand = null; hop(s); lookUndo(); panel(mode); guess(); }; });
    e.querySelectorAll('[data-k]').forEach(b => { b.onclick = () => { const k = b.dataset.k; law(R.rule ^ (1 << k), true); lookUndo(); panel(true); U.$('extra').querySelector('[data-k="' + k + '"]').focus({ preventScroll: true }); U.tone(U.note(3 + +k), { len: .6 }); if (beat < 5) { beat = 5; } }; });
  }
  const facts = () => R.orphans ? 'Of 512 moments, ' + R.orphans + ' can never be reached from any other. ' + R.survivors[R.survivors.length - 1] + ' survive for good.' : 'Every moment has exactly one past. This law forgets nothing.';
  function lookUndo() { const n = R.pasts[now].length; U.undo(undo, n === 1 ? '' : 'lost'); if (all) U.undo(undoAll, R.orphans ? 'lost' : ''); }
  function hop(s) { from = now; to = s; t = 0; dur = .55; now = s; U.act(); U.tone(U.note(4 + (s % 11)), { len: .7, vol: .05 }); }
  function step() { if (all) { return march(); } cand = null; hop(R.next[now]); turns++; panel(mode); lookUndo(); if (beat === 0 && turns === 3) loops(); if (beat === 2 && turns >= 2) { beat = 2.5; U.say('<h2>It flows somewhere.</h2><p>These are streams, not rings. Everything is running down to a few last resting places.</p><p>Now press undo.</p>'); } }
  function undo() {
    const p = R.pasts[now]; U.act();
    if (p.length === 1) { hop(p[0]); panel(mode); lookUndo(); if (beat === 0) { beat = .5; U.say('<h2>Undo just works here.</h2><p>Each of the 512 dots is a whole moment of a tiny world: nine cells, on or off. A thread leads to the moment that follows. In this world every moment follows from exactly one other.</p>', [['Set them all going', everyone, 'main']]); } return; }
    if (!p.length) { U.tone(U.note(-2), { len: 1.4 }); orphan(); return; }
    cand = p.slice(); U.chord(p.slice(0, 4).map((_, i) => 4 + i * 2), { len: 1.4 }); panel(mode);
    if (beat < 3) U.say('<h2>Which past?</h2><p>The undo button hasn’t broken. The question has. ' + word(p.length) + ' different moments lead to this very one, and nothing in it says which was yours.</p>');
  }
  function guess() { if (beat < 3) { beat = 3; U.say('<h2>You chose. The world couldn’t say.</h2><p>It isn’t hidden, or spread too thin to read as in the last room. The difference between those pasts no longer exists anywhere in here.</p><p>That is forgetting: two roads that become one.</p>', [['Watch all 512 at once', everyone, 'main']]); } }
  function orphan() { U.say('<h2>This moment has no past.</h2><p>Nothing in this world leads to it. It could be placed here, as you just did, but it could never have <em>happened</em>. ' + (R.orphans > 1 ? 'There are ' + R.orphans + ' like it under this law.' : '') + '</p>', beat >= 5 ? ends() : [['Watch all 512 at once', everyone, 'main']]); if (beat < 3) beat = 3; }
  function open() { beat = 0; U.say('<h1>Every moment this world could have.</h1><p>Nine cells in a ring, each on or off: 512 possible moments, one dot each. Thread by thread, a fixed law says what comes next.</p><p>Step forward a few times. Then undo.</p>'); }
  function loops() { U.say('<h2>Round and round.</h2><p>Each step takes this moment to the one that follows it. Now try undo.</p>'); }
  function everyone() {
    all = Array.from({ length: M }, (_, i) => i); steps = 0; cand = null; mode = false; U.extra(''); lookUndo(); from = to = now; stepBtn.textContent = 'Step all';
    if (beat < 1) { beat = 1; U.say('<h2>All 512, at the same time.</h2><p>Every possible moment has a dot standing on it. Step them all, and count how many places are still taken.</p>'); } else if (beat < 5) { beat = 4; U.say('<h2>All 512, again.</h2><p>One dot on every moment. Step them a few times.</p>'); } else U.say('<h2>All 512, under your law.</h2><p>Step them, and see who is left.</p>', ends());
    tally();
  }
  function tally() { const n = new Set(all).size; U.extra('<ul class="rows"><li><span>' + many(steps, 'step', 'steps') + '</span><span>' + n + ' of 512 distinct</span><div class="bar"><b style="width:' + (n / 5.12) + '%"></b></div></li></ul>'); return n; }
  function march() {
    oldAll = all; all = all.map(s => R.next[s]); steps++; t = 0; dur = .75; U.act(); const n = tally(); lookUndo(); U.chord([5 + Math.round(n / 64), 9], { len: .9 });
    if (beat === 1 && steps === 3) U.say('<h2>Nobody ever meets.</h2><p>They move as one body. No two moments ever become the same moment, so nothing is ever lost, and from any later day you could work out every earlier one.</p><p>The gas in the last room was like this. As far as we know, so are the basic laws of physics.</p>', [['Change the law', forget, 'main']]);
    if (beat === 4 && steps === 5) U.say('<h2>They are merging.</h2><p>' + n + ' distinct moments left out of 512. The rest have not gone anywhere; they have become indistinguishable. Try undo on that.</p>', [['Is that bad?', heat, 'main']]);
  }
  let oldAll = null;
  function undoAll() { U.act(); if (!steps) return; if (R.orphans) { U.tone(U.note(-2), { len: 1.4 }); U.say('<h2>Undo to what?</h2><p>Each heap would have to split, and no dot in it remembers which way it came.</p>', beat >= 5 ? ends() : [['Is that bad?', heat, 'main']]); return; } oldAll = all; all = all.map(s => R.pasts[s][0]); steps--; t = 0; dur = .75; tally(); U.tone(U.note(8), { back: true }); }
  function forget() { beat = 2; law(LOSE, true); turns = 0; now = far(); from = to = now; stepBtn.textContent = 'Step'; panel(false); lookUndo(); U.chord([9, 6, 2, 0], { len: 2.6 }); U.say('<h2>A world that forgets.</h2><p>The same 512 moments. Only the law has changed: a few small rules about what a cell does next.</p><p>Step forward again.</p>'); }
  function far() { // start high up a long stream, so there is somewhere to fall
    const d = new Int32Array(M).fill(-1); const f = s => { if (R.loop.has(s)) return 0; if (d[s] < 0) d[s] = f(R.next[s]) + 1; return d[s]; }; let best = 0, m = -1; for (let s = 0; s < M; s++) { const v = f(s), k = R.pasts[R.next[R.next[s]]].length; if (k > 1 && v > m && v < 9) { m = v; best = s; } } return best;
  }
  function heat() {
    all = null; stepBtn.textContent = 'Step'; U.extra(''); lookUndo(); U.say('<h2>Forgetting has a price.</h2><p>If the deep laws lose nothing, then nothing can truly be erased, only pushed out of sight. Wipe one bit and its history must leave as heat: at room temperature, about three thousandths of a billionth of a billionth of a joule. It has been measured.</p><p>Real chips spend far more than that. But they can never spend less.</p>', [['So why forget at all?', why, 'main']]);
  }
  function why() { U.say('<h2>Because it is how you know anything.</h2><p>In the second room thousands of different frames ran together into one hare. You could never go back from “hare” to the frames. That was not a failure to see. That <em>was</em> the seeing.</p><p>To recognise a face, a word, a tune in a new key, you let many things become one. Understanding is choosing which differences to lose.</p>', [['Write your own law', tinker, 'main'], ['The last room', U.go('return'), 'quiet']]); }
  const ends = () => [['The last room', U.go('return'), 'main'], ['Set all 512 going', everyone, 'quiet'], ['Law switches', tinker, 'quiet']];
  function tinker() { all = null; stepBtn.textContent = 'Step'; beat = 4.5; from = to = now; U.say('<h2>Eight switches make a world.</h2><p>There are 256 laws. Most forget. Fourteen forget nothing. Can you find one that keeps everything?</p>', [['The last room', U.go('return'), 'main'], ['Set all 512 going', everyone, 'quiet']]); panel(true); lookUndo(); }

  U.rooms.push({
    id: 'forgetting', name: 'The forgetting', aria: '512 dots, each one possible moment, joined by threads to what follows. Tap a dot to stand on it.',
    enter() {
      law(KEEP); warm = new Float32Array(M); now = 2; if (R.next[now] === now) now = 11; from = to = now; t = 1; dur = .5; turns = 0; hover = -1; all = null; oldAll = null; oldP = null;
      stepBtn = U.dockButton('hand', 'Step', step); U.stageEl.className = 'tap'; lookUndo(); panel(false); open();
    },
    down(p) { if (all) return; const s = near(p); if (s >= 0) { cand = null; hop(s); panel(mode); lookUndo(); } }, move(p) { hover = near(p); },
    key(d) { if (d === 'Right') step(); if (d === 'Left') U.onUndo(); },
    frame(dt) {
      t = Math.min(1, t + dt / dur); rt = Math.min(1, rt + dt / 1.6); this.at = s => { const S = U.S, k = S.s * .485, q = R.P[s]; if (rt >= 1 || !oldP) return [S.cx + q[0] * k, S.cy + q[1] * k]; const e = U.swing(rt), o = oldP[s]; return [S.cx + lerp(o[0], q[0], e) * k, S.cy + lerp(o[1], q[1], e) * k]; };
      const u = U.S.s * .485 * R.unit, r = U.clamp(u * .27, 1.5, 5), e = U.swing(t);
      if (all) {
        const c = new Int32Array(M), o = oldAll || all; for (const s of all) c[s]++;
        for (let i = 0; i < M; i++) { const a = this.at(o[i]), b = this.at(all[i]), sz = Math.sqrt(c[all[i]]); U.set(i, lerp(a[0], b[0], e), lerp(a[1], b[1], e), lerp(U.D.r[i] || r, Math.min(r * sz * 1.05, U.S.s * .05), .12), 1, sz > 1.01 ? Math.min(1, .3 + sz * .14) : 0); }
      } else {
        const p = R.pasts[now];
        for (let i = 0; i < M; i++) { const [x, y] = this.at(i), hot = i === now ? 1 : cand && cand.includes(i) ? .8 : 0; warm[i] += (hot - warm[i]) * .2; U.set(i, x, y, r * (1 + warm[i] * (i === now ? 0 : 1) + (i === hover ? .8 : 0)), p.length && R.loop.has(i) ? 1 : .72, i === now ? 0 : warm[i]); }
      }
      U.hideFrom(M);
    },
    under(cx, a) {
      cx.lineWidth = U.S.s < 420 ? .7 : 1; cx.strokeStyle = U.inkA(.3 * a); cx.beginPath(); for (let i = 0; i < M; i++) { const n = R.next[i]; if (n === i) continue; const p = this.at(i), q = this.at(n); cx.moveTo(p[0], p[1]); cx.lineTo(q[0], q[1]); } cx.stroke();
      if (cand) { cx.strokeStyle = U.hotA(a); cx.lineWidth = 2; cx.beginPath(); for (const s of cand) { const p = this.at(s), q = this.at(now); cx.moveTo(...p); cx.lineTo(...q); } cx.stroke(); }
    },
    over(cx, a) { if (all) return; const p = this.at(from), q = this.at(to), e = U.swing(t), k = 6.5 * a; cx.fillStyle = U.css(U.pal.hot); cx.beginPath(); cx.arc(lerp(p[0], q[0], e), lerp(p[1], q[1], e), k, 0, 7); cx.fill(); cx.strokeStyle = U.hotA(.5 * a); cx.lineWidth = 1.5; cx.beginPath(); cx.arc(lerp(p[0], q[0], e), lerp(p[1], q[1], e), k + 5 + Math.sin(U.t * 2.4) * 1.5, 0, 7); cx.stroke(); }
  });
  function near(p) { let b = -1, m = 20; for (let i = 0; i < M; i++) { const q = U.room.at ? U.room.at(i) : [0, 0], d = Math.hypot(q[0] - p.x, q[1] - p.y); if (d < m) { m = d; b = i; } } return b; }
})();
