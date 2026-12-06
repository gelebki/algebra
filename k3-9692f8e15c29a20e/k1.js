/* Kolokwium 2 — Lista 1: proste w przestrzeni (zadania z zeszytu: 3.1, 4.1, 6.1, 7, 8, 9.1, 11.2) */
(function () {
  'use strict';
  const A = AQ, K = A.K, KK = A.KK, { T, R, Q, qt, qadd, qsub, qmul, qdiv, par, V, vt, ptx, mk, mkMulti, yesNo, retry } = K;
  const { qv, qvTex, intDir, scaleOf, crossQ, canonTex, canonDir, canonPt, canonRead, rndTerms, casesTex, lineAns } = KK;
  const pt = (n, p) => ptx(n, p);
  const detTex = (a, b, r) => KK.crossExp(a, b, r);
  const lw = (P, v, why) => [lineAns(P, v), why];

  /* ===== 3.1 — prosta przez A równoległa do l1 (l1 w postaci kanonicznej) ===== */
  function parItem(Ap, ts) {
    const dir = canonDir(ts), Q1 = canonPt(ts), sm = KK.simplify(dir, '\\vec v'), d = sm.d;
    const steps = [T`Prostą $l_1$ podano w postaci kanonicznej $\frac{x-x_0}{v_x}=\frac{y-y_0}{v_y}=\frac{z-z_0}{v_z}$: w licznikach są współrzędne jej punktu, w mianownikach — wektor kierunkowy (kierunek, w którym biegnie prosta).`, canonRead(ts, 'l_1'), T`Odczytujemy: punkt prostej $l_1$ to $(${Q1.join(',')})$, wektor kierunkowy $\vec v_{l_1}=${qvTex(dir)}$.`,
      T`Proste równoległe biegną w tym samym kierunku, więc szukana prosta ma <b>ten sam wektor kierunkowy</b> $\vec v=${qvTex(dir)}$. Inny jest tylko punkt — teraz $A${vt(Ap)}$.`, sm.text,
      T`Postać parametryczna $x=v_xt+x_0,\ y=v_yt+y_0,\ z=v_zt+z_0$ z $\vec v=${vt(d, '[]')}$ i punktem $A${vt(Ap)}$: $\ ${casesTex(Ap, d)},\ t\in\mathbb R$.`].filter(Boolean);
    return mk({ gk: 'par', q: T`Napisz równanie prostej $l$ przechodzącej przez punkt $${pt('A', Ap)}$ równoległej do prostej $${canonTex(ts, 'l_1')}$.`, tex: lineAns(Ap, d),
      wrong: [lw(Ap, ts.map(t => t.c), 'Przy zmiennej stoi liczba — np. $2y-4=\\frac{y-2}{\\frac12}$, więc ta współrzędna wektora to $\\frac12$, a nie $1$.'), lw(Q1, d, 'To prosta $l_1$ — szukana ma przechodzić przez $A$.'), lw(Ap, [d[0], -d[1], d[2]], 'Błąd znaku we współrzędnej wektora kierunkowego.'), lw(d, Ap, 'Pomylone: punkt to $A$, wektor kierunkowy to mianowniki.')],
      steps });
  }
  /* ===== 4.1 — prosta przez A prostopadła do l1 i l2 ===== */
  function perp2Item(Ap, Q1, v1, ts) {
    const v2 = canonDir(ts), s2 = KK.simplify(v2, '\\vec v_2'), w2 = s2.d, v = V.cross(v1, w2), sv = KK.simplify(v, '\\vec v'), d = sv.d;
    const steps = [T`$l_1$ jest w postaci parametrycznej — jej wektor kierunkowy to liczby stojące przy $t$: $\vec v_1=${vt(v1, '[]')}$.`, canonRead(ts, 'l_2'), T`$l_2$ jest w postaci kanonicznej — wektor kierunkowy to mianowniki: $\vec v_2=${qvTex(v2)}$.`, s2.text,
      T`Szukana prosta ma być prostopadła do $l_1$ i do $l_2$, więc jej wektor kierunkowy ma być prostopadły do $\vec v_1$ i do $\vec v_2$. Taki wektor daje iloczyn wektorowy. Mnożymy wektorowo $\vec v_1=${vt(v1, '[]')}$ i $\vec v_2=${vt(w2, '[]')}$: $$${detTex(v1, w2, vt(v, '[]'))}$$`,
      sv.text, T`Postać parametryczna z $\vec v=${vt(d, '[]')}$ i punktem $A${vt(Ap)}$: $\ ${casesTex(Ap, d)},\ t\in\mathbb R$.`].filter(Boolean);
    return mk({ gk: 'perp2', q: T`Napisz równanie prostej $l$ przechodzącej przez punkt $${pt('A', Ap)}$, prostopadłej do prostych $${casesTex(Q1, v1, 'l_1')}$ oraz $${canonTex(ts, 'l_2')}$.`, tex: lineAns(Ap, d),
      wrong: [lw(Ap, intDir(crossQ(v1, ts.map(t => t.c))), 'Wektor $\\vec v_2$: przy zmiennej stoi liczba (np. $2x=\\frac{x}{\\frac12}$) — trzeba ją przenieść do mianownika.'), lw(Ap, [d[0], -d[1], d[2]], 'Środkowa współrzędna iloczynu wektorowego ma znak minus.'), lw(Ap, intDir(qv(v1).map((x, i) => qadd(x, qv(v2)[i]))), 'Wektor prostopadły do obu to iloczyn wektorowy, nie suma.'), lw(Ap, v1, 'Ta prosta jest równoległa do $l_1$, a ma być prostopadła.')],
      steps });
  }
  /* ===== 6.1 — prosta przez P prostopadła do płaszczyzny ===== */
  function lperpItem(P, pl) {
    const n = pl.slice(0, 3);
    return mk({ gk: 'lperp', q: T`Napisz równanie prostej $l$ przechodzącej przez punkt $${pt('P', P)}$ prostopadłej do płaszczyzny $${K.planeTex(pl, '\\pi')}$.`, tex: lineAns(P, n),
      wrong: [lw(P, [n[0], n[1], pl[3]], 'Wektor normalny to współczynniki przy $x,y,z$ — bez wyrazu wolnego.'), lw(P, [n[0], -n[1] || 1, n[2]], 'Przepisz dokładnie współczynniki (z ich znakami).'), lw(n, P, 'Pomylone: punkt to $P$, kierunek to $\\vec n$.'), lw(P, V.cross(n, [0, 1, 0]).some(x => x) ? V.cross(n, [0, 1, 0]) : [1, 1, 1], 'Ta prosta jest równoległa do płaszczyzny, nie prostopadła.')],
      steps: [T`Wektor normalny płaszczyzny to liczby przy $x,y,z$ w jej równaniu — strzałka prostopadła do płaszczyzny. Prosta prostopadła do płaszczyzny biegnie dokładnie wzdłuż tej strzałki: $\vec v_l=\vec n_\pi=${vt(n, '[]')}$ (współczynniki przy $x,y,z$${n.some(x => !x) ? '; brak zmiennej = współczynnik $0$' : ''}).`, T`Przez $P$: $\ ${casesTex(P, n)},\ t\in\mathbb R$.`] });
  }
  /* ===== 7 — prosta jako krawędź dwóch płaszczyzn ===== */
  function edgeItem(n1, n2, P0) {
    const p1 = [...n1, -V.dot(n1, P0)], p2 = [...n2, -V.dot(n2, P0)], v = V.cross(n1, n2);
    const yz = (n, D) => K.linTex([n[1], n[2]], ['y', 'z'], D) + '=0';
    // rozwiązanie układu dla x=0 (opisane jak w zeszycie)
    // układ dla x=0: a1·y + b1·z + D1 = 0, a2·y + b2·z + D2 = 0
    const [a1, b1, d1] = [n1[1], n1[2], p1[3]], [a2, b2, d2] = [n2[1], n2[2], p2[3]];
    const sol = [];
    const one = (a, b, d, other) => (a === 0 ? T`W ${other} równaniu nie ma $y$: $${K.linTex([b], ['z'], d)}=0\Rightarrow z=${P0[2]}$.` : T`W ${other} równaniu nie ma $z$: $${K.linTex([a], ['y'], d)}=0\Rightarrow y=${P0[1]}$.`);
    if (!a1 || !b1) { sol.push(one(a1, b1, d1, 'pierwszym')); sol.push(!a1 ? T`Wstawiamy $z=${P0[2]}$ do drugiego: $${K.linTex([a2], ['y'], b2 * P0[2] + d2)}=0\Rightarrow y=${P0[1]}$.` : T`Wstawiamy $y=${P0[1]}$ do drugiego: $${K.linTex([b2], ['z'], a2 * P0[1] + d2)}=0\Rightarrow z=${P0[2]}$.`); }
    else if (!a2 || !b2) { sol.push(one(a2, b2, d2, 'drugim')); sol.push(!a2 ? T`Wstawiamy $z=${P0[2]}$ do pierwszego: $${K.linTex([a1], ['y'], b1 * P0[2] + d1)}=0\Rightarrow y=${P0[1]}$.` : T`Wstawiamy $y=${P0[1]}$ do pierwszego: $${K.linTex([b1], ['z'], a1 * P0[1] + d1)}=0\Rightarrow z=${P0[2]}$.`); }
    else {
      // eliminacja y: pierwsze · a2 − drugie · a1
      const cz = b1 * a2 - b2 * a1, cd = d1 * a2 - d2 * a1;
      sol.push(T`Usuwamy $y$: pierwsze równanie mnożymy przez $${par(String(a2))}$, drugie przez $${par(String(a1))}$ i odejmujemy: $${K.linTex([cz], ['z'], cd)}=0\Rightarrow z=${P0[2]}$.`);
      sol.push(T`Wstawiamy $z=${P0[2]}$ do pierwszego: $${K.linTex([a1], ['y'], b1 * P0[2] + d1)}=0\Rightarrow y=${P0[1]}$.`);
    }
    const shifted = [P0[0], P0[1] + 1, P0[2]];
    return mk({ gk: 'edge', q: T`Napisz równanie prostej $l$ będącej krawędzią przecięcia płaszczyzn $${K.planeTex(p1, '\\pi_1')}$ i $${K.planeTex(p2, '\\pi_2')}$.`, tex: lineAns(P0, v),
      wrong: [lw(P0, V.add(n1, n2), 'Kierunek krawędzi jest prostopadły do obu normalnych — to $\\vec n_1\\times\\vec n_2$, nie suma.'), lw(P0, [v[0], -v[1], v[2]], 'Środkowa współrzędna iloczynu wektorowego ma znak minus.'), lw(P0, n1, 'To prosta prostopadła do $\\pi_1$, a nie leżąca w niej.'), lw(shifted, v, 'Punkt musi spełniać oba równania — sprawdź rozwiązanie układu.')],
      steps: [T`Wektory normalne (liczby przy $x,y,z$): $\vec n_{\pi_1}=${vt(n1, '[]')}$, $\vec n_{\pi_2}=${vt(n2, '[]')}$. Krawędź leży w obu płaszczyznach, więc jej kierunek jest prostopadły do obu normalnych — to iloczyn wektorowy. Mnożymy wektorowo $\vec n_{\pi_1}=${vt(n1, '[]')}$ i $\vec n_{\pi_2}=${vt(n2, '[]')}$: $$${detTex(n1, n2, vt(v, '[]'))}$$`, KK.simplify(v, '\\vec v_l').text,
        T`Punkt krawędzi: podstawiamy $x=0$ do obu równań: $\begin{cases}${yz(n1, p1[3])}\\${yz(n2, p2[3])}\end{cases}$.`, ...sol,
        T`Mamy punkt $P(${P0.join(',')})$ i kierunek $\vec v_l=${vt(KK.simplify(v).d, '[]')}$. Prosta: $${casesTex(P0, KK.simplify(v).d)},\ t\in\mathbb R$ (kanonicznie: $${K.lineCanon(P0, KK.simplify(v).d, 'l')}$).`].filter(Boolean) });
  }
  /* ===== 8 — prosta przez P i Q, czy R na niej leży ===== */
  function ptsItem(P, Qp, Rp) {
    const v = V.sub(Qp, P);
    const ts = [0, 1, 2].map(i => (v[i] ? Q(Rp[i] - P[i], v[i]) : null));
    const xs = ['x', 'y', 'z'];
    const rows = [0, 1, 2].map(i => (v[i] ? T`${xs[i]}:\ ${Rp[i]}=${qt([v[i], 1]) === '1' ? '' : qt([v[i], 1]) === '-1' ? '-' : v[i]}t${P[i] ? (P[i] > 0 ? '+' + P[i] : P[i]) : ''}\Rightarrow t=${qt(ts[i])}` : T`${xs[i]}:\ ${Rp[i]}=${P[i]}\ ${Rp[i] === P[i] ? '✓' : '✗'}`));
    const vals = ts.filter(Boolean).map(x => x[0] / x[1]);
    const on = vals.every(x => Math.abs(x - vals[0]) < 1e-12) && [0, 1, 2].every(i => v[i] || Rp[i] === P[i]);
    return mkMulti({ gk: 'pts', q: T`Napisz równanie prostej $l$ przechodzącej przez punkty $${pt('P', P)}$ i $${pt('Q', Qp)}$. Sprawdź, czy punkt $${pt('R', Rp)}$ leży na tej prostej.`,
      parts: [{ label: 'l', tex: lineAns(P, v), wrong: [lw(P, Qp, 'Wektor kierunkowy to $\\overrightarrow{PQ}=Q-P$, nie współrzędne $Q$.'), lw(P, V.add(P, Qp), 'Odejmujemy współrzędne: $Q-P$.'), lw(Qp, V.sub(Rp, P), 'Prosta ma przechodzić przez $P$ i $Q$ — $R$ dopiero sprawdzamy.'), lw(P, [v[0] + 1, v[1], v[2]], 'Błąd przy odejmowaniu współrzędnych $Q-P$.'), lw(P, [-v[0], v[1], v[2]], 'Odejmujemy w tej samej kolejności we wszystkich współrzędnych.')] },
        yesNo('R\\in l?', on, on ? 'Ze wszystkich współrzędnych wychodzi to samo $t$.' : 'Z różnych współrzędnych wychodzą różne $t$ — punkt nie leży na prostej.')],
      steps: [T`Prosta przechodzi przez $P$ i $Q$, więc biegnie w kierunku wektora od $P$ do $Q$ (koniec minus początek): $\vec v_l=\overrightarrow{PQ}=[${Qp[0]}-${par(String(P[0]))},\ ${Qp[1]}-${par(String(P[1]))},\ ${Qp[2]}-${par(String(P[2]))}]=${vt(v, '[]')}$.`, T`$${casesTex(P, v, 'l')},\ t\in\mathbb R$.`,
        T`Punkt leży na prostej, jeśli jakieś jedno $t$ daje dokładnie ten punkt. Wstawiamy $R$ i z każdej współrzędnej osobno liczymy $t$: $\begin{cases}${rows.join('\\\\')}\end{cases}$`,
        on ? T`To samo $t$ we wszystkich — <b>punkt $R$ leży na prostej $PQ$</b>.` : T`Różne wartości — <b>punkt $R$ nie należy do prostej $PQ$</b>.`] });
  }
  /* ===== 9.1 — wzajemne położenie dwóch prostych ===== */
  const SK = T`\text{skośne (brak punktów wspólnych)}`, PR = T`\text{równoległe (różne)}`, PK = T`\text{pokrywają się}`;
  const CR = p => T`\text{przecinają się w punkcie }${vt(p)}`;
  function posItem(ts1, ts2) {
    const Ap = canonPt(ts1), v1o = canonDir(ts1), Bp = canonPt(ts2), v2o = canonDir(ts2), s1 = KK.simplify(v1o, '\\vec v_1'), s2 = KK.simplify(v2o, '\\vec v_2'), v1 = s1.d, v2 = s2.d;
    const c = crossQ(v1, v2), parallel = c.every(x => x[0] === 0);
    const steps = [canonRead(ts1, 'l_1'), canonRead(ts2, 'l_2'), T`Wektory kierunkowe (mianowniki): $\vec v_1=${qvTex(v1o)}$, $\ \vec v_2=${qvTex(v2o)}$ — ${parallel ? 'współrzędne są proporcjonalne, wektory równoległe.' : 'współrzędne nie są proporcjonalne, więc proste nie są równoległe.'}`].filter(Boolean);
    if (s1.text) steps.push(s1.text); if (s2.text) steps.push(s2.text);
    steps.push(T`Postaci parametryczne (u drugiej prostej inny parametr — $s$): $${casesTex(Ap, v1, 'l_1', 't')}$, $\ ${casesTex(Bp, v2, 'l_2', 's')}$.`);
    let ans, wrong;
    if (parallel) {
      // czy B leży na l1
      const w = V.sub(Bp, Ap), on = V.zero(V.cross(intDir(v1), w));
      ans = on ? PK : PR;
      const tt = [0, 1, 2].map(m => (qv(v1)[m][0] ? qdiv([Bp[m] - Ap[m], 1], qv(v1)[m]) : null));
      steps.push(T`Sprawdzamy, czy punkt $(${Bp.join(',')})$ prostej $l_2$ leży na $l_1$ — wstawiamy go do $l_1$ i liczymy $t$ z każdej współrzędnej: ${tt.map((x, m) => (x ? '$t=' + qt(x) + '$' : '$' + Bp[m] + (Bp[m] === Ap[m] ? '=' : '\\neq') + Ap[m] + '$')).join(', ')}.`);
      steps.push(on ? T`Wszędzie to samo $t$ — punkt leży na $l_1$, więc <b>proste się pokrywają</b>.` : T`Wartości są różne — punkt nie leży na $l_1$, więc <b>proste są równoległe i różne</b>.`);
      wrong = [[on ? PR : PK, 'Sprawdź, czy punkt jednej prostej leży na drugiej.'], [SK, 'Wektory kierunkowe są równoległe, więc proste nie mogą być skośne.'], [CR(Ap), 'Proste równoległe (różne) nie mają punktu wspólnego.']];
    } else {
      // t·v1 − s·v2 = B − A: wybieramy dwie współrzędne z niezerowym wyznacznikiem
      const a = qv(v1), b = qv(v2), r = V.sub(Bp, Ap).map(x => [x, 1]);
      let I = null;
      for (const [i, j] of [[0, 1], [0, 2], [1, 2]]) { const det = qsub(qmul(a[i], [-b[j][0], b[j][1]]), qmul([-b[i][0], b[i][1]], a[j])); if (det[0]) { I = [i, j, det]; break; } }
      const [i, j, det] = I;
      const t = qdiv(qsub(qmul(r[i], [-b[j][0], b[j][1]]), qmul([-b[i][0], b[i][1]], r[j])), det);
      const s = qdiv(qsub(qmul(a[i], r[j]), qmul(r[i], a[j])), det);
      const k = 3 - i - j, lhs = qadd([Ap[k], 1], qmul(t, a[k])), rhs = qadd([Bp[k], 1], qmul(s, b[k]));
      const meet = lhs[0] === rhs[0] && lhs[1] === rhs[1];
      const xs = ['x', 'y', 'z'];
      const eq = m => { const l = qt(a[m]), rr = qt(b[m]); return T`${l === '0' ? '' : (l === '1' ? '' : l === '-1' ? '-' : l) + 't'}${Ap[m] ? (Ap[m] > 0 && l !== '0' ? '+' : '') + Ap[m] : (l === '0' ? '0' : '')}=${rr === '0' ? '' : (rr === '1' ? '' : rr === '-1' ? '-' : rr) + 's'}${Bp[m] ? (Bp[m] > 0 && rr !== '0' ? '+' : '') + Bp[m] : (rr === '0' ? '0' : '')}`; };
      steps.push(T`Szukamy punktu wspólnego — przyrównujemy współrzędne: $\begin{cases}${[0, 1, 2].map(eq).join('\\\\')}\end{cases}$`);
      steps.push(T`Z równań dla $${xs[i]}$ i $${xs[j]}$: $t=${qt(t)}$, $s=${qt(s)}$.`);
      steps.push(T`Sprawdzamy równanie dla $${xs[k]}$: lewa strona $${qt(lhs)}$, prawa $${qt(rhs)}$ — ${meet ? 'zgadza się.' : 'nie zgadza się, sprzeczność.'}`);
      const X = qv(Ap).map((x, m) => qadd(x, qmul(t, a[m])));
      const Xi = X.every(x => x[1] === 1) ? X.map(x => x[0]) : null;
      if (meet) { ans = Xi ? CR(Xi) : T`\text{przecinają się w punkcie }${qvTex(X, '()')}`; steps.push(T`Proste <b>przecinają się</b> w punkcie $${qvTex(X, '()')}$ (wstawiamy $t$ do $l_1$).`); }
      else { ans = SK; steps.push(T`Brak punktów wspólnych i proste nie są równoległe — <b>proste są skośne</b>.`); }
      wrong = meet ? [[SK, 'Sprawdź jeszcze raz trzecie równanie — zgadza się, więc punkt wspólny istnieje.'], [PR, 'Wektory kierunkowe nie są proporcjonalne.'], [Xi ? CR(V.add(Xi, [0, 0, 1])) : PK, 'Punkt wspólny liczymy, wstawiając $t$ do $l_1$ (albo $s$ do $l_2$).']]
        : [[Xi ? CR(Xi) : CR(Ap), 'Wartości $t$, $s$ z dwóch równań muszą spełniać też trzecie — tu nie spełniają.'], [PR, 'Wektory kierunkowe nie są proporcjonalne, więc proste nie są równoległe.'], [PK, 'Proste pokrywające się mają równoległe kierunki.']];
    }
    return mk({ gk: 'pos', q: T`Zbadaj wzajemne położenie prostych $${canonTex(ts1, 'l_1')}$ oraz $${canonTex(ts2, 'l_2')}$.`, tex: ans, wrong, steps });
  }
  /* ===== 11.2 — prosta przez P równoległa do π, prostopadła do l1 (l1 jako dwie płaszczyzny) ===== */
  function parPlItem(P, pa, pb, ppi) {
    const na = pa.slice(0, 3), nb = pb.slice(0, 3), n = ppi.slice(0, 3), vl0 = V.cross(na, nb), svl = KK.simplify(vl0, '\\vec v_{l_1}'), vl = svl.d, v0 = V.cross(n, vl), sv = KK.simplify(v0, '\\vec v'), v = sv.d;
    return mk({ gk: 'parpl', q: T`Napisz równanie prostej $l$ przechodzącej przez punkt $${pt('P', P)}$, równoległej do płaszczyzny $${K.planeTex(ppi, '\\pi')}$ i prostopadłej do prostej $l_1:\ \begin{cases}${K.planeTex(pa)}\\${K.planeTex(pb)}\end{cases}$.`, tex: lineAns(P, v),
      wrong: [lw(P, vl, 'To kierunek $l_1$ — szukana prosta ma być do niej prostopadła.'), lw(P, n, 'To prosta prostopadła do $\\pi$, a ma być równoległa.'), lw(P, [v[0], -v[1], v[2]], 'Środkowa współrzędna iloczynu wektorowego ma znak minus.'), lw(P, V.cross(n, na), 'Do iloczynu bierzemy kierunek prostej $l_1$, czyli $\\vec n_1\\times\\vec n_2$.')],
      steps: [T`Najpierw kierunek prostej $l_1$. Jest ona zapisana jako dwie płaszczyzny (krawędź), więc jej kierunek to iloczyn wektorowy ich normalnych. Mnożymy $\vec n_1=${vt(na, '[]')}$ i $\vec n_2=${vt(nb, '[]')}$: $$${detTex(na, nb, vt(vl0, '[]'))}$$`, svl.text,
        T`Szukana prosta ma być równoległa do $\pi$ (czyli prostopadła do $\vec n_\pi$) i prostopadła do $l_1$ (czyli do $\vec v_{l_1}$). Wektor prostopadły do obu to ich iloczyn wektorowy. Mnożymy $\vec n_\pi=${vt(n, '[]')}$ i $\vec v_{l_1}=${vt(vl, '[]')}$: $$${detTex(n, vl, vt(v0, '[]'))}$$`, sv.text,
        T`Prosta przez $P${vt(P)}$ z $\vec v=${vt(v, '[]')}$: $\ ${casesTex(P, v)},\ t\in\mathbb R$ (kanonicznie: $${K.lineCanon(P, v, 'l')}$).`].filter(Boolean) });
  }

  /* ---------- generatory ---------- */
  const rP = () => V.rnd(4, false);
  const okv = v => !V.zero(v) && v.filter(x => !x).length <= 1;
  const gen = {
    par: () => parItem(rP(), rndTerms(true)),
    perp2: () => retry(() => { const v1 = V.rnd(3), ts = rndTerms(true); if (!okv(v1) || crossQ(v1, canonDir(ts)).every(x => !x[0])) return null; return perp2Item(rP(), rP(), v1, ts); }),
    lperp: () => retry(() => { const n = V.rnd(3); if (!okv(n) || K.gcdA(n) > 1) return null; const P = rP(), pl = [...n, R.int(-8, 8)]; return V.dot(n, P) + pl[3] ? lperpItem(P, pl) : null; }),
    edge: () => retry(() => { const n1 = V.rnd(3), n2 = V.rnd(3); if (!okv(n1) || !okv(n2) || K.gcdA(n1) > 1 || K.gcdA(n2) > 1) return null; const v = V.cross(n1, n2); if (!v[0] || v.some(x => Math.abs(x) > 12)) return null; return edgeItem(n1, n2, [0, R.int(-6, 6), R.int(-6, 6)]); }),
    pts: () => retry(() => { const P = rP(), v = V.rnd(3); if (!okv(v)) return null; const Qp = V.add(P, v); const on = R.int(0, 9) < 4; let Rp = on ? V.add(P, V.sc(R.pick([-2, -1, 2, 3]), v)) : V.add(V.add(P, V.sc(R.pick([-1, 2]), v)), R.pick([[0, 0, 1], [1, 0, 0], [0, -1, 0]])); if (Rp.some(x => Math.abs(x) > 12)) return null; return ptsItem(P, Qp, Rp); }),
    pos: () => retry(() => {
      const kind = R.pick(['skew', 'skew', 'cross', 'cross', 'par']);
      const ts1 = rndTerms(R.int(0, 1) === 1), v1 = canonDir(ts1), L1 = ts1.reduce((m, t) => KK.lcm(m, t.a), 1), A0 = canonPt(ts1);
      let ts2;
      if (kind === 'par') { const d = intDir(v1), lam = R.pick([1, 2, -1]); ts2 = d.map(x => ({ p: R.int(-4, 4), a: 1, c: lam * x })); if (ts2.some(t => !t.c)) return null; }
      else {
        const t2 = rndTerms(R.int(0, 1) === 1); if (crossQ(v1, canonDir(t2)).every(x => !x[0])) return null;
        const L2 = t2.reduce((m, t) => KK.lcm(m, t.a), 1), X = qv(A0).map((x, i) => qadd(x, qmul([R.nz(-2, 2) * L1, 1], qv(v1)[i]))); if (X.some(x => x[1] !== 1)) return null;
        const s0 = R.nz(-2, 2) * L2; let B = X.map((x, i) => x[0] - (t2[i].c * s0) / t2[i].a);
        if (kind === 'skew') { const e = R.pick([[1, 0, 0], [0, 1, 0], [0, 0, 1]]); if (!V.triple(intDir(v1), intDir(canonDir(t2)), e)) return null; B = V.add(B, e); }
        if (B.some(x => !Number.isInteger(x) || Math.abs(x) > 9)) return null;
        ts2 = t2.map((t, i) => ({ p: B[i], a: t.a, c: t.c }));
      }
      if (ts2.some(t => !t.c) || ts1.some(t => Math.abs(t.p) > 9)) return null;
      return posItem(ts1, ts2);
    }),
    parpl: () => retry(() => { const na = V.rnd(3), nb = V.rnd(3), n = V.rnd(3); if (![na, nb, n].every(okv)) return null; const vl = V.cross(na, nb), v = V.cross(n, vl); if (V.zero(vl) || V.zero(v) || v.some(x => Math.abs(x) > 30)) return null; return parPlItem(rP(), [...na, R.int(-9, 9)], [...nb, R.int(-9, 9)], [...n, R.int(-9, 9)]); }),
  };

  Object.assign(A.IDEAS, {
    '1.1': T`Z postaci kanonicznej $l_1$ odczytujemy wektor kierunkowy (mianowniki — uwaga na liczby przy zmiennych). Prosta równoległa ma ten sam wektor; zaczepiamy ją w punkcie $A$.`,
    '1.2': T`Odczytujemy $\vec v_1$ i $\vec v_2$. Wektor prostopadły do obu to iloczyn wektorowy $\vec v_1\times\vec v_2$. Zaczepiamy w $A$.`,
    '1.3': T`Kierunek prostej prostopadłej do płaszczyzny to wektor normalny $\vec n_\pi$ (współczynniki przy $x,y,z$). Zaczepiamy w $P$.`,
    '1.4': T`Kierunek krawędzi: $\vec n_1\times\vec n_2$. Punkt: wstawiamy $x=0$ do obu równań i rozwiązujemy układ dwóch równań.`,
    '1.5': T`Wektor $\overrightarrow{PQ}=Q-P$, postać parametryczna przez $P$. Potem wstawiamy $R$ i liczymy $t$ z każdej współrzędnej — muszą wyjść równe.`,
    '1.6': T`Najpierw kierunki: czy są proporcjonalne? Jeśli nie — przyrównujemy postaci parametryczne (parametry $t$ i $s$), liczymy $t,s$ z dwóch równań i sprawdzamy trzecie.`,
    '1.7': T`Kierunek $l_1$: iloczyn normalnych jej dwóch płaszczyzn. Szukany kierunek jest prostopadły do $\vec n_\pi$ i do $\vec v_{l_1}$, więc $\vec v=\vec n_\pi\times\vec v_{l_1}$.`,
  });

  const T31 = [{ p: 3, a: 1, c: 3 }, { p: 2, a: 2, c: 1 }, { p: 0, a: 1, c: 6 }];
  const T41 = [{ p: 0, a: 2, c: 1 }, { p: 0, a: 1, c: 1 }, { p: 6, a: 1, c: 3 }];
  const T91a = [{ p: 0, a: 1, c: 1 }, { p: 0, a: 3, c: 1 }, { p: 1, a: 1, c: 1 }], T91b = [{ p: 2, a: 1, c: 3 }, { p: 0, a: 1, c: -1 }, { p: 1, a: 1, c: 2 }];
  A.addTasks({
    num: 1, id: 'p1', subject: 'alg', title: 'Lista 1', name: 'Proste w przestrzeni', hue: 'l1',
    blurb: 'Postać kanoniczna i parametryczna, proste równoległe i prostopadłe, krawędź płaszczyzn, punkt na prostej, wzajemne położenie prostych.',
    tasks: [
      { id: '1.1', no: '3.1', name: 'Prosta równoległa do prostej', statement: '', wzIds: ['basics', 'canon', 'linepar2'], gen: gen.par, items: [Object.assign(parItem([2, 0, 1], T31), { label: '3.1' })] },
      { id: '1.2', no: '4.1', name: 'Prosta prostopadła do dwóch prostych', statement: '', wzIds: ['basics', 'perp2', 'canon', 'cross'], gen: gen.perp2, items: [Object.assign(perp2Item([3, 2, -1], [0, 4, 1], [1, 0, 2], T41), { label: '4.1' })] },
      { id: '1.3', no: '6.1', name: 'Prosta prostopadła do płaszczyzny', statement: '', wzIds: ['basics', 'lineperp', 'canon'], gen: gen.lperp, items: [Object.assign(lperpItem([1, -5, 3], [1, 0, -3, 7]), { label: '6.1' })] },
      { id: '1.4', no: '7', name: 'Krawędź dwóch płaszczyzn', statement: '', wzIds: ['basics', 'edge', 'cross', 'canon'], gen: gen.edge, items: [Object.assign(edgeItem([1, 0, 2], [1, -1, 0], [0, 6, 2]), { label: '7' })] },
      { id: '1.5', no: '8', name: 'Prosta przez dwa punkty, punkt na prostej', statement: '', wzIds: ['basics', 'twopts', 'ptline', 'canon'], gen: gen.pts, items: [Object.assign(ptsItem([3, 4, -2], [5, 6, 2], [1, 2, -3]), { label: '8' })] },
      { id: '1.6', no: '9.1', name: 'Wzajemne położenie prostych', statement: '', wzIds: ['basics', 'position', 'canon'], gen: gen.pos, items: [Object.assign(posItem(T91a, T91b), { label: '9.1' })] },
      { id: '1.7', no: '11.2', name: 'Prosta równoległa do płaszczyzny, prostopadła do prostej', statement: '', wzIds: ['basics', 'parplperp', 'edge', 'cross', 'canon'], gen: gen.parpl, items: [Object.assign(parPlItem([3, 4, 1], [1, -1, -2, -18], [0, 1, -3, -6], [1, 1, -3, -7]), { label: '11.2' })] },
    ],
  });
})();
