/* Kolokwium 2 — Lista 2: płaszczyzny (zadania z zeszytu: zad 7, zad 8, 10.1, 4.1, 5.1, 11.1) */
(function () {
  'use strict';
  const A = AQ, K = A.K, KK = A.KK, { T, R, Q, qt, qadd, qmul, par, V, vt, ptx, mk, retry, rsTex, planeTex, planeNorm, pnTex } = K;
  const { qv, qvTex, intDir, crossQ, canonTex, canonDir, canonRead, rndTerms } = KK;
  const pt = (n, p) => ptx(n, p);
  const detTex = (a, b, r) => KK.crossExp(a, b, r);
  const pl = p => planeTex(planeNorm(p));
  const thr = (n, P) => [...n, -V.dot(n, P)];
  const wD = (n, P) => [...n, V.dot(n, P)]; // zły znak wyrazu wolnego
  // A(x−x0)+… z ułamkami (dla wektora wymiernego)
  function pnTexQ(nq, P) {
    const xs = ['x', 'y', 'z']; let s = '';
    qv(nq).forEach((c, i) => {
      if (!c[0]) return; const inner = P[i] === 0 ? xs[i] : '(' + xs[i] + (P[i] > 0 ? '-' + P[i] : '+' + (-P[i])) + ')';
      const neg = c[0] < 0, a = qt([Math.abs(c[0]), c[1]]), t = (a === '1' ? '' : a) + inner;
      s += s ? (neg ? '-' : '+') + t : (neg ? '-' : '') + t;
    });
    return s + '=0';
  }
  // rozwinięcie nawiasów jak w zeszycie: x+1-y+4+6z-6=0
  function expandTex(n, P) {
    const xs = ['x', 'y', 'z']; let s = '';
    const add = (c, t) => { if (!c) return; const a = Math.abs(c), tt = t ? (a === 1 ? '' : a) + t : String(a); s += s ? (c < 0 ? '-' : '+') + tt : (c < 0 ? '-' : '') + tt; };
    n.forEach((c, i) => { add(c, xs[i]); add(-c * P[i], ''); });
    return (s || '0') + '=0';
  }
  const PN = T`Równanie płaszczyzny piszemy ze wzoru $A(x-x_0)+B(y-y_0)+C(z-z_0)=0$: potrzebny jest punkt płaszczyzny $(x_0,y_0,z_0)$ i jej wektor normalny $[A,B,C]$ (strzałka prostopadła do płaszczyzny).`;
  const finalStep = (n, P) => { const raw = thr(n, P), nn = planeNorm(raw); const same = raw.every((x, i) => x === nn[i]); return T`Wymnażamy nawiasy: $${expandTex(n, P)}$, porządkujemy: $${planeTex(raw)}$${same ? '' : T`, dzielimy przez wspólny czynnik (i ewentualnie przez $-1$): $${planeTex(nn)}$`}.`; };

  /* ===== zad 7 — płaszczyzna przez P równoległa do π1 ===== */
  function parItem(P, p1) {
    const n = p1.slice(0, 3);
    return mk({ gk: 'ppar', q: T`Napisz równanie płaszczyzny $\pi$ przechodzącej przez punkt $${pt('P', P)}$ równoległej do płaszczyzny $${planeTex(p1, '\\pi_1')}$.`, tex: pl(thr(n, P)),
      wrong: [[pl(p1), 'To $\\pi_1$ — trzeba jeszcze, żeby płaszczyzna przechodziła przez $P$.'], [pl(wD(n, P)), 'Uważaj na znaki w nawiasach: $A(x-x_0)$, więc dla $x_0<0$ jest $x+|x_0|$.'], [pl([...n, -V.dot(n, P) + 2]), 'Błąd przy wymnażaniu nawiasów — sprawdź, czy $P$ spełnia równanie.']],
      steps: [PN, T`Punkt mamy ($P$). Płaszczyzny równoległe są „ułożone tak samo”, więc mają ten sam wektor normalny — przepisujemy liczby przy $x,y,z$ z równania $\pi_1$: $\vec n_\pi=${vt(n, '[]')}$.`, T`Wstawiamy punkt $P${vt(P)}$ i $\vec n=${vt(n, '[]')}$ do wzoru: $\ ${pnTex(n, P)}$.`, finalStep(n, P)] });
  }
  /* ===== zad 8 — płaszczyzna przez P prostopadła do π1 i π2 ===== */
  function perpItem(P, p1, p2) {
    const n1 = p1.slice(0, 3), n2 = p2.slice(0, 3), n = V.cross(n1, n2);
    return mk({ gk: 'pperp', q: T`Napisz równanie płaszczyzny $\pi$ przechodzącej przez punkt $${pt('P', P)}$ prostopadłej do płaszczyzn $${planeTex(p1, '\\pi_1')}$ i $${planeTex(p2, '\\pi_2')}$.`, tex: pl(thr(n, P)),
      wrong: [[pl(thr([n[0], -n[1], n[2]], P)), 'Środkowa współrzędna iloczynu wektorowego ma znak minus.'], [pl(thr(V.add(n1, n2), P)), 'Normalna ma być prostopadła do $\\vec n_1$ i $\\vec n_2$ — to iloczyn wektorowy, nie suma.'], [pl(thr(n1, P)), 'Ta płaszczyzna jest równoległa do $\\pi_1$, a ma być prostopadła.'], [pl(wD(n, P)), 'Błąd znaku przy wyrazie wolnym.']],
      steps: [PN, T`Punkt mamy ($P$), brakuje wektora normalnego. Wektory normalne danych płaszczyzn: $\vec n_{\pi_1}=${vt(n1, '[]')}$, $\vec n_{\pi_2}=${vt(n2, '[]')}$. Płaszczyzna prostopadła do $\pi_1$ i $\pi_2$ „zawiera” oba te kierunki, więc jej normalna jest prostopadła do obu — to iloczyn wektorowy. Mnożymy wektorowo $\vec n_{\pi_1}=${vt(n1, '[]')}$ i $\vec n_{\pi_2}=${vt(n2, '[]')}$: $$${detTex(n1, n2, vt(n, '[]'))}$$`, KK.simplify(n, '\\vec n_\\pi').text,
        T`Wstawiamy punkt $P${vt(P)}$ i $\vec n_\pi=${vt(KK.simplify(n).d, '[]')}$ do wzoru: $\ ${pnTex(KK.simplify(n).d, P)}$.`, finalStep(KK.simplify(n).d, P)].filter(Boolean) });
  }
  /* ===== 10.1 — płaszczyzna przez P prostopadła do π1 i równoległa do prostej l ===== */
  function perpParItem(P, p1, ts) {
    const n1 = p1.slice(0, 3), vl = canonDir(ts), sl = KK.simplify(vl, '\\vec v_l'), wl = sl.d, nq = V.cross(n1, wl), sn = KK.simplify(nq, '\\vec n'), n = sn.d;
    const steps = [PN, canonRead(ts, 'l'), T`Wektor normalny $\pi_1$ (liczby przy $x,y,z$): $\vec n_{\pi_1}=${vt(n1, '[]')}$; kierunek prostej $l$ (mianowniki): $\vec v_l=${qvTex(vl)}$.`, sl.text,
      T`$\pi\perp\pi_1$ i $\pi\parallel l$, więc oba wektory „leżą” w $\pi$, a normalna $\pi$ jest prostopadła do obu — to ich iloczyn wektorowy. Mnożymy $\vec n_{\pi_1}=${vt(n1, '[]')}$ i $\vec v_l=${vt(wl, '[]')}$: $$${detTex(n1, wl, vt(nq, '[]'))}$$`, sn.text,
      T`Wstawiamy punkt $P${vt(P)}$ i $\vec n=${vt(n, '[]')}$ do wzoru: $\ ${pnTex(n, P)}$.`, finalStep(n, P)].filter(Boolean);
    return mk({ gk: 'pperpl', q: T`Napisz równanie płaszczyzny $\pi$ przechodzącej przez punkt $${pt('P', P)}$, prostopadłej do płaszczyzny $${planeTex(p1, '\\pi_1')}$ i równoległej do prostej $${canonTex(ts, 'l')}$.`, tex: pl(thr(n, P)),
      wrong: [[pl(thr(intDir(crossQ(n1, ts.map(t => t.c))), P)), 'Kierunek prostej: przy zmiennej stoi liczba (np. $3y=\\frac{y}{\\frac13}$) — trzeba ją przenieść do mianownika.'], [pl(thr(n1, P)), 'Ta płaszczyzna jest równoległa do $\\pi_1$, a ma być prostopadła.'], [pl(thr(intDir(vl), P)), 'Ta płaszczyzna jest prostopadła do prostej, a ma być do niej równoległa.'], [pl(thr([n[0], -n[1], n[2]], P)), 'Środkowa współrzędna iloczynu wektorowego ma znak minus.']],
      steps });
  }
  /* ===== 4.1 — płaszczyzna przez P równoległa do wektorów a, b ===== */
  function vecsItem(P, a, b) {
    const n = V.cross(a, b);
    return mk({ gk: 'pvec', q: T`Napisz równanie płaszczyzny $\pi$ przechodzącej przez punkt $${pt('P', P)}$, równoległej do wektorów $\vec a=${vt(a, '[]')}$ i $\vec b=${vt(b, '[]')}$.`, tex: pl(thr(n, P)),
      wrong: [[pl(thr([n[0], -n[1], n[2]], P)), 'Środkowa współrzędna iloczynu wektorowego ma znak minus.'], [pl(thr(V.add(a, b), P)), 'Normalna to iloczyn wektorowy $\\vec a\\times\\vec b$, nie suma.'], [pl(wD(n, P)), 'Błąd znaku przy wyrazie wolnym.'], [pl(thr(a, P)), 'Wektor $\\vec a$ leży w płaszczyźnie — nie jest jej normalną.']],
      steps: [PN, T`Punkt mamy ($P$). Wektory $\vec a$ i $\vec b$ „leżą” w płaszczyźnie, więc normalna jest prostopadła do obu — to ich iloczyn wektorowy. Mnożymy wektorowo $\vec a=${vt(a, '[]')}$ i $\vec b=${vt(b, '[]')}$: $$${detTex(a, b, vt(n, '[]'))}$$`, KK.simplify(n, '\\vec n').text, T`Wstawiamy punkt $P${vt(P)}$ i $\vec n=${vt(KK.simplify(n).d, '[]')}$ do wzoru: $\ ${pnTex(KK.simplify(n).d, P)}$.`, finalStep(KK.simplify(n).d, P)].filter(Boolean) });
  }
  /* ===== 5.1 — płaszczyzna przez A, B, C ===== */
  function threeItem(Ap, Bp, Cp) {
    const ab = V.sub(Bp, Ap), ac = V.sub(Cp, Ap), n = V.cross(ab, ac);
    return mk({ gk: 'p3', q: T`Napisz równanie płaszczyzny $\pi$ przechodzącej przez punkty $${pt('A', Ap)},\ ${pt('B', Bp)},\ ${pt('C', Cp)}$.`, tex: pl(thr(n, Ap)),
      wrong: [[pl(thr([n[0], -n[1], n[2]], Ap)), 'Środkowa współrzędna iloczynu wektorowego ma znak minus.'], [V.zero(V.cross(Bp, Cp)) ? null : pl(thr(V.cross(Bp, Cp), Ap)), 'Wektory w płaszczyźnie to $\\overrightarrow{AB}=B-A$ i $\\overrightarrow{AC}=C-A$, nie same współrzędne.'], [pl(wD(n, Ap)), 'Błąd znaku przy wyrazie wolnym.'], [pl([...n, 0]), 'Zapomniany wyraz wolny — wstaw punkt $A$.']],
      steps: [PN, T`Punkt mamy (np. $A$). Normalną dostaniemy z dwóch wektorów leżących w płaszczyźnie: $\overrightarrow{AB}=${vt(ab, '[]')}$, $\ \overrightarrow{AC}=${vt(ac, '[]')}$ (koniec minus początek).`, T`Normalna jest prostopadła do obu tych wektorów — to ich iloczyn wektorowy. Mnożymy wektorowo $\overrightarrow{AB}=${vt(ab, '[]')}$ i $\overrightarrow{AC}=${vt(ac, '[]')}$: $$${detTex(ab, ac, vt(n, '[]'))}$$`, KK.simplify(n, '\\vec n').text, T`Wstawiamy punkt $A${vt(Ap)}$ i $\vec n=${vt(KK.simplify(n).d, '[]')}$ do wzoru: $\ ${pnTex(KK.simplify(n).d, Ap)}$.`, finalStep(KK.simplify(n).d, Ap), T`Sprawdzenie: $B$ i $C$ też spełniają to równanie.`].filter(Boolean) });
  }
  /* ===== 11.1 — odległość płaszczyzn równoległych (punkt na jednej, wzór dla drugiej) ===== */
  function distItem(n, m1, D1, m2, D2) {
    const p1 = [...n.map(x => m1 * x), D1], p2 = [...n.map(x => m2 * x), D2], N = V.n2(n);
    const j = [2, 1, 0].find(i => n[i]); const xs = ['x', 'y', 'z'], oth = [0, 1, 2].filter(i => i !== j);
    const z0 = Q(-D2, m2 * n[j]); // punkt na π2: pozostałe współrzędne = 0
    const val = qadd(qmul([m1 * n[j], 1], z0), [D1, 1]), num = [Math.abs(val[0]), val[1]];
    const ans = rsTex(num[0], num[1] * m1 * N, N);
    const ratio = Q(m1, m2);
    return mk({ gk: 'pdist', q: T`Oblicz odległość między płaszczyznami $${planeTex(p1, '\\pi_1')}$ i $${planeTex(p2, '\\pi_2')}$.`, tex: ans,
      wrong: [[rsTex(Math.abs(D1 - D2), m1 * N, N), 'Wzór $\\frac{|D_1-D_2|}{|\\vec n|}$ działa tylko przy identycznych $A,B,C$ — tu są różne. Weź punkt z jednej płaszczyzny.'], [rsTex(num[0], num[1] * m2 * N, N), 'Punkt jest z $\\pi_2$, więc wstawiamy go do równania $\\pi_1$ i dzielimy przez długość $\\vec n_{\\pi_1}$.'], [qt(Q(num[0], num[1] * m1 * m1 * N)), 'W mianowniku jest pierwiastek: $\\sqrt{A^2+B^2+C^2}$.'], [rsTex(Math.abs(D1), m1 * N, N), 'Najpierw trzeba wziąć punkt leżący na drugiej płaszczyźnie.']],
      steps: [T`Sprawdzamy równoległość: $${[0, 1, 2].filter(i => n[i]).map(i => T`\frac{${m1 * n[i]}}{${m2 * n[i]}}`).join('=')}=${qt(ratio)}$ — proporcjonalne, więc $\pi_1\parallel\pi_2$.`,
        T`Punkt na $\pi_2$: wstawiamy $${oth.map(i => xs[i] + '=0').join(',\\ ')}$: $\ ${K.linTex([m2 * n[j]], [xs[j]], D2)}=0\Rightarrow ${xs[j]}=${qt(z0)}$, czyli $P${KK.qvTex(oth.length === 2 ? [0, 1, 2].map(i => (i === j ? z0 : [0, 1])) : [], '()')}$.`,
        T`Odległość $P$ od $\pi_1$: $\ d=\dfrac{|${m1 * n[j]}\cdot${par(qt(z0))}${D1 >= 0 ? '+' : ''}${D1}|}{\sqrt{${p1.slice(0, 3).map(x => par(String(x)) + '^2').join('+')}}}=\dfrac{${qt(num)}}{${K.sqrtTex(m1 * m1 * N)}}=${ans}$.`] });
  }

  const rP = () => V.rnd(4, false);
  const okv = v => !V.zero(v) && v.filter(x => !x).length <= 1;
  const rn = () => retry(() => { const n = V.rnd(4); return okv(n) && K.gcdA(n) === 1 ? n : null; });
  const gen = {
    ppar: () => retry(() => { const n = rn(), P = rP(), p1 = [...n, R.int(-12, 12)]; return V.dot(n, P) + p1[3] ? parItem(P, p1) : null; }),
    pperp: () => retry(() => { const n1 = rn(), n2 = rn(); const n = V.cross(n1, n2); if (!okv(n) || n.some(x => Math.abs(x) > 15)) return null; return perpItem(rP(), [...n1, R.int(-9, 9)], [...n2, R.int(-9, 9)]); }),
    pperpl: () => retry(() => { const n1 = rn(), ts = rndTerms(true); const nq = crossQ(n1, canonDir(ts)); if (nq.every(x => !x[0])) return null; const n = intDir(nq); if (n.some(x => Math.abs(x) > 20)) return null; return perpParItem(rP(), [...n1, R.int(-12, 12)], ts); }),
    pvec: () => retry(() => { const a = V.rnd(4), b = V.rnd(4); if (!okv(a) || !okv(b) || V.par(a, b)) return null; return vecsItem(rP(), a, b); }),
    p3: () => retry(() => { const Ap = rP(), ab = V.rnd(3), ac = V.rnd(4); if (V.par(ab, ac) || V.zero(ab)) return null; return threeItem(Ap, V.add(Ap, ab), V.add(Ap, ac)); }),
    pdist: () => retry(() => { const n = rn(), m1 = R.pick([1, 2, 3]), m2 = R.pick([1, 2, 3, -1, -2]); if (m1 === m2) return null; const D1 = R.int(-9, 9), D2 = R.int(-9, 9); if (D1 * m2 === D2 * m1) return null; if (!n[2] && !n[1] && !n[0]) return null; return distItem(n, m1, D1, m2, D2); }),
  };

  Object.assign(A.IDEAS, {
    '2.1': T`Równoległa — ta sama normalna co $\pi_1$. Wstawiamy ją i punkt $P$ do $A(x-x_0)+B(y-y_0)+C(z-z_0)=0$ i upraszczamy.`,
    '2.2': T`Normalna prostopadła do obu normalnych: $\vec n_{\pi_1}\times\vec n_{\pi_2}$. Potem wzór z punktem $P$.`,
    '2.3': T`W płaszczyźnie leżą: wektor $\vec n_{\pi_1}$ (bo $\pi\perp\pi_1$) i kierunek prostej $\vec v_l$ (bo $\pi\parallel l$). Normalna: $\vec n_{\pi_1}\times\vec v_l$, potem wzór z punktem $P$.`,
    '2.4': T`Normalna: $\vec a\times\vec b$. Potem wzór z punktem $P$.`,
    '2.5': T`Dwa wektory z jednego punktu: $\overrightarrow{AB}$, $\overrightarrow{AC}$. Normalna: ich iloczyn wektorowy. Potem wzór z punktem $A$.`,
    '2.6': T`Sprawdzamy proporcje współczynników (równoległość). Bierzemy punkt na jednej płaszczyźnie (dwie współrzędne $=0$) i liczymy jego odległość od drugiej wzorem $\frac{|Ax_0+By_0+Cz_0+D|}{\sqrt{A^2+B^2+C^2}}$.`,
  });

  const T101 = [{ p: 0, a: 1, c: 1 }, { p: 0, a: 3, c: 1 }, { p: -1, a: 1, c: 1 }];
  A.addTasks({
    num: 2, id: 'p2', subject: 'alg', title: 'Lista 2', name: 'Płaszczyzny', hue: 'l2',
    blurb: 'Równanie płaszczyzny z punktu i wektora normalnego: równoległe, prostopadłe, przez trzy punkty, odległość płaszczyzn.',
    tasks: [
      { id: '2.1', no: 'z7', name: 'Płaszczyzna równoległa przez punkt', statement: '', wzIds: ['basics', 'plane', 'planepar'], gen: gen.ppar, items: [Object.assign(parItem([-1, 4, 1], [1, -1, 6, -12]), { label: 'zad 7' })] },
      { id: '2.2', no: 'z8', name: 'Płaszczyzna prostopadła do dwóch płaszczyzn', statement: '', wzIds: ['basics', 'planeperp', 'cross', 'plane'], gen: gen.pperp, items: [Object.assign(perpItem([2, 3, -6], [1, 1, 1, -5], [1, -1, 0, 2]), { label: 'zad 8' })] },
      { id: '2.3', no: '10.1', name: 'Płaszczyzna ⊥ do płaszczyzny i ∥ do prostej', statement: '', wzIds: ['basics', 'plperpl', 'canon', 'cross', 'plane'], gen: gen.pperpl, items: [Object.assign(perpParItem([2, 0, 1], [3, -1, -1, -10], T101), { label: '10.1' })] },
      { id: '2.4', no: '4.1', name: 'Płaszczyzna równoległa do dwóch wektorów', statement: '', wzIds: ['basics', 'planevecs', 'cross', 'plane'], gen: gen.pvec, items: [Object.assign(vecsItem([0, 1, 0], [-1, 3, 0], [3, 1, -5]), { label: '4.1' })] },
      { id: '2.5', no: '5.1', name: 'Płaszczyzna przez trzy punkty', statement: '', wzIds: ['basics', 'plane3', 'cross', 'plane'], gen: gen.p3, items: [Object.assign(threeItem([1, 0, 1], [1, 1, 1], [-3, -5, -5]), { label: '5.1' })] },
      { id: '2.6', no: '11.1', name: 'Odległość płaszczyzn równoległych', statement: '', wzIds: ['basics', 'pdist2', 'kratio'], gen: gen.pdist, items: [Object.assign(distItem([2, -1, 2], 3, 5, 2, -3), { label: '11.1' })] },
    ],
  });
})();
