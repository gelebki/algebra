/* Algebra liniowa I — Lista 6: wyznaczniki, pola i objętości, permutacje */
(function () {
  'use strict';
  const A = AQ, R = A.R, T = String.raw, L = A.LIN, Z = A.Z, Cx = A.C;
  const C = (a, b = 0) => Cx.C(a, b), S = L.S;
  const rint = (a, b) => R.int(a, b);
  const zt = z => Z.tex(z[0], z[1]), zp = z => Z.ptex(z[0], z[1]);
  const gz = v => (Array.isArray(v) ? v : [v, 0]);
  const det2 = (M, texOf = zt) => { const [[a, b], [c, d]] = M.map(r => r.map(gz)); const ad = Z.mul(a, d), bc = Z.mul(b, c), r = Z.sub(ad, bc);
    return { d: r, steps: [T`Wyznacznik stopnia $2$: iloczyn na przekątnej minus iloczyn na antyprzekątnej: $\left|\begin{array}{cc}a&b\\c&d\end{array}\right|=ad-bc$.`,
      T`$${zp(a)}\cdot${zp(d)}-${zp(b)}\cdot${zp(c)}=${zt(ad)}-${zp(bc)}=${zt(r)}$. <b>Wynik: $${zt(r)}$</b>`] }; };
  const dt = M => L.detTex(M.map(r => r.map(v => (Array.isArray(v) ? zt(v) : String(v)))));
  const numItem = (label, ans, sol, gk, extra = {}) => Object.assign({ label, gk, fields: [{ label: '\\det', ans: typeof ans === 'number' ? C(ans) : ans }], sol }, extra);

  /* ---------- 6.1 ---------- */
  const e1 = T`\varepsilon`;
  const items61 = [
    numItem('1.1', C(0, 4), det2([[[1, 1], -1], [[0, 2], [1, 1]]]).steps, 'd2'),
    numItem('1.2', 0, [T`$\log_a b\cdot\log_b a-1\cdot1$.`, T`Ze wzoru na zmianę podstawy $\log_b a=\frac{1}{\log_a b}$, więc $\log_a b\cdot\log_b a=1$.`, T`<b>Wynik: $1-1=0$</b>`], 'd2'),
    Object.assign(numItem('1.3', 1, [T`$\sin\alpha\cdot\sin\alpha-(-\cos\alpha)\cdot\cos\alpha=\sin^2\alpha+\cos^2\alpha$.`, T`<b>Wynik: $1$</b> (jedynka trygonometryczna).`], 'd2'), { keys: ['alpha', 'sin', 'cos'] }),
    { label: '1.4', gk: 'dzp', fields: [{ label: '\\det', kind: 'mod', mod: 5, ans: '3' }], sol: [T`$1\cdot4-2\cdot3=4-6=-2$.`, T`W $\mathbb{Z}_5$: $-2\equiv 3\pmod 5$. <b>Wynik: $3$</b>`] },
    { label: '1.5', gk: 'd3', keys: ['alpha', 'beta', 'gamma', 'sin', 'cos'], fields: [{ label: '\\det', vars: ['alpha', 'beta', 'gamma'], ans: 'sin(alpha-beta)+sin(beta-gamma)+sin(gamma-alpha)' }],
      sol: [T`Sarrus: z plusem $\sin\alpha\cos\beta+\cos\alpha\sin\gamma+\sin\beta\cos\gamma$, z minusem $\cos\beta\sin\gamma+\sin\alpha\cos\gamma+\cos\alpha\sin\beta$.`,
        T`Grupujemy w pary według wzoru $\sin x\cos y-\cos x\sin y=\sin(x-y)$: $(\sin\alpha\cos\beta-\cos\alpha\sin\beta)+(\sin\beta\cos\gamma-\cos\beta\sin\gamma)+(\sin\gamma\cos\alpha-\cos\gamma\sin\alpha)$.`,
        T`<b>Wynik: $\sin(\alpha-\beta)+\sin(\beta-\gamma)+\sin(\gamma-\alpha)$</b>`] },
    { label: '1.6', gk: 'd3', keys: ['alpha', 'beta', 'gamma', 'sin', 'cos'], fields: [{ label: '\\det', vars: ['alpha', 'beta', 'gamma'], ans: '2sin(alpha-beta)sin(beta-gamma)sin(alpha-gamma)' }],
      sol: [T`Kolumny mają postać $(\cos(x-y),\cos(x+y),\sin(x+y))$. Operacje: $w_1\leftarrow w_1+w_2$ daje $2\cos x\cos y$; potem $w_2\leftarrow w_2-\frac12w_1$ daje $-\sin x\sin y$.`,
        T`Wyciągamy $2$ z $w_1$ i $-1$ z $w_2$: $\det=-2\left|\begin{array}{ccc}\cos\alpha\cos\beta&\cos\beta\cos\gamma&\cos\gamma\cos\alpha\\\sin\alpha\sin\beta&\sin\beta\sin\gamma&\sin\gamma\sin\alpha\\\sin(\alpha+\beta)&\sin(\beta+\gamma)&\sin(\gamma+\alpha)\end{array}\right|$.`,
        T`Rozwijamy względem trzeciego wiersza; dopełnienia: $\cos\gamma\sin\gamma\sin(\alpha-\beta)$, $\cos\alpha\sin\alpha\sin(\beta-\gamma)$, $\cos\beta\sin\beta\sin(\gamma-\alpha)$.`,
        T`Ze wzorów $\sin(x+y)\sin(x-y)=\sin^2x-\sin^2y$ i $\sin x\cos x=\frac12\sin2x$ wyznacznik w nawiasie to $\frac14\left[\sin(2\alpha-2\gamma)+\sin(2\gamma-2\beta)+\sin(2\beta-2\alpha)\right]$.`,
        T`Dla $X+Y+Z=0$: $\sin2X+\sin2Y+\sin2Z=-4\sin X\sin Y\sin Z$. Tu $X=\alpha-\gamma$, $Y=\gamma-\beta$, $Z=\beta-\alpha$.`,
        T`<b>Wynik: $2\sin(\alpha-\beta)\sin(\beta-\gamma)\sin(\alpha-\gamma)$</b>`] },
    numItem('1.7', -2, L.sarrus([[[1, 0], [0, 0], [1, 1]], [[0, 0], [1, 0], [0, 1]], [[1, -1], [0, -1], [1, 0]]]).steps, 'd3'),
    numItem('1.8', -3, [T`Sarrus, korzystając z $\varepsilon^3=1$ i $1+\varepsilon+\varepsilon^2=0$ (pierwiastki trzeciego stopnia z jedynki).`,
      T`Z plusem: $1\cdot1\cdot1+1\cdot\varepsilon^2\cdot\varepsilon^2+\varepsilon\cdot1\cdot\varepsilon=1+\varepsilon^4+\varepsilon^2=1+\varepsilon+\varepsilon^2=0$.`,
      T`Z minusem: $\varepsilon\cdot1\cdot\varepsilon^2+1\cdot\varepsilon^2\cdot\varepsilon+1\cdot1\cdot1=1+1+1=3$.`, T`<b>Wynik: $0-3=-3$</b>`], 'd3'),
    { label: '1.9', gk: 'd3', keys: ['a', 'b'], fields: [{ label: '\\det', vars: ['a', 'b'], ans: '-2(a^3+b^3)' }],
      sol: [T`Z plusem: $a(a+b)b+b\cdot a(a+b)+(a+b)\cdot b\cdot a=3ab(a+b)$.`, T`Z minusem: $(a+b)^3+a^3+b^3$.`,
        T`$(a+b)^3=a^3+b^3+3ab(a+b)$, więc $\det=3ab(a+b)-(a^3+b^3+3ab(a+b))-a^3-b^3$.`, T`<b>Wynik: $-2(a^3+b^3)$</b>`] },
    numItem('1.10', C(0, 3 * Math.sqrt(3)), [T`Tu $\varepsilon=\cos\frac{4\pi}{3}+i\sin\frac{4\pi}{3}$, też $\varepsilon^3=1$.`,
      T`Z plusem: $1\cdot\varepsilon\cdot\varepsilon+1\cdot\varepsilon^2\cdot1+1\cdot1\cdot\varepsilon^2=3\varepsilon^2$. Z minusem: $1\cdot\varepsilon\cdot1+1\cdot\varepsilon^2\cdot\varepsilon^2+1\cdot1\cdot\varepsilon=3\varepsilon$ (bo $\varepsilon^4=\varepsilon$).`,
      T`$\det=3(\varepsilon^2-\varepsilon)$, a $\varepsilon=-\frac12-\frac{\sqrt3}{2}i$, $\varepsilon^2=-\frac12+\frac{\sqrt3}{2}i$, więc $\varepsilon^2-\varepsilon=i\sqrt3$.`, T`<b>Wynik: $3i\sqrt3$</b>`], 'd3'),
    { label: '1.11', gk: 'dzp', fields: [{ label: '\\det', kind: 'mod', mod: 7, ans: '3' }], sol: L.sarrus([[1, 2, 3], [2, 6, 1], [3, 5, 6]].map(r => r.map(gz))).steps.slice(0, 3).concat([T`$\det=59-(108+5+24)$… liczymy w liczbach całkowitych: $\det=${L.det([[1, 2, 3], [2, 6, 1], [3, 5, 6]])}$, a $${L.det([[1, 2, 3], [2, 6, 1], [3, 5, 6]])}\equiv 3\pmod 7$.`.replace(/\$\\det=59-\(108\+5\+24\)\$… liczymy w liczbach całkowitych: /, ''), T`<b>Wynik w $\mathbb{Z}_7$: $3$</b>`]) },
    numItem('1.12', 0, [T`Tu $\varepsilon=-\frac12+\frac{\sqrt3}{2}i$, czyli $\varepsilon^3=1$.`, T`Z plusem: $1\cdot1\cdot1+\varepsilon\cdot\varepsilon\cdot\varepsilon+\varepsilon^2\cdot\varepsilon^2\cdot\varepsilon^2=1+1+1=3$.`,
      T`Z minusem: $\varepsilon^2\cdot1\cdot\varepsilon+1\cdot\varepsilon\cdot\varepsilon^2+\varepsilon\cdot\varepsilon^2\cdot1=3$.`, T`<b>Wynik: $3-3=0$</b>`], 'd3'),
  ];
  function genDet(gk) {
    if (gk === 'd2') { const M = [[Z.rnd(3, false), Z.rnd(3, false)], [Z.rnd(3, false), Z.rnd(3, false)]]; const r = det2(M); return { gk, q: T`Oblicz wyznacznik $$${dt(M)}$$`, fields: [{ label: '\\det', ans: C(...r.d) }], steps: r.steps }; }
    if (gk === 'dzp') { const p = R.pick([5, 7, 11]), n = R.pick([2, 3]), M = [...Array(n)].map(() => [...Array(n)].map(() => rint(0, p - 1))), d = L.det(M), dm = ((d % p) + p) % p;
      return { gk, q: T`Oblicz w ciele $\mathbb{Z}_{${p}}$ wyznacznik $$${dt(M)}$$`, fields: [{ label: '\\det', kind: 'mod', mod: p, ans: String(dm) }], steps: [...(n === 2 ? det2(M).steps.slice(0, 1) : L.sarrus(M.map(r => r.map(gz))).steps.slice(0, 3)), T`W liczbach całkowitych $\det=${d}$; reszta z dzielenia przez $${p}$: <b>$${dm}$</b>.`] }; }
    const cx = Math.random() < 0.4, M = [...Array(3)].map(() => [...Array(3)].map(() => (cx ? Z.rnd(2, false) : [rint(-4, 5), 0]))), r = L.sarrus(M);
    return { gk, q: T`Oblicz metodą Sarrusa $$${dt(M)}$$`, fields: [{ label: '\\det', ans: C(...r.d) }], steps: r.steps };
  }

  /* ---------- 6.2–6.4 ---------- */
  const V2 = [[[2, 3], [2, 1]], [[-1, 6], [5, 1]], [[3, 5], [3, 8]], [[2, -5], [-3, -7]], [[5, 1], [-3, 2]], [[-2, 1], [1, -7]]];
  const vt = v => '[' + v.join(',') + ']';
  function areaItem(label, u, v) {
    const d = u[0] * v[1] - u[1] * v[0];
    return { label, gk: 'area', qKeep: !label, q: T`Oblicz pole równoległoboku rozpiętego na wektorach $\vec u=${vt(u)}$, $\vec v=${vt(v)}$.`, fields: [{ label: 'P', ans: C(Math.abs(d)) }],
      sol: [T`Pole równoległoboku rozpiętego na $\vec u$, $\vec v$ to wartość bezwzględna wyznacznika z ich współrzędnych: $P=\left|\det\left[\begin{array}{cc}u_1&u_2\\v_1&v_2\end{array}\right]\right|$.`,
        T`$\left|\begin{array}{cc}${u[0]}&${u[1]}\\${v[0]}&${v[1]}\end{array}\right|=${u[0]}\cdot${v[1] < 0 ? '(' + v[1] + ')' : v[1]}-${u[1] < 0 ? '(' + u[1] + ')' : u[1]}\cdot${v[0] < 0 ? '(' + v[0] + ')' : v[0]}=${d}$.`, T`<b>$P=|${d}|=${Math.abs(d)}$</b>`] };
  }
  const P3 = [[[4, 1], [-6, 5], [-3, -6], [-1, -2]], [[2, 2], [-6, 6], [-7, -6], [-4, -1]], [[0, 0], [-4, 1], [-5, -2], [-3, -5], [1, -6]], [[3, 1], [-2, 4], [-5, -1], [-1, -6], [4, -1]], [[8, 2], [-6, 6], [-6, -2], [2, 2], [2, -4]], [[1, 8], [-5, 1], [-3, -4], [-2, 2], [6, -2]]];
  const LET = 'ABCDE';
  const pt = p => '(' + p.join(',') + ')';
  function polyItem(label, Pp) {
    const A0 = Pp[0], tri = [], dets = [];
    for (let k = 1; k + 1 < Pp.length; k++) { const u = [Pp[k][0] - A0[0], Pp[k][1] - A0[1]], v = [Pp[k + 1][0] - A0[0], Pp[k + 1][1] - A0[1]], d = u[0] * v[1] - u[1] * v[0]; dets.push(d); tri.push(T`\triangle A${LET[k]}${LET[k + 1]}:\ \overrightarrow{A${LET[k]}}=${vt(u)},\ \overrightarrow{A${LET[k + 1]}}=${vt(v)},\ \det=${d}`); }
    const s = dets.reduce((a, b) => a + b, 0), P = Math.abs(s) / 2;
    return { label, gk: 'poly', qKeep: !label, q: T`Oblicz pole wielokąta o wierzchołkach ${Pp.map((p, i) => T`$${LET[i]}=${pt(p)}$`).join(', ')}.`, fields: [{ label: 'P', ans: C(P) }],
      sol: [T`Dzielimy wielokąt przekątnymi z wierzchołka $A$ na trójkąty. Pole trójkąta to połowa wartości bezwzględnej wyznacznika z wektorów jego boków; dla wierzchołków w kolejności obiegu bierzemy wyznaczniki ze znakiem i sumujemy.`,
        T`$${tri.join(',\\\\ ')}$`.replace(/\$(.*)\$/s, '$$$$\\begin{array}{l}$1\\end{array}$$$$'),
        T`Suma wyznaczników: $${dets.map((d, i) => (i && d >= 0 ? '+' : '') + d).join('')}=${s}$, więc $P=\frac{|${s}|}{2}$.`, T`<b>$P=${A.niceReal(P)}$</b>`] };
  }
  const V3 = [[[1, 2, 3], [2, 1, -3], [3, 1, 2]], [[3, 2, 5], [-1, 2, 3], [5, 1, 4]], [[0, 2, 2], [2, 0, -2], [2, 2, 0]], [[1, 4, 7], [2, -5, 8], [3, 6, 9]], [[0, 5, 8], [-3, 2, 0], [-5, 0, 11]], [[4, 0, 6], [5, -2, 3], [-1, 3, -1]]];
  function volItem(label, W) {
    const r = L.sarrus(W.map(row => row.map(gz))), d = r.d[0];
    return { label, gk: 'vol', qKeep: !label, q: T`Oblicz objętość równoległościanu rozpiętego na wektorach $\vec u=${vt(W[0])}$, $\vec v=${vt(W[1])}$, $\vec w=${vt(W[2])}$.`, fields: [{ label: 'V', ans: C(Math.abs(d)) }],
      sol: [T`Objętość równoległościanu to wartość bezwzględna wyznacznika z trzech wektorów (wiersze): $$V=\left|${L.detTex(W)}\right|$$`, ...r.steps.slice(1, 4).map(s => s.replace(/<b>.*<\/b>/, '')), T`<b>$V=|${d}|=${Math.abs(d)}$</b>${d === 0 ? ' — wektory leżą w jednej płaszczyźnie.' : ''}`] };
  }
  const genArea = () => { let u, v; do { u = [rint(-6, 6), rint(-6, 6)]; v = [rint(-6, 6), rint(-6, 6)]; } while (u[0] * v[1] === u[1] * v[0]); const it = areaItem('', u, v); it.steps = it.sol; return it; };
  const genVol = () => { const W = [...Array(3)].map(() => [rint(-3, 5), rint(-3, 5), rint(-3, 5)]); const it = volItem('', W); it.steps = it.sol; return it; };
  const genPoly = () => { for (;;) { const n = R.pick([4, 5]), cx = rint(-1, 1), cy = rint(-1, 1); const angs = [...Array(n)].map((_, k) => (k + Math.random() * 0.6) * 2 * Math.PI / n); const Pp = angs.map(a => { const r = rint(3, 7); return [Math.round(cx + r * Math.cos(a)), Math.round(cy + r * Math.sin(a))]; }); if (new Set(Pp.map(String)).size < n) continue; const it = polyItem('', Pp); if (it.fields[0].ans.re <= 0) continue; it.steps = it.sol; return it; } };

  /* ---------- 6.7–6.11 permutacje ---------- */
  const P7 = [[1, 3, 5, 7, 9, 2, 4, 6, 8], [9, 8, 7, 6, 5, 4, 3, 2, 1], [2, 5, 8, 1, 4, 7, 3, 6, 9], [7, 5, 4, 6, 1, 2, 3, 9, 8], [8, 6, 4, 2, 9, 7, 5, 3, 1], [3, 4, 9, 1, 7, 2, 5, 8, 6]];
  const invItem = (label, p) => ({ label, gk: 'inv', qKeep: !label, q: T`Wyznacz liczbę inwersji permutacji $${L.permTex(p)}$.`, fields: [{ label: '\\text{inwersje}', ans: C(L.inv(p)), restrict: ['int'] }], sol: L.invSteps(p) });
  const genInv = () => { const p = R.shuffle([1, 2, 3, 4, 5, 6, 7, 8, 9].slice(0, R.pick([6, 7, 8, 9]))); const it = invItem('', p); it.steps = it.sol; return it; };
  const P8 = [[[7, 4, 3, 'i', 'k', 8, 5, 2], 1], [['i', 3, 4, 7, 'k', 2, 6, 5], 0], [[6, 3, 4, 'i', 7, 'k', 2, 1], 1], [[5, 'i', 1, 8, 'k', 7, 2, 4], 0], [[7, 3, 'i', 2, 5, 8, 'k', 1], 1], [[3, 'i', 8, 2, 'k', 5, 4, 7], 0]];
  function parItem(label, p, odd) {
    const miss = [1, 2, 3, 4, 5, 6, 7, 8].filter(v => !p.includes(v)), opt = [[miss[0], miss[1]], [miss[1], miss[0]]].map(([i, k]) => ({ i, k, q: p.map(t => (t === 'i' ? i : t === 'k' ? k : t)) }));
    const good = opt.find(o => L.inv(o.q) % 2 === odd), bad = opt.find(o => o !== good);
    const show = p.map(t => (t === 'i' ? 'i' : t === 'k' ? 'k' : t));
    return { label, gk: 'par', qKeep: !label, q: T`Dobierz $i$ oraz $k$ tak, aby permutacja $${L.permTex(show)}$ była ${odd ? 'nieparzysta' : 'parzysta'}.`, fields: [{ label: 'i', ans: C(good.i), restrict: ['int'] }, { label: 'k', ans: C(good.k), restrict: ['int'] }],
      sol: [T`W dolnym wierszu brakuje liczb $${miss[0]}$ i $${miss[1]}$ — to są $i$ i $k$ w jednej z dwóch kolejności.`,
        T`Dla $i=${bad.i}$, $k=${bad.k}$ permutacja ma $${L.inv(bad.q)}$ inwersji (${L.inv(bad.q) % 2 ? 'nieparzysta' : 'parzysta'}).`,
        T`Zamiana dwóch liczb (transpozycja) zmienia parzystość, więc dla $i=${good.i}$, $k=${good.k}$ jest $${L.inv(good.q)}$ inwersji — ${odd ? 'nieparzysta' : 'parzysta'}. <b>$i=${good.i}$, $k=${good.k}$</b>`] };
  }
  const genPar = () => { const n = 8, q = R.shuffle([1, 2, 3, 4, 5, 6, 7, 8]), a = rint(0, n - 1); let b; do { b = rint(0, n - 1); } while (b === a); const p = q.slice(); p[Math.min(a, b)] = 'i'; p[Math.max(a, b)] = 'k'; const it = parItem('', p, rint(0, 1)); it.steps = it.sol; return it; };
  const T9 = [['9.1', [[1, 'i'], [2, 5], [3, 1], [4, 4], [5, 2], [6, 'k']], 1], ['9.2', [[1, 6], [2, 'i'], [3, 1], [4, 5], [5, 'k'], [6, 3]], -1], ['9.3', [[2, 1], [3, 5], [4, 3], [6, 2], ['i', 4], ['k', 6]], 1],
    ['9.4', [[1, 2], [2, 4], [5, 6], [6, 5], ['i', 3], ['k', 1]], -1], ['9.5', [[1, 3], [3, 6], [4, 2], [6, 5], ['i', 1], ['k', 4]], 1], ['9.6', [[1, 3], [2, 1], [3, 4], [6, 2], ['i', 5], ['k', 6]], -1]];
  const aT = (r, c) => T`a_{${r}${c}}`;
  function signItem(label, terms, want) {
    const rowsVar = terms.some(t => t[0] === 'i'), have = terms.map(t => (rowsVar ? t[0] : t[1])).filter(v => typeof v === 'number'), miss = [1, 2, 3, 4, 5, 6].filter(v => !have.includes(v));
    const tryIK = (i, k) => { const tt = terms.map(([r, c]) => [r === 'i' ? i : r === 'k' ? k : r, c === 'i' ? i : c === 'k' ? k : c]).sort((x, y) => x[0] - y[0]); const p = tt.map(x => x[1]); return { p, s: L.inv(p) % 2 ? -1 : 1, tt }; };
    const o1 = tryIK(miss[0], miss[1]), o2 = tryIK(miss[1], miss[0]), good = o1.s === want ? [miss[0], miss[1], o1] : [miss[1], miss[0], o2];
    return { label, gk: 'sign', qKeep: !label, q: T`Dobierz $i$ oraz $k$ tak, aby w wyznaczniku stopnia szóstego iloczyn $${terms.map(([r, c]) => aT(r, c)).join('')}$ występował ze znakiem ${want > 0 ? 'plus' : 'minus'}.`,
      fields: [{ label: 'i', ans: C(good[0]), restrict: ['int'] }, { label: 'k', ans: C(good[1]), restrict: ['int'] }],
      sol: [T`Każdy składnik wyznacznika zawiera dokładnie jeden element z każdego wiersza i każdej kolumny. Brakuje ${rowsVar ? 'wierszy' : 'kolumn'} $${miss.join('$ i $')}$ — to są $i$ i $k$.`,
        T`Porządkujemy czynniki według numerów wierszy: dla $i=${good[0]}$, $k=${good[1]}$ dostajemy $${good[2].tt.map(([r, c]) => aT(r, c)).join('')}$; numery kolumn tworzą permutację $(${good[2].p.join(',')})$.`,
        T`Ma ona $${L.inv(good[2].p)}$ inwersji, więc znak to $(-1)^{${L.inv(good[2].p)}}=${good[2].s > 0 ? '+1' : '-1'}$. <b>$i=${good[0]}$, $k=${good[1]}$</b> (przy odwrotnym przypisaniu znak byłby przeciwny).`] };
  }
  const genSign = () => { const q = R.shuffle([1, 2, 3, 4, 5, 6]); const terms = q.map((c, r) => [r + 1, c]); const a = rint(0, 5); let b; do { b = rint(0, 5); } while (b === a); const useRow = Math.random() < 0.4; [a, b].forEach((x, j) => { if (useRow) terms[x][0] = j ? 'k' : 'i'; else terms[x][1] = j ? 'k' : 'i'; }); const it = signItem('', R.shuffle(terms), R.pick([1, -1])); it.steps = it.sol; return it; };
  const term4 = p => p.map((c, r) => aT(r + 1, c)).join('');
  const all4 = [[1, 3, 2, 4], [1, 3, 4, 2], [2, 3, 1, 4], [2, 3, 4, 1], [4, 3, 1, 2], [4, 3, 2, 1]];
  const all5 = [[1, 3, 2, 5, 4], [1, 3, 5, 2, 4], [2, 3, 1, 5, 4], [2, 3, 5, 1, 4], [5, 3, 1, 2, 4], [5, 3, 2, 1, 4]];
  const ch10 = (label, all, want, desc) => ({ label, gk: 'sign', qKeep: true, type: 'choice', q: T`Zaznacz wszystkie składniki ${desc}.`, choice: { multi: true, opts: all.map(p => '$' + term4(p) + '$'), correct: all.map((p, i) => ((L.inv(p) % 2 ? -1 : 1) === want ? i : -1)).filter(i => i >= 0) },
    sol: [T`Składnik to $\pm a_{1\sigma(1)}a_{2\sigma(2)}\cdots$ dla permutacji $\sigma$; jego znak to $(-1)^{\text{liczba inwersji }\sigma}$.`, ...all.map(p => T`$(${p.join(',')})$: ${L.inv(p)} inwersji — znak ${L.inv(p) % 2 ? 'minus' : 'plus'}.`), T`<b>Ze znakiem ${want > 0 ? 'plus' : 'minus'}: $${all.filter(p => (L.inv(p) % 2 ? -1 : 1) === want).map(term4).join(',\\ ')}$</b>`] });
  const opts11 = [[2, 3, 6], [2, 6, 3], [3, 2, 6], [3, 6, 2], [6, 2, 3], [6, 3, 2]];
  const sgn11 = ([i, j, k]) => { const t1 = [[1, 5], [4, 7], [5, 3], [7, 4], [i, 1], [j, 6], [k, 2]].sort((x, y) => x[0] - y[0]), t2 = [[1, j], [2, 4], [3, 1], [4, 7], [5, 5], [6, i], [7, k]]; return [L.inv(t1.map(x => x[1])), L.inv(t2.map(x => x[1]))]; };

  /* ---------- dowody ---------- */
  const ord = (label, q, steps, extra, gk) => ({ label, type: 'order', gk, qKeep: true, q, order: { steps, extra } });

  A.addList({
    num: 6, id: 'l6', title: 'Lista 6', name: 'Wyznaczniki i permutacje', hue: 'l6', pdf: 'pdf/AL-lista6.pdf',
    blurb: 'Wyznaczniki stopnia 2 i 3 (Sarrus), pola i objętości, inwersje i znaki składników wyznacznika.',
    tasks: [
      { id: '6.1', name: 'Wyznaczniki stopnia 2 i 3', statement: S(T`Obliczyć następujące wyznaczniki (wyznaczniki stopnia trzeciego obliczyć metodą Sarrusa):`, [
        ['1.1', T`$\left|\begin{array}{cc}1+i&-1\\2i&1+i\end{array}\right|$`], ['1.2', T`$\left|\begin{array}{cc}log_a b&1\\1&log_b a\end{array}\right|$`], ['1.3', T`$\left|\begin{array}{cc}sin\,\alpha&-cos\,\alpha\\cos\,\alpha&sin\,\alpha\end{array}\right|$`], ['1.4', T`$\left|\begin{array}{cc}1&2\\3&4\end{array}\right|$ w ciele $\mathbb{Z}_5$`],
        ['1.5', T`$\left|\begin{array}{ccc}sin\,\alpha&cos\,\alpha&1\\sin\,\beta&cos\,\beta&1\\sin\,\gamma&cos\,\gamma&1\end{array}\right|$`], ['1.6', T`$\left|\begin{array}{ccc}\cos(\alpha-\beta)&\cos(\beta-\gamma)&\cos(\gamma-\alpha)\\\cos(\alpha+\beta)&\cos(\beta+\gamma)&\cos(\gamma+\alpha)\\\sin(\alpha+\beta)&\sin(\beta+\gamma)&\sin(\gamma+\alpha)\end{array}\right|$`],
        ['1.7', T`$\left|\begin{array}{ccc}1&0&1+i\\0&1&i\\1-i&-i&1\end{array}\right|$`], ['1.8', T`$\left|\begin{array}{ccc}1&1&\varepsilon\\1&1&\varepsilon^2\\\varepsilon^2&\varepsilon&1\end{array}\right|$ gdzie $\varepsilon=cos\frac{2\pi}{3}+i\cdot sin\frac{2\pi}{3}$`],
        ['1.9', T`$\left|\begin{array}{ccc}a&b&a+b\\b&a+b&a\\a+b&a&b\end{array}\right|$`], ['1.10', T`$\left|\begin{array}{ccc}1&1&1\\1&\varepsilon&\varepsilon^2\\1&\varepsilon^2&\varepsilon\end{array}\right|$ gdzie $\varepsilon=cos\frac{4\pi}{3}+i\cdot sin\frac{4\pi}{3}$`],
        ['1.11', T`$\left|\begin{array}{ccc}1&2&3\\2&6&1\\3&5&6\end{array}\right|$ w ciele $\mathbb{Z}_7$`], ['1.12', T`$\left|\begin{array}{ccc}1&\varepsilon&\varepsilon^2\\\varepsilon^2&1&\varepsilon\\\varepsilon&\varepsilon^2&1\end{array}\right|$ gdzie $\varepsilon=\frac{-1}{2}+\frac{\sqrt{3}}{2}\cdot i$.`]]),
        wzory: [T`$\left|\begin{array}{cc}a&b\\c&d\end{array}\right|=ad-bc$.`, T`Sarrus: dopisujemy dwie pierwsze kolumny; trzy przekątne „w dół” z plusem, trzy „w górę” z minusem.`, T`$\varepsilon^3=1$, $1+\varepsilon+\varepsilon^2=0$ dla $\varepsilon=\cos\frac{2\pi}3+i\sin\frac{2\pi}3$.`],
        gen: genDet, items: items61 },
      { id: '6.2', name: 'Pole równoległoboku', statement: S(T`Obliczyć pole równoległoboku rozpiętego na wektorach`, V2.map(([u, v], i) => ['2.' + (i + 1), T`$\vec{u}=${vt(u)},\quad\vec{v}=${vt(v)}$${i === 5 ? '.' : ''}`])),
        wzory: [T`$P=\left|\det\left[\begin{array}{cc}u_1&u_2\\v_1&v_2\end{array}\right]\right|$.`], gen: genArea, items: V2.map(([u, v], i) => Object.assign(areaItem('2.' + (i + 1), u, v), { qKeep: false })) },
      { id: '6.3', name: 'Pole wielokąta', statement: S(T`Obliczyć pole wielokąta o wierzchołkach w punktach`, P3.map((Pp, i) => ['3.' + (i + 1), Pp.map((p, j) => T`$${LET[j]}=${pt(p)}$`).join(',\\ ') + (i === 5 ? '.' : '')]), '', 1),
        wzory: [T`Pole trójkąta $ABC$: $\frac12\left|\det\left[\overrightarrow{AB};\overrightarrow{AC}\right]\right|$.`, T`Wielokąt dzielimy przekątnymi z jednego wierzchołka; wyznaczniki ze znakiem sumujemy.`], gen: genPoly, items: P3.map((Pp, i) => Object.assign(polyItem('3.' + (i + 1), Pp), { qKeep: false })) },
      { id: '6.4', name: 'Objętość równoległościanu', statement: S(T`Obliczyć objętość równoległościanu rozpiętego na wektorach`, V3.map((W, i) => ['4.' + (i + 1), T`$\vec{u}=${vt(W[0])},\quad\vec{v}=${vt(W[1])},\quad\vec{w}=${vt(W[2])}$${i === 5 ? '.' : ''}`]), '', 1),
        wzory: [T`$V=|\det[\vec u;\vec v;\vec w]|$.`, T`$V=0$ — wektory leżą w jednej płaszczyźnie.`], gen: genVol, items: V3.map((W, i) => Object.assign(volItem('4.' + (i + 1), W), { qKeep: false })) },
      { id: '6.5', name: 'Wyznacznik z pierwiastków', statement: T`Wiedząc, że $a$, $b$ oraz $c$ są pierwiastkami równania $x^3+2x+1=0$ obliczyć wyznacznik $$\left|\begin{array}{ccc}a&b&c\\b&c&a\\c&a&b\end{array}\right|.$$`,
        wzory: [T`Wzory Viète’a dla $x^3+px+q$: $a+b+c=0$.`, T`$a^3+b^3+c^3-3abc=(a+b+c)(a^2+b^2+c^2-ab-bc-ca)$.`], gen: genDet,
        items: [numItem('6.5', 0, [T`Sarrus: $\det=abc+bca+cab-(c^3+a^3+b^3)=-(a^3+b^3+c^3-3abc)$.`, T`$a^3+b^3+c^3-3abc=(a+b+c)(a^2+b^2+c^2-ab-bc-ca)$.`, T`Ze wzorów Viète’a: suma pierwiastków $x^3+0\cdot x^2+2x+1$ to $a+b+c=-\frac{0}{1}=0$.`, T`<b>Wynik: $0$</b>`], 'd3')] },
      { id: '6.6', name: 'Równanie w Z₅', statement: T`W ciele $\mathbb{Z}_5$ rozwiązać równanie $$\left|\begin{array}{ccc}1&2&2\\1&x+4&4\\1&2&x+3\end{array}\right|=0.$$`,
        wzory: [T`Sarrus, potem rozwiązujemy równanie kwadratowe w $\mathbb{Z}_5$ (np. sprawdzając $x=0,1,2,3,4$).`], gen: genDet,
        items: [{ label: '6.6', gk: 'dzp', fields: [{ label: 'x', kind: 'set', ans: () => [C(3), C(4)] }], keys: [';'],
          sol: [T`Odejmujemy pierwszy wiersz od drugiego i trzeciego: $\left|\begin{array}{ccc}1&2&2\\0&x+2&2\\0&0&x+1\end{array}\right|=(x+2)(x+1)$.`, T`W $\mathbb{Z}_5$ iloczyn jest zerem, gdy któryś czynnik jest zerem: $x+2=0\Rightarrow x=3$, $x+1=0\Rightarrow x=4$.`, T`<b>$x\in\{3,4\}$</b>`] }] },
      { id: '6.7', name: 'Inwersje', statement: S(T`Określić liczbę inwersji w następujących permutacjach:`, [...P7.map((p, i) => ['7.' + (i + 1), '$' + L.permTex(p) + '$']),
        ['7.7', T`$\left(\begin{array}{cccccc}1&2&3&\ldots&n-1&n\\n&n-1&n-2&\ldots&2&1\end{array}\right)$`], ['7.8', T`$\left(\begin{array}{ccccccccccc}1&2&3&\ldots&n&n+1&n+2&n+3&\ldots&2n&2n+1\\2&4&6&\ldots&2n&1&3&5&\ldots&2n-1&2n+1\end{array}\right)$.`]], '', 1),
        wzory: [T`Inwersja: para $i<j$ z $\sigma(i)>\sigma(j)$.`, T`Liczymy dla każdej liczby, ile mniejszych stoi na prawo od niej.`, T`$1+2+\ldots+m=\frac{m(m+1)}{2}$.`], gen: genInv,
        items: [...P7.map((p, i) => Object.assign(invItem('7.' + (i + 1), p), { qKeep: false })),
          { label: '7.7', gk: 'inv', keys: ['n'], fields: [{ label: '\\text{inwersje}', vars: ['n'], ans: 'n(n-1)/2' }], sol: [T`Każda para liczb stoi w odwrotnej kolejności — każda para to inwersja.`, T`Liczba par z $n$ elementów: $\binom n2$. <b>$\frac{n(n-1)}{2}$</b>`] },
          { label: '7.8', gk: 'inv', keys: ['n'], fields: [{ label: '\\text{inwersje}', vars: ['n'], ans: 'n(n+1)/2' }], mcCorrect: T`\frac{n(n+1)}{2}`, mc: [{ tex: T`\frac{n(n-1)}{2}`, why: 'Liczba $2n$ ma $n$ mniejszych nieparzystych za sobą, nie $n-1$.' }, { tex: T`n^2`, why: 'Liczba $2k$ tworzy inwersje tylko z $k$ mniejszymi nieparzystymi, a nie z wszystkimi.' }, { tex: T`\frac{(2n+1)2n}{2}`, why: 'To liczba wszystkich par — a w inwersji większa liczba musi stać przed mniejszą.' }], sol: [T`Liczby parzyste tworzą rosnący ciąg, nieparzyste też — inwersje są tylko między parzystą a dalszą nieparzystą.`, T`Liczba $2k$ jest większa od nieparzystych $1,3,\ldots,2k-1$, które stoją za nią: $k$ inwersji. $2n+1$ stoi na końcu i nie tworzy inwersji.`, T`Razem $1+2+\ldots+n$. <b>$\frac{n(n+1)}{2}$</b>`] }] },
      { id: '6.8', name: 'Parzystość permutacji', statement: S(T`Dobrać współczynniki $i$ oraz $k$ tak, aby permutacja`, P8.map(([p, odd], j) => ['8.' + (j + 1), '$' + L.permTex(p.map(t => (t === 'i' ? 'i' : t === 'k' ? 'k' : t))) + T`$ była ${odd ? 'nieparzysta' : 'parzysta'}.`]), '', 1),
        wzory: [T`Parzystość = parzystość liczby inwersji.`, T`Zamiana miejscami dwóch liczb zmienia parzystość permutacji.`], gen: genPar, items: P8.map(([p, odd], j) => Object.assign(parItem('8.' + (j + 1), p, odd), { qKeep: false })) },
      { id: '6.9', name: 'Znak składnika', statement: S(T`Dobrać współczynniki $i$ oraz $k$ tak, aby w wyznaczniku stopnia szóstego następujący iloczyn występował`, T9.map(([l, t, w]) => [l, T`$${t.map(([r, c]) => aT(r, c)).join('')}$ ze znakiem ${w > 0 ? 'plus' : 'minus'}.`])),
        wzory: [T`Składnik $a_{1\sigma(1)}\cdots a_{n\sigma(n)}$ ma znak $(-1)^{\text{inw}(\sigma)}$.`, T`Najpierw porządkujemy czynniki według numerów wierszy.`], gen: genSign, items: T9.map(([l, t, w]) => Object.assign(signItem(l, t, w), { qKeep: false })) },
      { id: '6.10', name: 'Składniki z danym czynnikiem', statement: S(T`Wyznaczyć wszystkie składniki występujące ze znakiem`, [['10.1', T`plus w wyznaczniku stopnia czwartego i zawierające czynnik $a_{23}$.`], ['10.2', T`minus w wyznaczniku stopnia piątego i zawierające czynnik $a_{23}a_{54}$.`]], '', 1),
        wzory: [T`Składniki z $a_{23}$: permutacje z $\sigma(2)=3$ — jest ich $(n-1)!$, połowa parzystych.`], gen: genSign,
        items: [ch10('10.1', all4, 1, T`wyznacznika stopnia czwartego, które zawierają $a_{23}$ i występują ze znakiem plus`), ch10('10.2', all5, -1, T`wyznacznika stopnia piątego, które zawierają $a_{23}a_{54}$ i występują ze znakiem minus`)] },
      { id: '6.11', name: 'Dwa iloczyny naraz', statement: T`Wyznaczyć wszystkie współczynniki $i$, $j$ oraz $k$ dla których w wyznaczniku stopnia siódmego iloczyn $a_{15}a_{47}a_{53}a_{74}a_{i1}a_{j6}a_{k2}$ występuje ze znakiem plus i jednocześnie iloczyn $a_{1j}a_{24}a_{31}a_{47}a_{55}a_{6i}a_{7k}$ występuje ze znakiem minus.`,
        wzory: [T`$\{i,j,k\}=\{2,3,6\}$ — brakujące wiersze w pierwszym iloczynie.`, T`Sprawdzamy sześć przypisań; znak to $(-1)^{\text{inw}}$.`], gen: genSign,
        items: [{ label: '6.11', gk: 'sign', type: 'choice', qKeep: true, q: T`Zaznacz wszystkie trójki $(i,j,k)$ spełniające oba warunki.`, choice: { multi: true, opts: opts11.map(o => T`$(i,j,k)=(${o.join(',')})$`), correct: opts11.map((o, n) => { const [a, b] = sgn11(o); return a % 2 === 0 && b % 2 === 1 ? n : -1; }).filter(n => n >= 0) },
          sol: [T`W pierwszym iloczynie są wiersze $1,4,5,7$, więc $\{i,j,k\}=\{2,3,6\}$ (w drugim są kolumny $4,1,7,5$ — brakuje tych samych $2,3,6$).`, ...opts11.map(o => { const [a, b] = sgn11(o); return T`$(${o.join(',')})$: pierwszy iloczyn ${a} inwersji (${a % 2 ? 'minus' : 'plus'}), drugi ${b} (${b % 2 ? 'minus' : 'plus'}).`; }), T`<b>Pasują $(2,6,3)$, $(3,2,6)$ i $(6,3,2)$.</b>`] }] },
      { id: '6.12', name: 'Równości z wyznacznikami', statement: S(T`Dla dowolnej liczby naturalnej $n\geqslant 2$ udowodnić następujące równości:`, [
        ['12.1', T`$\left|\begin{array}{ccccc}a_1&a_2&a_3&a_4&a_5\\b_1&b_2&b_3&b_4&b_5\\c_1&c_2&0&0&0\\d_1&d_2&0&0&0\\e_1&e_2&0&0&0\end{array}\right|=0$`],
        ['12.2', T`$\left|\begin{array}{ccccc}a_{11}&&&&0\\a_{21}&a_{22}&&&\\a_{31}&a_{32}&a_{33}&&\\\cdots&\cdots&\cdots&\cdots&\\a_{n1}&a_{n2}&a_{n3}&\cdots&a_{nn}\end{array}\right|=a_{11}\cdot a_{22}\cdots a_{nn}$`],
        ['12.3', T`$\left|\begin{array}{ccccc}0&&&&b_{1n}\\&&&b_{2,n-1}&b_{2n}\\&&b_{3,n-2}&b_{3,n-1}&b_{3n}\\&\cdots&\cdots&\cdots&\\b_{n1}&\cdots&b_{n,n-2}&b_{n,n-1}&b_{nn}\end{array}\right|=(-1)^{\frac{(n-1)n}{2}}\cdot b_{1n}\cdot b_{2,n-1}\cdots b_{n1}.$`]], '', 1),
        wzory: [T`$\det A=\sum_\sigma(-1)^{\text{inw}\sigma}a_{1\sigma(1)}\cdots a_{n\sigma(n)}$ — składnik niezerowy musi brać z każdego wiersza i kolumny element niezerowy.`],
        gen: genInv,
        items: [
          ord('12.1', T`Ułóż dowód równości 12.1.`, [T`Każdy składnik wyznacznika to iloczyn pięciu elementów, po jednym z każdego wiersza i każdej kolumny.`, T`Wiersze $3,4,5$ mają elementy niezerowe tylko w kolumnach $1$ i $2$.`, T`Trzy różne wiersze musiałyby wziąć elementy z trzech różnych kolumn, a niezerowe są tylko dwie kolumny — więc w każdym składniku jest czynnik $0$.`, T`Wszystkie składniki są zerami, więc wyznacznik jest równy $0$. $\blacksquare$`], [T`Wiersze $1$ i $2$ są równe, więc wyznacznik jest zerem.`], 'inv'),
          ord('12.2', T`Ułóż dowód równości 12.2.`, [T`Składnik $a_{1\sigma(1)}\cdots a_{n\sigma(n)}$ jest niezerowy tylko, gdy $\sigma(i)\leqslant i$ dla każdego $i$ (nad przekątną są zera).`, T`Z $\sigma(1)\leqslant1$ mamy $\sigma(1)=1$; wtedy $\sigma(2)\leqslant2$ i $\sigma(2)\neq1$, więc $\sigma(2)=2$; i tak dalej.`, T`Jedyny możliwie niezerowy składnik to identyczność: $a_{11}a_{22}\cdots a_{nn}$, ze znakiem $+$ (zero inwersji). $\blacksquare$`], [T`Każda permutacja ma parzystą liczbę inwersji.`], 'inv'),
          ord('12.3', T`Ułóż dowód równości 12.3.`, [T`Niezerowe są tylko elementy $b_{ij}$ z $i+j\geqslant n+1$.`, T`Jak w 12.2 (od pierwszego wiersza): $\sigma(1)=n$, $\sigma(2)=n-1$, …, $\sigma(n)=1$ — jedyny niezerowy składnik to $b_{1n}b_{2,n-1}\cdots b_{n1}$.`, T`Permutacja $(n,n-1,\ldots,1)$ ma $\frac{(n-1)n}{2}$ inwersji (każda para jest odwrócona).`, T`Stąd znak $(-1)^{\frac{(n-1)n}{2}}$. $\blacksquare$`], [T`Permutacja odwracająca ma $n$ inwersji.`], 'inv'),
        ] },
      { id: '6.13', name: 'Wyznacznik sprzężenia', statement: T`Niech $A=[a_{ij}]_{ij}$ będzie macierzą kwadratową stopnia $n$ o wyrazach zespolonych. Oznaczmy przez $\overline{A}$ macierz powstałą z macierzy $A$ poprzez zastąpienie każdej liczby $a_{ij}$ liczbą sprzężoną $\overline{a_{ij}}$. Uzasadnić, że $det(\overline{A})=\overline{det(A)}$.`,
        wzory: [T`$\overline{z+w}=\overline z+\overline w$, $\overline{zw}=\overline z\,\overline w$.`], gen: genDet,
        items: [ord('dowód', 'Ułóż uzasadnienie.', [T`Z definicji $\det\overline A=\sum_\sigma(-1)^{\text{inw}\sigma}\,\overline{a_{1\sigma(1)}}\cdots\overline{a_{n\sigma(n)}}$.`, T`Sprzężenie iloczynu to iloczyn sprzężeń: $\overline{a_{1\sigma(1)}}\cdots\overline{a_{n\sigma(n)}}=\overline{a_{1\sigma(1)}\cdots a_{n\sigma(n)}}$; znak $(-1)^{\text{inw}\sigma}$ jest rzeczywisty.`, T`Sprzężenie sumy to suma sprzężeń, więc całość to $\overline{\sum_\sigma(-1)^{\text{inw}\sigma}a_{1\sigma(1)}\cdots a_{n\sigma(n)}}=\overline{\det A}$. $\blacksquare$`], [T`$\overline{z}\cdot z=|z|^2$, więc $\det\overline A=|\det A|$.`], 'd2')] },
      { id: '6.14', name: 'Nie wszystkie ze znakiem plus', statement: T`Uzasadnić, że nie można tak dobrać wyrazów macierzy kwadratowej stopnia trzeciego o wyrazach rzeczywistych, żeby w wyznaczniku wszystkie iloczyny $(-1)^{|I_f|}a_{1f(1)}a_{2f(2)}a_{3f(3)}$ występowały ze znakiem plus.`,
        wzory: [T`Trzy permutacje parzyste i trzy nieparzyste.`, T`Każdy element $a_{ij}$ występuje w dokładnie dwóch składnikach.`], gen: genSign,
        items: [ord('dowód', 'Ułóż uzasadnienie.', [T`Przypuśćmy, że wszystkie sześć składników jest dodatnich. Składniki z permutacji parzystych to $a_{11}a_{22}a_{33}$, $a_{12}a_{23}a_{31}$, $a_{13}a_{21}a_{32}$; z nieparzystych: $-a_{13}a_{22}a_{31}$, $-a_{11}a_{23}a_{32}$, $-a_{12}a_{21}a_{33}$.`,
          T`Iloczyn trzech „parzystych” składników jest dodatni, a iloczyn trzech „nieparzystych” — też dodatni.`,
          T`Ale oba iloczyny zawierają te same czynniki: każde $a_{ij}$ dokładnie raz, czyli $P=\prod a_{ij}$; pierwszy to $P$, drugi to $(-1)^3P=-P$.`,
          T`$P>0$ i $-P>0$ jednocześnie — sprzeczność. $\blacksquare$`], [T`Wyznacznik każdej macierzy $3\times3$ jest zerem.`], 'sign')] },
    ],
  });
  AQ.LIN.autoQ('l6');
})();
