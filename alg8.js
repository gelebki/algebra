/* Algebra liniowa I — Lista 8: działania na macierzach, równania macierzowe, macierz odwrotna, twierdzenie Cauchy’ego */
(function () {
  'use strict';
  const A = AQ, R = A.R, T = String.raw, L = A.LIN, Cx = A.C;
  const C = (a, b = 0) => Cx.C(a, b), S = L.S, rint = (a, b) => R.int(a, b);
  const K = L.CQ, M_ = L.M_, mt = L.mtex, tr = L.mT, add = L.madd, mul = L.mmul, sc = (c, P) => L.msc(K.of(c), P);
  const one = n => [...Array(n)].map((_, i) => [...Array(n)].map((_, j) => K.of(i === j ? 1 : 0)));
  const neg = P => sc(-1, P), sub = (P, Q) => add(P, neg(Q));
  const matF = (X, label = 'X') => ({ label, kind: 'mat', ans: X.map(r => r.map(K.val)), allowBrak: true });
  const dim = P => P.length + '\\times' + P[0].length;
  const solveAX = (Am, Bm, intro) => L.gauss(Am.map((r, i) => r.concat(Bm[i])), K, { raw: true, rhs: Bm[0].length, colName: j => 'k_{' + (j + 1) + '}', intro: intro || T`Równanie $AX=B$ rozwiązujemy eliminacją Gaussa na macierzy $[A\,|\,B]$ (wszystkie kolumny $X$ naraz)` });


  /* ---------- odpowiedzi A–D dla macierzy ---------- */
  const BRAK = T`\text{działanie niewykonalne}`;
  const mtK = (X, Kp) => (Kp ? L.matTex(X, Kp, false).replace(/\\left\[\\begin\{array\}\{r+\}/, '\\begin{bmatrix}').replace(/\\end\{array\}\\right\]/, '\\end{bmatrix}') : mt(X));
  function autoAlts(X, Kp) {
    const KK = Kp || K, out = [], cp = () => X.map(r => r.slice());
    const t = tr(X); if (X.length !== X[0].length || X.some((r, i) => r.some((v, j) => !KK.z(KK.sub(v, X[j][i]))))) out.push([t, 'Zamienione wiersze z kolumnami (wynik transponowany).']);
    { const Y = cp(); let done = false; for (let i = 0; i < Y.length && !done; i++) for (let j = 0; j < Y[0].length && !done; j++) if (!KK.z(Y[i][j])) { Y[i][j] = KK.neg(Y[i][j]); done = true; } if (done) out.push([Y, 'Błąd znaku w jednym z elementów — sprawdź iloczyny ujemnych liczb.']); }
    { const Y = cp(), i = Y.length - 1, j = Y[0].length - 1; Y[i][j] = KK.add(Y[i][j], KK.of(1)); out.push([Y, 'Pomyłka rachunkowa w ostatnim elemencie — przelicz „wiersz razy kolumna”.']); }
    if (X.length > 1) { const Y = cp(); [Y[0], Y[1]] = [Y[1], Y[0]]; if (Y.some((r, i) => r.some((v, j) => !KK.z(KK.sub(v, X[i][j]))))) out.push([Y, 'Zamienione wiersze wyniku.']); }
    return out;
  }
  function matMC(it, X, alts, Kp) {
    const tx = m => (m === 'brak' ? BRAK : mtK(m, Kp)), pre = it.fields && it.fields[0] && it.fields[0].label === 'X' ? 'X=' : '';
    return L.setMC(it, pre + tx(X), alts.map(([m, w]) => [(m === 'brak' ? '' : pre) + tx(m), w]));
  }
  /* ---------- 8.1 ---------- */
  const MS = {
    A: M_([[2, 0, -2], [2, 1, -3]]), B: M_([['i', -1, 5], [0, 0, '4i']]), C: M_([[1, '2i'], [3, 4]]), D: M_([[2], [2]]),
    E: M_([[1, '2i', 1], [2, 1, 2], ['i', 2, '3i']]), F: M_([[3, 1, 1], [2, 1, 2], [1, 2, 3]]), G: M_([[3, '2i'], [1, 0], ['i', 2]]), H: M_([['i'], [-1], [8]]),
  };
  // mini-wyrażenia: lista kroków [nazwa wyniku, opis, funkcja]
  function evalOps(ops) {
    const st = [], env = Object.assign({}, MS);
    for (const [name, kind, a, b, tex] of ops) {
      const P = typeof a === 'string' ? env[a] : a, Q = typeof b === 'string' ? env[b] : b;
      let r;
      if (kind === 'T') { r = tr(P); st.push(T`Transpozycja (wiersze stają się kolumnami): $${tex}=${mt(r)}$.`); }
      else if (kind === 'sc') { r = sc(b, P); st.push(T`Mnożymy każdy element przez $${b}$: $${tex}=${mt(r)}$.`); }
      else if (kind === '+' || kind === '-') {
        if (P.length !== Q.length || P[0].length !== Q[0].length) { st.push(T`Dodawać i odejmować można tylko macierze tego samego wymiaru, a tu mamy $${dim(P)}$ i $${dim(Q)}$. <b>Działanie niewykonalne.</b>`); return { ok: false, steps: st, env }; }
        r = kind === '+' ? add(P, Q) : sub(P, Q); st.push(T`Dodajemy (odejmujemy) element po elemencie: $${tex}=${mt(r)}$.`);
      } else { const m = L.mulSteps(P, Q, tex.split('\\cdot')[0].trim() || 'P', (tex.split('\\cdot')[1] || 'Q').trim()); if (!m.ok) return { ok: false, steps: st.concat(m.steps), env }; r = m.R; st.push(...m.steps); }
      env[name] = r;
    }
    const res = env[ops[ops.length - 1][0]];
    st.push(T`<b>Wynik: $${mt(res)}$</b>`);
    return { ok: true, R: res, steps: st };
  }
  const kindOf = op => op[1];
  const opItem = (label, ops) => {
    const r = evalOps(ops), it = { label, gk: 'mop', fields: [r.ok ? matF(r.R, '\\text{wynik}') : { label: '\\text{wynik}', kind: 'mat', ans: 'brak', allowBrak: true }], sol: r.steps, keys: [';', ','] };
    if (r.ok) return matMC(it, r.R, [...autoAlts(r.R), ['brak', 'Działanie jest wykonalne — wymiary pasują.']]);
    // działanie niewykonalne: „wyniki”, które powstają przy typowych pomyłkach
    const env = r.env || MS, last = ops[ops.length - 1], P = typeof last[2] === 'string' ? (env[last[2]] || null) : last[2], Q = typeof last[3] === 'string' ? (env[last[3]] || null) : last[3];
    const fakes = [];
    const tryF = (f, why) => { try { const m = f(); if (m && m.length && m[0].length) fakes.push([m, why]); } catch (e) {} };
    if (P && Q) {
      if (Q[0].length === P.length) tryF(() => mul(Q, P), 'To iloczyn w odwrotnej kolejności — mnożenie macierzy nie jest przemienne.');
      if (P.length === Q.length) tryF(() => mul(tr(P), Q), 'Przetransponowano pierwszą macierz — w treści jej nie ma.');
      if (P[0].length === Q[0].length) tryF(() => mul(P, tr(Q)), 'Przetransponowano drugą macierz — w treści jej nie ma.');
      if (P.length === Q[0].length && P[0].length === Q.length) tryF(() => add(tr(P), Q), 'Dodano po transpozycji — w treści jej nie ma.');
    }
    if (P && Q && kindOf(last) === '*') { // „iloczyn” z pominięciem brakujących składników
      const m = Math.min(P[0].length, Q.length), Tm = P.map(r => Q[0].map((_, j) => { let acc = K.of(0); for (let k = 0; k < m; k++) acc = K.add(acc, K.mul(r[k], Q[k][j])); return acc; }));
      fakes.push([Tm, 'Liczba kolumn pierwszej macierzy nie równa się liczbie wierszy drugiej — „nadmiarowe” elementy nie mają z czym się pomnożyć, więc iloczyn nie istnieje.']);
      fakes.push([tr(Tm), 'Wymiary się nie zgadzają — takiego iloczynu nie da się policzyć.']);
    }
    if (P && Q && kindOf(last) !== '*') { const r0 = Math.min(P.length, Q.length), c0 = Math.min(P[0].length, Q[0].length); fakes.push([P.slice(0, r0).map((r, i) => r.slice(0, c0).map((v, j) => K.add(v, Q[i][j]))), 'Dodano tylko „pasujące” elementy — macierzy różnych wymiarów nie dodajemy.']); }
    while (fakes.length < 3 && (fakes[0] || P)) fakes.push([sc(fakes.length + 1, fakes[0] ? fakes[0][0] : P), 'Wymiary nie pasują — takiego wyniku nie da się otrzymać.']);
    return matMC(it, 'brak', fakes);
  };
  const O = (lbl, ...ops) => opItem(lbl, ops);
  const items81 = [
    O('1.1', ['b2', 'sc', 'B', 2, T`2\circ B`], ['r', '+', 'A', 'b2', T`A+2\circ B`]),
    O('1.2', ['a2', 'sc', 'A', 2, T`2\circ A`], ['r', '-', 'a2', 'G', T`2\circ A-G`]),
    O('1.3', ['r', '*', 'A', 'B', T`A\cdot B`]), O('1.4', ['r', '*', 'A', 'G', T`A\cdot G`]), O('1.5', ['r', '*', 'G', 'A', T`G\cdot A`]),
    O('1.6', ['bt', 'T', 'B', null, T`B^T`], ['r', '*', 'A', 'bt', T`A\cdot B^T`]),
    O('1.7', ['gt', 'T', 'G', null, T`G^T`], ['s', '+', 'A', 'gt', T`A+G^T`], ['r', '*', 's', 'B', T`(A+G^T)\cdot B`]),
    O('1.8', ['at', 'T', 'A', null, T`A^T`], ['gt', 'T', 'G', null, T`G^T`], ['s', '+', 'B', 'gt', T`B+G^T`], ['r', '*', 'at', 's', T`A^T\cdot (B+G^T)`]),
    O('1.9', ['r', '*', 'A', 'H', T`A\cdot H`]), O('1.10', ['r', '*', 'H', 'A', T`H\cdot A`]), O('1.11', ['r', '*', 'D', 'A', T`D\cdot A`]),
    O('1.12', ['dt', 'T', 'D', null, T`D^T`], ['r', '*', 'dt', 'A', T`D^T\cdot A`]),
    O('1.13', ['ht', 'T', 'H', null, T`H^T`], ['r', '*', 'ht', 'G', T`H^T\cdot G`]),
    O('1.14', ['dt', 'T', 'D', null, T`D^T`], ['p', '*', 'dt', 'A', T`D^T\cdot A`], ['r', '*', 'p', 'H', T`(D^TA)\cdot H`]),
    O('1.15', ['p', '*', 'A', 'H', T`A\cdot H`], ['r', '*', 'p', 'D', T`(AH)\cdot D`]),
    O('1.16', ['r', '*', 'C', 'B', T`C\cdot B`]), O('1.17', ['r', '*', 'C', 'G', T`C\cdot G`]), O('1.18', ['r', '*', 'D', 'H', T`D\cdot H`]), O('1.19', ['r', '*', 'C', 'D', T`C\cdot D`]),
    O('1.20', ['et', 'T', 'E', null, T`E^T`], ['r', '*', 'H', 'et', T`H\cdot E^T`]),
    O('1.21', ['r', '*', 'F', 'F', T`F\cdot F`]), O('1.22', ['r', '+', 'E', 'F', T`E+F`]), O('1.23', ['r', '*', 'F', 'E', T`F\cdot E`]), O('1.24', ['r', '*', 'E', 'F', T`E\cdot F`]),
  ];
  const rm = (r, c, cx) => [...Array(r)].map(() => [...Array(c)].map(() => (cx && Math.random() < 0.3 ? K.of([rint(-2, 2), rint(-2, 2)]) : K.of(rint(-3, 4)))));
  function genOp() {
    const kinds = ['*', '*', '+', 'T*'], k = R.pick(kinds), r = R.pick([1, 2, 3]), c = R.pick([1, 2, 3]), c2 = R.pick([1, 2, 3]), cx = Math.random() < 0.4;
    const P = rm(r, c, cx), Q = k === '+' ? (Math.random() < 0.8 ? rm(r, c, cx) : rm(c, r, cx)) : rm(Math.random() < 0.8 ? c : c2, c2, cx);
    const ops = k === 'T*' ? [['pt', 'T', P, null, T`P^T`], ['r', '*', 'pt', Q, T`P^T\cdot Q`]] : [['r', k, P, Q, k === '+' ? 'P+Q' : T`P\cdot Q`]];
    const it = opItem('', ops);
    return { gk: 'mop', q: T`Dla $P=${mt(P)}$, $Q=${mt(Q)}$ oblicz (o ile to możliwe) $${ops[ops.length - 1][4]}$.`, fields: it.fields, steps: it.sol, keys: it.keys, mc: it.mc, mcCorrect: it.mcCorrect };
  }

  /* ---------- 8.2, 8.3 równania macierzowe ---------- */
  const eqItem = (label, X, steps, extra = []) => matMC({ label, gk: 'meq', fields: [matF(X)], sol: steps.concat([T`<b>$X=${mt(X)}$</b>`]), keys: [';', ','] }, X, [...extra, ...autoAlts(X)]);
  const P1 = M_([[1, 2], ['-i', 0]]), N1 = M_([[-1, 0], ['i', 4]]);
  const X21 = sc([[1, 2], [0, 1]], add(sc(-3, P1), neg(N1)));
  const items82 = [];
  items82.push(eqItem('2.1', X21, [T`Wymnażamy: $3\circ\begin{bmatrix}1&2\\-i&0\end{bmatrix}+3X+\begin{bmatrix}-1&0\\i&4\end{bmatrix}=X$.`, T`Przenosimy $X$ na jedną stronę: $2X=-3\circ\begin{bmatrix}1&2\\-i&0\end{bmatrix}-\begin{bmatrix}-1&0\\i&4\end{bmatrix}=${mt(add(sc(-3, P1), neg(N1)))}$.`, T`Dzielimy przez $2$.`]));
  items82.push({ label: '2.2', gk: 'meq', keys: ['x3', 'x4'], fields: [{ label: 'x_{11}', vars: ['x3'], ans: '(x3+1)/2' }, { label: 'x_{12}', vars: ['x4'], ans: '(x4+2)/2' }],
    qKeep: true, q: T`$\begin{bmatrix}2&-1\\4&-2\end{bmatrix}\cdot X=\begin{bmatrix}1&2\\2&4\end{bmatrix}$. Oznacz $X=\begin{bmatrix}x_{11}&x_{12}\\x_3&x_4\end{bmatrix}$ (drugi wiersz to parametry) i wyznacz pierwszy wiersz.`,
    sol: [T`$\det\begin{bmatrix}2&-1\\4&-2\end{bmatrix}=-4+4=0$ — macierz nieodwracalna, trzeba liczyć z niewiadomymi.`, T`Kolumna po kolumnie: $2x_{11}-x_3=1$ i $4x_{11}-2x_3=2$ — to samo równanie (drugie $=2\cdot$ pierwsze); podobnie $2x_{12}-x_4=2$.`, T`<b>$x_{11}=\frac{x_3+1}{2}$, $x_{12}=\frac{x_4+2}{2}$</b>, $x_3,x_4\in\mathbb R$ dowolne — nieskończenie wiele rozwiązań.`] });
  items82.push(eqItem('2.3', M_([[-2, 0, -2], [0, -8, 0]]), [T`Mnożymy obie strony przez $2$: $2X+2\begin{bmatrix}1&0&0\\0&2&0\end{bmatrix}=X-\begin{bmatrix}0&0&2\\0&4&0\end{bmatrix}$.`, T`$X=-2\begin{bmatrix}1&0&0\\0&2&0\end{bmatrix}-\begin{bmatrix}0&0&2\\0&4&0\end{bmatrix}$.`]));
  items82.push({ label: '2.4', gk: 'meq', keys: ['x5', 'x6'], fields: [{ label: 'x_{11}', vars: ['x5'], ans: '3-x5' }, { label: 'x_{12}', vars: ['x6'], ans: '2-x6' }, { label: 'x_{21}', vars: ['x5'], ans: '4-x5' }, { label: 'x_{22}', vars: ['x6'], ans: '1-x6' }],
    qKeep: true, q: T`$\begin{bmatrix}1&1&2\\0&1&1\end{bmatrix}\cdot X=\begin{bmatrix}7&3\\4&1\end{bmatrix}$. $X$ ma wymiar $3\times2$; trzeci wiersz $(x_5,x_6)$ przyjmij za parametry.`,
    sol: [T`$X$ musi mieć $3$ wiersze (tyle, ile kolumn ma macierz z lewej) i $2$ kolumny. Pierwsza kolumna: $x_{11}+x_{21}+2x_5=7$, $x_{21}+x_5=4$.`, T`Stąd $x_{21}=4-x_5$ i $x_{11}=7-x_{21}-2x_5=3-x_5$. Druga kolumna analogicznie: $x_{22}=1-x_6$, $x_{12}=3-x_{22}-2x_6=2-x_6$.`, T`<b>$X=\begin{bmatrix}3-x_5&2-x_6\\4-x_5&1-x_6\\x_5&x_6\end{bmatrix}$</b> — nieskończenie wiele rozwiązań.`] });
  const B25 = M_([[-1, 1], [3, -4]]), inv25 = L.minvSteps(B25);
  items82.push(eqItem('2.5', mul(M_([[-2, -1], [3, 4]]), inv25.X), [T`Mnożymy obie strony z prawej przez $\begin{bmatrix}-1&1\\3&-4\end{bmatrix}^{-1}$: $X=\begin{bmatrix}-2&-1\\3&4\end{bmatrix}\cdot\begin{bmatrix}-1&1\\3&-4\end{bmatrix}^{-1}$.`, ...inv25.steps.slice(-1), T`Mnożymy: $X=\begin{bmatrix}-2&-1\\3&4\end{bmatrix}${mt(inv25.X)}$.`]));
  items82.push(eqItem('2.6', M_([['-2+2i', '1+3i'], ['3-i', '-1-i']]), [T`Niech $X=\begin{bmatrix}x&y\\z&w\end{bmatrix}$, wtedy $X^T=\begin{bmatrix}x&z\\y&w\end{bmatrix}$ i $X-iX^T=\begin{bmatrix}(1-i)x&y-iz\\z-iy&(1-i)w\end{bmatrix}$.`,
    T`$(1-i)x=4i\Rightarrow x=\frac{4i}{1-i}=-2+2i$; $\ (1-i)w=-2\Rightarrow w=\frac{-2}{1-i}=-1-i$.`, T`$y-iz=0$ i $z-iy=6-2i$: z pierwszego $y=iz$, więc $z-i\cdot iz=2z=6-2i$, $z=3-i$, $y=i(3-i)=1+3i$.`]));
  items82.push(eqItem('2.7', M_([[0, 1], [1, 0]]), [T`Najpierw iloczyn z lewej: $\begin{bmatrix}1&1&0\\0&1&0\end{bmatrix}\cdot\begin{bmatrix}0&1\\2&1\\1&0\end{bmatrix}=\begin{bmatrix}2&2\\2&1\end{bmatrix}$.`, T`Równanie $\begin{bmatrix}2&2\\2&1\end{bmatrix}X=\begin{bmatrix}2&2\\1&2\end{bmatrix}$; wyznacznik $2-4=-2\neq0$, odwrotna $\frac{1}{-2}\begin{bmatrix}1&-2\\-2&2\end{bmatrix}$.`, T`$X=\frac{1}{-2}\begin{bmatrix}1&-2\\-2&2\end{bmatrix}\begin{bmatrix}2&2\\1&2\end{bmatrix}=\frac{1}{-2}\begin{bmatrix}0&-2\\-2&0\end{bmatrix}$.`]));
  items82.push({ label: '2.8', gk: 'meq', keys: ['x2', 'x4'], qKeep: true, q: T`$\begin{bmatrix}3&1\\0&1\end{bmatrix}\cdot X=X\cdot\begin{bmatrix}4&3\\-1&0\end{bmatrix}^T$. Oznacz $X=\begin{bmatrix}x_1&x_2\\x_3&x_4\end{bmatrix}$, przyjmij $x_2,x_4$ za parametry.`,
    fields: [{ label: 'x_1', vars: ['x2', 'x4'], ans: '-3x2-x4' }, { label: 'x_3', vars: ['x4'], ans: '-x4' }],
    sol: [T`$\begin{bmatrix}4&3\\-1&0\end{bmatrix}^T=\begin{bmatrix}4&-1\\3&0\end{bmatrix}$. Lewa strona: $\begin{bmatrix}3x_1+x_3&3x_2+x_4\\x_3&x_4\end{bmatrix}$, prawa: $\begin{bmatrix}4x_1+3x_2&-x_1\\4x_3+3x_4&-x_3\end{bmatrix}$.`,
      T`Porównujemy: $x_4=-x_3$ (prawy dolny), $x_3=4x_3+3x_4$ (zgodne), $3x_2+x_4=-x_1$, $3x_1+x_3=4x_1+3x_2$ (zgodne).`, T`<b>$x_3=-x_4$, $x_1=-3x_2-x_4$</b>, $x_2,x_4$ dowolne — nieskończenie wiele rozwiązań.`] });
  items82.push(eqItem('2.9', M_([[-1, 2], [0, 0]]), [T`$X=\begin{bmatrix}3&1\\2&1\end{bmatrix}^{-1}\begin{bmatrix}3&3\\2&2\end{bmatrix}\begin{bmatrix}1&3\\1&2\end{bmatrix}^{-1}$ (obie macierze mają wyznacznik $1$ i $-1$, więc są odwracalne).`, T`$\begin{bmatrix}3&1\\2&1\end{bmatrix}^{-1}=\begin{bmatrix}1&-1\\-2&3\end{bmatrix}$, $\ \begin{bmatrix}1&3\\1&2\end{bmatrix}^{-1}=\begin{bmatrix}-2&3\\1&-1\end{bmatrix}$.`, T`$\begin{bmatrix}1&-1\\-2&3\end{bmatrix}\begin{bmatrix}3&3\\2&2\end{bmatrix}=\begin{bmatrix}1&1\\0&0\end{bmatrix}$, a potem $\begin{bmatrix}1&1\\0&0\end{bmatrix}\begin{bmatrix}-2&3\\1&-1\end{bmatrix}=\begin{bmatrix}-1&2\\0&0\end{bmatrix}$.`]));
  items82.push({ label: '2.10', gk: 'meq', keys: ['x4'], qKeep: true, q: T`$X=X^T\cdot\begin{bmatrix}1&2\\-2&-3\end{bmatrix}$. Oznacz $X=\begin{bmatrix}x_1&x_2\\x_3&x_4\end{bmatrix}$ i wyraź $x_1,x_2,x_3$ przez parametr $x_4$.`,
    fields: [{ label: 'x_1', vars: ['x4'], ans: 'x4' }, { label: 'x_2', vars: ['x4'], ans: '2x4' }, { label: 'x_3', ans: C(0) }], mcCorrect: T`X=\begin{bmatrix}x_4&2x_4\\0&x_4\end{bmatrix}`, mc: [{ tex: T`X=\begin{bmatrix}x_4&0\\2x_4&x_4\end{bmatrix}`, why: 'Zamienione $x_2$ i $x_3$ — porównaj element w pierwszym wierszu i drugiej kolumnie.' }, { tex: T`X=\begin{bmatrix}0&0\\0&0\end{bmatrix}\text{ (tylko zerowa)}`, why: 'Macierz zerowa spełnia równanie, ale nie jest jedynym rozwiązaniem.' }, { tex: T`X=\begin{bmatrix}x_4&-2x_4\\0&x_4\end{bmatrix}`, why: 'Błąd znaku: z $x_3=x_2-2x_4$ i $x_3=0$ wychodzi $x_2=2x_4$.' }],
    sol: [T`$X^T\cdot\begin{bmatrix}1&2\\-2&-3\end{bmatrix}=\begin{bmatrix}x_1-2x_3&2x_1-3x_3\\x_2-2x_4&2x_2-3x_4\end{bmatrix}$.`, T`Porównujemy z $X$: $x_1=x_1-2x_3\Rightarrow x_3=0$; $x_2=2x_1-3x_3=2x_1$; $x_3=x_2-2x_4\Rightarrow x_2=2x_4$; $x_4=2x_2-3x_4\Rightarrow x_2=2x_4$.`, T`Stąd $x_1=x_4$. <b>$X=\begin{bmatrix}x_4&2x_4\\0&x_4\end{bmatrix}$</b>, $x_4\in\mathbb R$.`] });
  const R211 = mul(M_([[1, -1, 1], [0, 3, 3], [2, 0, 0]]), M_([[2, 1], [-1, -1], [1, 0]])), G211 = solveAX(tr(M_([[2, 0, -1], [0, 1, 1]])), R211, T`Prawa strona to $${mt(R211)}$. Równanie $\begin{bmatrix}2&0\\0&1\\-1&1\end{bmatrix}X=${mt(R211)}$ rozwiązujemy Gaussem na $[A^T|B]$`);
  const F211 = solveAX(tr(M_([[2, 0, -1], [0, 1, 1]])).slice(0, 2), R211.slice(0, 2));
  items82.push(L.setMC({ label: '2.11', gk: 'meq', fields: [{ label: 'X', kind: 'mat', ans: 'brak', allowBrak: true }], sol: G211.steps.concat([T`<b>Równanie nie ma rozwiązania.</b>`]), keys: [';', ','] }, T`\text{brak rozwiązań}`,
    [[T`X=${mt(F211.X)}`, 'To rozwiązanie tylko dwóch pierwszych równań — trzecie wiersze się nie zgadzają.'], [T`X=${mt(tr(F211.X))}`, 'Transpozycja rozwiązania dwóch pierwszych równań — i tak nie spełnia trzeciego.'], [T`X=${mt(R211.slice(0, 2))}`, 'Przepisano prawą stronę bez rozwiązywania równania.']]));
  const R212 = sub(M_([[1, 6], [-6, 11], [9, -3]]), sc(2, M_([[4, -5], [-1, 2], [-4, -1]]))), G212 = solveAX(M_([[2, 0, 3], [0, -1, 2], [4, -5, -1]]), R212, T`Przenosimy: $\begin{bmatrix}2&0&3\\0&-1&2\\4&-5&-1\end{bmatrix}X=${mt(R212)}$. Rozwiązujemy Gaussem na $[A|B]$`);
  items82.push(eqItem('2.12', G212.X, G212.steps));
  const G213 = solveAX(M_([[1, 0, 0, 1], [0, 0, 1, 1], [0, 1, 1, 1], [2, 1, 1, 2]]), M_([[1, 2], [-2, 3], [1, 0], [0, 1]]));
  items82.push(eqItem('2.13', G213.X, G213.steps));
  const two = (it, X, Y) => L.setMC(it, T`X=${mt(X)},\quad Y=${mt(Y)}`, [[T`X=${mt(Y)},\quad Y=${mt(X)}`, 'Zamienione $X$ i $Y$.'], ...autoAlts(X).slice(0, 2).map(([m, w]) => [T`X=${mt(m)},\quad Y=${mt(Y)}`, w])]);
  const items83 = [
    { label: '3.1', gk: 'meq', fields: [matF(M_([[2, 3], [0, 2]]), 'X'), matF(M_([[-1, -2], [0, -1]]), 'Y')], keys: [';', ','], sol: [T`Jak układ dwóch równań z dwiema niewiadomymi: od drugiego odejmujemy pierwsze pomnożone przez $2$: $Y=\begin{bmatrix}1&0\\0&1\end{bmatrix}-2\begin{bmatrix}1&1\\0&1\end{bmatrix}=\begin{bmatrix}-1&-2\\0&-1\end{bmatrix}$.`, T`$X=\begin{bmatrix}1&1\\0&1\end{bmatrix}-Y=\begin{bmatrix}2&3\\0&2\end{bmatrix}$.`, T`<b>$X=\begin{bmatrix}2&3\\0&2\end{bmatrix}$, $Y=\begin{bmatrix}-1&-2\\0&-1\end{bmatrix}$</b>`] },
    { label: '3.2', gk: 'meq', fields: [matF(M_([[0, 0], [1, 1]]), 'X'), matF(M_([[1, 0], [0, 0]]), 'Y')], keys: [';', ','], sol: [T`Z pierwszego: $X=I-\begin{bmatrix}1&-1\\-1&3\end{bmatrix}Y$. Wstawiamy do drugiego: $\begin{bmatrix}3&1\\1&1\end{bmatrix}-\begin{bmatrix}3&1\\1&1\end{bmatrix}\begin{bmatrix}1&-1\\-1&3\end{bmatrix}Y+Y=\begin{bmatrix}2&1\\1&1\end{bmatrix}$.`, T`$\begin{bmatrix}3&1\\1&1\end{bmatrix}\begin{bmatrix}1&-1\\-1&3\end{bmatrix}=\begin{bmatrix}2&0\\0&2\end{bmatrix}$, więc $-2Y+Y=\begin{bmatrix}2&1\\1&1\end{bmatrix}-\begin{bmatrix}3&1\\1&1\end{bmatrix}=\begin{bmatrix}-1&0\\0&0\end{bmatrix}$.`, T`$Y=\begin{bmatrix}1&0\\0&0\end{bmatrix}$, $X=I-\begin{bmatrix}1&-1\\-1&3\end{bmatrix}\begin{bmatrix}1&0\\0&0\end{bmatrix}=\begin{bmatrix}0&0\\1&1\end{bmatrix}$.`, T`<b>$X=\begin{bmatrix}0&0\\1&1\end{bmatrix}$, $Y=\begin{bmatrix}1&0\\0&0\end{bmatrix}$</b>`] },
    { label: '3.3', gk: 'meq', fields: [matF(M_([[1, 0, 1], [0, 2, 0], [1, 0, 1]]), 'X'), matF(M_([[1, 0, -1], [0, 0, 0], [-1, 0, 1]]), 'Y')], keys: [';', ','], sol: [T`Dodajemy równania: $2X=\begin{bmatrix}2&0&2\\0&4&0\\2&0&2\end{bmatrix}$, więc $X=\begin{bmatrix}1&0&1\\0&2&0\\1&0&1\end{bmatrix}$.`, T`Odejmujemy: $2Y=\begin{bmatrix}2&0&-2\\0&0&0\\-2&0&2\end{bmatrix}$, więc $Y=\begin{bmatrix}1&0&-1\\0&0&0\\-1&0&1\end{bmatrix}$.`, T`<b>Gotowe.</b>`] },
  ];
  items83.forEach(it => two(it, it.fields[0].ans.map(r => r.map(z => L.cqs(String(z.re) + '+' + String(z.im) + 'i'))), it.fields[1].ans.map(r => r.map(z => L.cqs(String(z.re) + '+' + String(z.im) + 'i')))));
  function genEq() {
    for (;;) {
      const n = R.pick([2, 2, 3]), Am = rm(n, n, false), d = L.det(Am.map(r => r.map(x => L.fv(x[0])))); if (Math.abs(d) !== 1 && Math.abs(d) !== 2) continue;
      const Xs = rm(n, 2, false), Bm = mul(Am, Xs), left = Math.random() < 0.6;
      const G = left ? solveAX(Am, Bm) : null;
      if (left) return matMC({ gk: 'meq', q: T`Rozwiąż równanie macierzowe $${mt(Am)}\cdot X=${mt(Bm)}$.`, fields: [matF(G.X)], steps: G.steps.concat([T`<b>$X=${mt(G.X)}$</b>`]), keys: [';', ','] }, G.X, autoAlts(G.X));
      const Y = tr(Xs), BB = mul(Y, Am), G2 = solveAX(tr(Am), tr(BB), T`Transponujemy: $X\cdot A=B\iff A^T X^T=B^T$. Rozwiązujemy Gaussem dla $X^T$`);
      return matMC({ gk: 'meq', q: T`Rozwiąż równanie macierzowe $X\cdot${mt(Am)}=${mt(BB)}$.`, fields: [matF(tr(G2.X))], steps: G2.steps.concat([T`Transponujemy z powrotem: <b>$X=${mt(tr(G2.X))}$</b>`]), keys: [';', ','] }, tr(G2.X), autoAlts(tr(G2.X)));
    }
  }

  /* ---------- 8.4 macierz odwrotna ---------- */
  const invItem = (label, M0, p) => {
    const NI = T`\text{macierz nieodwracalna}`;
    if (p) {
      const Kp = L.ZP(p), Mp = M0.map(r => r.map(v => Kp.of(v))), r = L.minvSteps(Mp, Kp);
      const it = { label, gk: 'inv', fields: [r.ok ? { label: 'A^{-1}', kind: 'mat', mod: p, ans: r.X.map(rr => rr.map(v => C(v))) } : { label: 'A^{-1}', kind: 'mat', ans: 'brak', allowBrak: true }], sol: r.steps, keys: [';', ','] };
      if (r.ok) return L.setMC(it, mtK(r.X, Kp), [...autoAlts(r.X, Kp).map(([m, w]) => [mtK(m, Kp), w]), [NI, 'Wyznacznik w $\\mathbb{Z}_{' + p + '}$ jest niezerowy, więc macierz jest odwracalna.']]);
      const adj = Mp.length === 2 ? [[Mp[1][1], Kp.neg(Mp[0][1])], [Kp.neg(Mp[1][0]), Mp[0][0]]] : tr(Mp);
      return L.setMC(it, NI, [[mtK(adj, Kp), 'To macierz dołączona — ale $\\det A\\equiv0$, więc nie da się podzielić przez wyznacznik.'], [mtK(tr(Mp), Kp), 'Transpozycja to nie odwrotność.'], [mtK(Mp, Kp), 'Macierz nie jest swoją odwrotnością.'], [mtK(Mp.map((r, i) => r.map((_, j) => Kp.of(i === j ? 1 : 0))), Kp), 'Macierz jednostkowa nie jest odwrotnością tej macierzy.']]);
    }
    const r = L.minvSteps(M_(M0)), it = { label, gk: 'inv', fields: [r.ok ? matF(r.X, 'A^{-1}') : { label: 'A^{-1}', kind: 'mat', ans: 'brak', allowBrak: true }], sol: r.steps, keys: [';', ','] };
    return r.ok ? matMC(it, r.X, [...autoAlts(r.X), [M_(M0).map(rr => rr.map(v => K.neg(v))), 'Odwrotność to nie macierz z przeciwnymi znakami.']]) : L.setMC(it, NI, [[mt(tr(M_(M0))), 'Transpozycja to nie odwrotność.']]);
  };
  const I84 = [['4.1', [['1+i', 1], [1, '1-i']]], ['4.2', [[1, 2], [2, 4]], 5], ['4.3', [[2, 5, 7], [6, 3, 4], [5, -2, -3]]], ['4.4', [[1, 2, 3], [2, 6, 1], [3, 5, 6]], 7], ['4.5', [[1, 3, -1], [4, -2, -3], [-2, -7, 2]]], ['4.6', [[3, 6, 4], [2, 6, 3], [5, 2, 7]], 11], ['4.7', [[1, 2, 0, 0], [2, 3, 0, 0], [1, -1, 1, 3], [0, 1, 0, 2]]], ['4.8', [[2, 3, 1, 2], [1, 1, 2, 0], [0, 0, 1, -3], [0, 0, 1, -2]]]];
  function genInv() {
    for (;;) {
      const p = Math.random() < 0.3 ? R.pick([5, 7]) : 0, n = R.pick([2, 3, 3]), M0 = [...Array(n)].map(() => [...Array(n)].map(() => (p ? rint(0, p - 1) : rint(-3, 4)))), d = L.det(M0);
      if (p ? d % p === 0 : Math.abs(d) !== 1 && Math.abs(d) !== 2) continue;
      const it = invItem('', M0, p);
      return { gk: 'inv', q: T`Wyznacz macierz odwrotną do $${p ? L.matTex(M0, L.ZP(p), false) : mt(M_(M0))}$${p ? T` w ciele $\mathbb{Z}_{${p}}$` : ''}.`, fields: it.fields, steps: it.sol, keys: it.keys, mc: it.mc, mcCorrect: it.mcCorrect };
    }
  }

  /* ---------- 8.5 odwracalność z parametrem ---------- */
  const P85 = [['5.1', T`\left[\begin{array}{ccc}a-1&0&1\\0&a&0\\a-1&0&a\end{array}\right]`, [0, 1], T`a(a-1)^2`, T`Rozwijamy względem drugiego wiersza: $a\cdot\left|\begin{array}{cc}a-1&1\\a-1&a\end{array}\right|=a\left((a-1)a-(a-1)\right)=a(a-1)^2$.`],
    ['5.2', T`\left[\begin{array}{ccc}a&1&a\\-1&1&1\\-a&1&a\end{array}\right]`, [0, 1], T`2a(a-1)`, T`Dodajemy pierwszy wiersz do trzeciego: $(0,2,2a)$; dalej Sarrus lub rozwinięcie daje $2a(a-1)$.`],
    ['5.3', T`\left[\begin{array}{ccc}1&1&1\\1&a&a^2\\a&a&a^2\end{array}\right]`, [0, 1], T`a(a-1)^2`, T`$w_3-w_2=(a-1,0,0)$; rozwijamy względem tego wiersza: $(a-1)\left|\begin{array}{cc}1&1\\a&a^2\end{array}\right|=(a-1)(a^2-a)=a(a-1)^2$.`],
    ['5.4', T`\left[\begin{array}{ccc}a&1&1\\1&1&a\\1&a&a^2\end{array}\right]`, [1], T`-(a-1)^2`, T`Sarrus: $a^3+a+a-1-a^3-a^2=-a^2+2a-1=-(a-1)^2$.`],
    ['5.5', T`\left[\begin{array}{ccc}2a&4&-a\\3a&1&a\\2a+4&4&a\end{array}\right]`, [0, 1], T`-20a(a-1)`, T`Wyciągamy $a$ z trzeciej kolumny i liczymy Sarrusem: $\det=-20a(a-1)$.`],
    ['5.6', T`\left[\begin{array}{ccc}a+1&1&1\\1&a+1&1\\1&1&a+1\end{array}\right]`, [0, -3], T`a^2(a+3)`, T`Dodajemy wszystkie kolumny do pierwszej: $(a+3)$ w każdym wierszu; wyciągamy i odejmujemy pierwszy wiersz od pozostałych: $(a+3)\cdot a^2$.`]];
  const item85 = ([label, mtx, bad, dett, how]) => ({ label, gk: 'par', keys: [';', 'a'], fields: [{ label: '\\text{nieodwracalna dla } a', kind: 'set', ans: () => bad.map(v => C(v)) }],
    sol: [T`Macierz jest odwracalna $\iff$ jej wyznacznik jest różny od zera.`, how, T`$\det=${dett}=0\iff a\in\{${bad.join(',')}\}$. <b>Odwracalna dla $a\notin\{${bad.join(',')}\}$.</b>`] });
  function genPar() {
    const r1 = rint(-3, 3); let r2; do { r2 = rint(-3, 3); } while (r2 === r1);
    const p = rint(-2, 2), u = -(r1 + r2) - p, qs = p * u - r1 * r2;
    return { gk: 'par', keys: [';', 'a'], q: T`Dla jakich $a$ macierz $\left[\begin{array}{cc}a${p ? (p > 0 ? '+' : '') + p : ''}&${qs}\\1&a${u ? (u > 0 ? '+' : '') + u : ''}\end{array}\right]$ jest odwracalna? Podaj wartości, dla których <b>nie</b> jest.`, fields: [{ label: 'a', kind: 'set', ans: () => [C(r1), C(r2)] }],
      steps: [T`Odwracalna $\iff\det\neq0$.`, T`$\det=(a${p ? (p > 0 ? '+' : '') + p : ''})(a${u ? (u > 0 ? '+' : '') + u : ''})-${qs < 0 ? '(' + qs + ')' : qs}=a^2${(p + u) ? ((p + u) > 0 ? '+' : '') + (p + u) + 'a' : ''}${(p * u - qs) ? ((p * u - qs) > 0 ? '+' : '') + (p * u - qs) : ''}$.`, T`Pierwiastki: $a=${r1}$ i $a=${r2}$. <b>Nieodwracalna dla $a\in\{${Math.min(r1, r2)},${Math.max(r1, r2)}\}$.</b>`] };
  }

  /* ---------- 8.6 równania z macierzą odwrotną ---------- */
  function inv6(label, Am, rhsSteps, Bm, right) {
    const r = L.minvSteps(right ? tr(Am) : Am);
    const X = right ? tr(mul(r.X, tr(Bm))) : mul(r.X, Bm);
    const steps = [...rhsSteps, right ? T`$X\cdot A=B$, więc $X=B\cdot A^{-1}$. Liczymy $A^{-1}$:` : T`$A\cdot X=B$, więc $X=A^{-1}\cdot B$. Liczymy $A^{-1}$:`, ...L.minvSteps(Am).steps.slice(1), right ? T`$X=B\cdot A^{-1}=${mt(Bm)}\cdot${mt(L.minvSteps(Am).X)}$.` : T`$X=A^{-1}\cdot B=${mt(L.minvSteps(Am).X)}\cdot${mt(Bm)}$.`];
    return eqItem(label, right ? mul(Bm, L.minvSteps(Am).X) : X, steps);
  }
  const rhs = (B, txt) => [T`Najpierw obliczamy prawą stronę ${txt}: $B=${mt(B)}$.`];
  const B61 = add(mul(M_([[2, 1], [-1, 0], [0, 5]]), M_([[0, -3], [7, 1]])), sc(3, M_([[-1, 0], [1, -2], [-1, 0]])));
  const B62 = add(tr(M_([[1, 0, 2], [0, 1, -1]])), mul(M_([[1, 2, 3], [2, 3, -1], [3, -1, -2]]), M_([[0, -1], [1, 2], [-2, 0]])));
  const B63 = add(tr(M_([[-4, '2-2i', '-i'], ['-3-3i', '-3-i', '2-2i']])), sc(2, mul(M_([[0, 1, 2], [1, 'i', 0], [0, 0, 'i']]), M_([['i', 0], ['i', 0], [1, '1+i']]))));
  const B64 = sub(mul(M_([[1, '2i', 0], [0, -1, '-5i'], ['1+i', '-3i', 0]]), M_([['1+2i', 0], [0, 2], ['-i', 'i']])), tr(M_([[0, -5, '1+3i'], [0, 0, 0]])));
  const B65 = sub(tr(M_([[1, 0, 1, 0], [0, -1, 0, -2]])), mul(M_([[1, 2, 0], [1, 0, -3], [0, -2, 0], [0, 0, 1]]), M_([[1, 0], [-1, 1], [0, -1]])));
  const B66 = add(tr(M_([[1, 0, -2], [-1, 2, 0]])), sc(2, mul(M_([[0, 1], [-1, -1], [1, 0]]), M_([[3, 0], [1, -3]]))));
  const B67 = sub(mul(M_([[1, -2], [-1, 0], [1, 1]]), M_([[0, -1], [1, 0]])), tr(M_([[-1, 0, 2], [-1, 0, -1]])));
  const B68 = add(mul(M_([[0, 1], [1, 1], [1, 0]]), M_([[2, 0, 2], [2, 4, -2]])), sc(2, tr(M_([[1, 2, 2], [1, 2, 1], [2, 1, 1]]))));
  const items86 = [
    inv6('6.1', M_([[2, 5, 7], [6, 3, 4], [5, -2, -3]]), rhs(B61, T`(iloczyn plus $3\circ$ macierz)`), B61),
    inv6('6.2', M_([[5, 2, 7], [3, 6, 4], [-2, 5, -3]]), rhs(B62, T`(transpozycja plus iloczyn)`), B62),
    inv6('6.3', M_([['i', 0, 1], ['-i', 1, 1], [0, 0, 1]]), rhs(B63, T`(transpozycja plus $2\circ$ iloczyn)`), B63),
    inv6('6.4', M_([[1, '-i', 1], [0, -1, 0], [0, '2i', 'i']]), rhs(B64, T`(iloczyn minus transpozycja)`), B64),
    inv6('6.5', M_([[2, 1, 3, 4], [3, 2, 1, 2], [1, 1, 1, -1], [0, 1, -2, -6]]), rhs(B65, T`(transpozycja minus iloczyn)`), B65),
    inv6('6.6', M_([[2, 1, -1], [3, 1, -2], [1, 0, 1]]), rhs(B66, T`(przenosimy transpozycję na prawo)`), B66),
    inv6('6.7', M_([[2, 1, -1], [3, 1, -1], [1, 0, 1]]), rhs(B67, T`(przenosimy transpozycję na prawo)`), B67),
    inv6('6.8', M_([[1, -3, -1], [-2, 7, 2], [3, 2, -4]]), rhs(B68, T`(przenosimy $2\circ$ transpozycję na prawo)`), B68, true),
  ];

  /* ---------- 8.7–8.9 ---------- */
  const ord = (label, q, steps, extra, gk) => ({ label, type: 'order', gk, qKeep: true, q, order: { steps, extra } });
  function genCirc() {
    const n = R.pick([2, 3, 3]), a = [...Array(n)].map(() => rint(-3, 4)), M0 = a.map((_, i) => a.map((__, j) => a[(i + j) % n])), d = L.det(M0);
    return { gk: 'circ', q: T`Oblicz wyznacznik cykliczny $${L.detTex(M0)}$.`, fields: [{ label: '\\det', ans: C(d) }],
      steps: [n === 2 ? T`$\mathcal D_2=a_1^2-a_2^2=(a_1+a_2)(a_1-a_2)$.` : T`Dla $n=3$: $\mathcal D_3=-(a_1^3+a_2^3+a_3^3-3a_1a_2a_3)=-(a_1+a_2+a_3)(a_1+a_2\varepsilon+a_3\varepsilon^2)(a_1+a_2\varepsilon^2+a_3\varepsilon)$.`, T`Wstawiamy $a=(${a.join(',')})$: <b>$${d}$</b> (to samo da Sarrus).`] };
  }
  const items87 = [
    ord('7.1', T`Ułóż dowód 7.1 (wskazówka: $A=\begin{bmatrix}a_1&-b_1\\b_1&a_1\end{bmatrix}$, $B=\begin{bmatrix}a_2&-b_2\\b_2&a_2\end{bmatrix}$).`, [T`$\det A=a_1^2+b_1^2$, $\det B=a_2^2+b_2^2$.`, T`$AB=\begin{bmatrix}a_1a_2-b_1b_2&-(a_1b_2+b_1a_2)\\a_1b_2+b_1a_2&a_1a_2-b_1b_2\end{bmatrix}$ — macierz tej samej postaci.`, T`$\det(AB)=(a_1a_2-b_1b_2)^2+(a_1b_2+a_2b_1)^2$.`, T`Z twierdzenia Cauchy’ego $\det(AB)=\det A\cdot\det B$, więc $(a_1^2+b_1^2)(a_2^2+b_2^2)$ jest sumą kwadratów dwóch liczb całkowitych. $\blacksquare$`], [T`$\det(A+B)=\det A+\det B$.`], 'circ'),
    ord('7.2', T`Ułóż dowód 7.2 (inna wskazówka: $A=\begin{bmatrix}a_1+b_1i&-c_1-d_1i\\c_1-d_1i&a_1-b_1i\end{bmatrix}$).`, [T`$\det A=(a_1+b_1i)(a_1-b_1i)+(c_1+d_1i)(c_1-d_1i)=a_1^2+b_1^2+c_1^2+d_1^2$; tak samo $\det B$.`, T`Iloczyn $AB$ ma tę samą postać $\begin{bmatrix}z&-w\\\overline w&\overline z\end{bmatrix}$ z $z=a+bi$, $w=c+di$ o całkowitych $a,b,c,d$.`, T`Zatem $\det(AB)=|z|^2+|w|^2=a^2+b^2+c^2+d^2$.`, T`Cauchy: $\det(AB)=\det A\det B$ — iloczyn sum czterech kwadratów jest sumą czterech kwadratów. $\blacksquare$`], [T`$\det A=a_1+b_1+c_1+d_1$.`], 'circ'),
    ord('7.3', T`Ułóż dowód 7.3 (wskazówka: macierze cykliczne $\begin{bmatrix}a&b&c\\c&a&b\\b&c&a\end{bmatrix}$).`, [T`$\det\begin{bmatrix}a&b&c\\c&a&b\\b&c&a\end{bmatrix}=a^3+b^3+c^3-3abc$ (Sarrus).`, T`Iloczyn dwóch takich macierzy jest znowu tej postaci: $\begin{bmatrix}a&b&c\\c&a&b\\b&c&a\end{bmatrix}\begin{bmatrix}a'&b'&c'\\c'&a'&b'\\b'&c'&a'\end{bmatrix}$ ma w każdym wierszu te same liczby przesunięte cyklicznie.`, T`Elementy iloczynu są całkowite, więc $\det(AB)=A^3+B^3+C^3-3ABC$ dla pewnych całkowitych $A,B,C$.`, T`Cauchy: $\det(AB)=\det A\cdot\det B$. $\blacksquare$`], [T`Macierze cykliczne są zawsze odwracalne.`], 'circ'),
  ];

  A.addList({
    num: 8, id: 'l8', title: 'Lista 8', name: 'Działania na macierzach', hue: 'l8', pdf: 'pdf/AL-lista8.pdf',
    blurb: 'Dodawanie, mnożenie i transpozycja macierzy, równania macierzowe, macierz odwrotna, twierdzenie Cauchy’ego.',
    tasks: [
      { id: '8.1', name: 'Działania na macierzach', statement: T`Dla danych macierzy $$A=${mt(MS.A)}\quad B=${mt(MS.B)}\quad C=${mt(MS.C)}\quad D=${mt(MS.D)}$$ $$E=${mt(MS.E)}\quad F=${mt(MS.F)}\quad G=${mt(MS.G)}\quad H=${mt(MS.H)}$$ wykonać, o ile jest to możliwe, następujące działania:` +
        S('', [['1.1', T`$A+2\circ B$`], ['1.2', T`$2\circ A-G$`], ['1.3', T`$A\cdot B$`], ['1.4', T`$A\cdot G$`], ['1.5', T`$G\cdot A$`], ['1.6', T`$A\cdot B^T$`], ['1.7', T`$(A+G^T)\cdot B$`], ['1.8', T`$A^T\cdot(B+G^T)$`], ['1.9', T`$A\cdot H$`], ['1.10', T`$H\cdot A$`], ['1.11', T`$D\cdot A$`], ['1.12', T`$D^T\cdot A$`],
          ['1.13', T`$H^T\cdot G$`], ['1.14', T`$D^T\cdot A\cdot H$`], ['1.15', T`$A\cdot H\cdot D$`], ['1.16', T`$C\cdot B$`], ['1.17', T`$C\cdot G$`], ['1.18', T`$D\cdot H$`], ['1.19', T`$C\cdot D$`], ['1.20', T`$H\cdot E^T$`], ['1.21', T`$F^2$`], ['1.22', T`$E+F$`], ['1.23', T`$F\cdot E$`], ['1.24', T`$E\cdot F$`]]),
        wzory: [T`Dodawanie — tylko macierze tego samego wymiaru, element po elemencie.`, T`Iloczyn $P\cdot Q$ istnieje, gdy liczba kolumn $P$ = liczba wierszy $Q$; wymiar $m\times n$ razy $n\times k$ daje $m\times k$.`, T`$c_{ij}=$ $i$-ty wiersz $P$ razy $j$-ta kolumna $Q$. $(P^T)_{ij}=P_{ji}$.`],
        gen: genOp, items: items81 },
      { id: '8.2', name: 'Równania macierzowe', statement: S(T`Rozwiązać następujące równania macierzowe:`, [
        ['2.1', T`$3\circ\left(\begin{bmatrix}1&2\\-i&0\end{bmatrix}+X\right)+\begin{bmatrix}-1&0\\i&4\end{bmatrix}=X$`], ['2.2', T`$\begin{bmatrix}2&-1\\4&-2\end{bmatrix}\cdot X=\begin{bmatrix}1&2\\2&4\end{bmatrix}$`],
        ['2.3', T`$X+\begin{bmatrix}1&0&0\\0&2&0\end{bmatrix}=\frac{1}{2}\circ\left(X-\begin{bmatrix}0&0&2\\0&4&0\end{bmatrix}\right)$`], ['2.4', T`$\begin{bmatrix}1&1&2\\0&1&1\end{bmatrix}\cdot X=\begin{bmatrix}7&3\\4&1\end{bmatrix}$`],
        ['2.5', T`$X\cdot\begin{bmatrix}-1&1\\3&-4\end{bmatrix}=\begin{bmatrix}-2&-1\\3&4\end{bmatrix}$`], ['2.6', T`$X-i\circ X^T=\begin{bmatrix}4i&0\\6-2i&-2\end{bmatrix}$`],
        ['2.7', T`$\begin{bmatrix}1&1&0\\0&1&0\end{bmatrix}\cdot\begin{bmatrix}0&2&1\\1&1&0\end{bmatrix}^T\cdot X=\begin{bmatrix}2&2\\1&2\end{bmatrix}$`], ['2.8', T`$\begin{bmatrix}3&1\\0&1\end{bmatrix}\cdot X=X\cdot\begin{bmatrix}4&3\\-1&0\end{bmatrix}^T$`],
        ['2.9', T`$\begin{bmatrix}3&1\\2&1\end{bmatrix}\cdot X\cdot\begin{bmatrix}1&3\\1&2\end{bmatrix}=\begin{bmatrix}3&3\\2&2\end{bmatrix}$`], ['2.10', T`$X=X^T\cdot\begin{bmatrix}1&2\\-2&-3\end{bmatrix}$`],
        ['2.11', T`$\begin{bmatrix}2&0&-1\\0&1&1\end{bmatrix}^T\cdot X=\begin{bmatrix}1&-1&1\\0&3&3\\2&0&0\end{bmatrix}\cdot\begin{bmatrix}2&1\\-1&-1\\1&0\end{bmatrix}$`], ['2.12', T`$2\circ\begin{bmatrix}4&-5\\-1&2\\-4&-1\end{bmatrix}+\begin{bmatrix}2&0&3\\0&-1&2\\4&-5&-1\end{bmatrix}\cdot X=\begin{bmatrix}1&6\\-6&11\\9&-3\end{bmatrix}$`],
        ['2.13', T`$\begin{bmatrix}1&0&0&1\\0&0&1&1\\0&1&1&1\\2&1&1&2\end{bmatrix}\cdot X=\begin{bmatrix}1&2\\-2&3\\1&0\\0&1\end{bmatrix}$`]], '', 1),
        wzory: [T`$AX=B$: jeśli $\det A\neq0$, to $X=A^{-1}B$; ogólnie — Gauss na $[A\,|\,B]$.`, T`$XA=B$: $X=BA^{-1}$ (kolejność ma znaczenie!).`, T`Wymiar $X$ wynika z wymiarów pozostałych macierzy.`], gen: genEq, items: items82 },
      { id: '8.3', name: 'Układy równań macierzowych', statement: S(T`Rozwiązać następujące układy równań macierzowych:`, [
        ['3.1', T`$\left\{\begin{array}{l}X+Y=\begin{bmatrix}1&1\\0&1\end{bmatrix}\\2\circ X+3\circ Y=\begin{bmatrix}1&0\\0&1\end{bmatrix}\end{array}\right.$`], ['3.2', T`$\left\{\begin{array}{l}X+\begin{bmatrix}1&-1\\-1&3\end{bmatrix}\cdot Y=\begin{bmatrix}1&0\\0&1\end{bmatrix}\\\begin{bmatrix}3&1\\1&1\end{bmatrix}\cdot X+Y=\begin{bmatrix}2&1\\1&1\end{bmatrix}\end{array}\right.$`],
        ['3.3', T`$\left\{\begin{array}{l}X+Y=\begin{bmatrix}2&0&0\\0&2&0\\0&0&2\end{bmatrix}\\X-Y=\begin{bmatrix}0&0&2\\0&2&0\\2&0&0\end{bmatrix}\end{array}\right.$`]], '', 1),
        wzory: [T`Eliminujemy jedną niewiadomą jak w zwykłym układzie, pamiętając, że mnożenie macierzy nie jest przemienne.`], gen: genEq, items: items83 },
      { id: '8.4', name: 'Macierz odwrotna', statement: S(T`Wyznaczyć macierze odwrotne do danych:`, I84.map(([l, M0, p]) => [l, '$' + (p ? L.matTex(M0, L.ZP(p), false) : mt(M_(M0))) + '$' + (p ? T` w ciele $\mathbb{Z}_{${p}}$` : '')])),
        wzory: [T`$[A\,|\,I]\to[I\,|\,A^{-1}]$ operacjami na wierszach.`, T`Dla $2\times2$: $\begin{bmatrix}a&b\\c&d\end{bmatrix}^{-1}=\frac{1}{ad-bc}\begin{bmatrix}d&-b\\-c&a\end{bmatrix}$.`, T`$\det A=0$ (w $\mathbb Z_p$: $\det A\equiv0$) — macierz nieodwracalna.`], gen: genInv,
        items: I84.map(([l, M0, p]) => invItem(l, M0, p)) },
      { id: '8.5', name: 'Odwracalność z parametrem', statement: S(T`Dla jakich wartości parametru $a$ następujące macierze są odwracalne:`, P85.map(([l, m]) => [l, '$' + m + '$'])),
        wzory: [T`Macierz kwadratowa jest odwracalna $\iff\det\neq0$.`], gen: genPar,
        items: P85.map(x => Object.assign(item85(x), { qKeep: true, q: T`$${x[1]}$ Podaj wartości $a$, dla których macierz <b>nie</b> jest odwracalna.` })) },
      { id: '8.6', name: 'Równania z macierzą odwrotną', statement: S(T`Korzystając z macierzy odwrotnej rozwiązać następujące równania macierzowe:`, [
        ['6.1', T`$\begin{bmatrix}2&5&7\\6&3&4\\5&-2&-3\end{bmatrix}\cdot X=\begin{bmatrix}2&1\\-1&0\\0&5\end{bmatrix}\cdot\begin{bmatrix}0&-3\\7&1\end{bmatrix}+3\circ\begin{bmatrix}-1&0\\1&-2\\-1&0\end{bmatrix}$`],
        ['6.2', T`$\begin{bmatrix}5&2&7\\3&6&4\\-2&5&-3\end{bmatrix}\cdot X=\begin{bmatrix}1&0&2\\0&1&-1\end{bmatrix}^T+\begin{bmatrix}1&2&3\\2&3&-1\\3&-1&-2\end{bmatrix}\cdot\begin{bmatrix}0&-1\\1&2\\-2&0\end{bmatrix}$`],
        ['6.3', T`$\begin{bmatrix}i&0&1\\-i&1&1\\0&0&1\end{bmatrix}\cdot X=\begin{bmatrix}-4&2-2i&-i\\-3-3i&-3-i&2-2i\end{bmatrix}^T+2\circ\begin{bmatrix}0&1&2\\1&i&0\\0&0&i\end{bmatrix}\cdot\begin{bmatrix}i&0\\i&0\\1&1+i\end{bmatrix}$`],
        ['6.4', T`$\begin{bmatrix}1&-i&1\\0&-1&0\\0&2i&i\end{bmatrix}\cdot X=\begin{bmatrix}1&2i&0\\0&-1&-5i\\1+i&-3i&0\end{bmatrix}\cdot\begin{bmatrix}1+2i&0\\0&2\\-i&i\end{bmatrix}-\begin{bmatrix}0&-5&1+3i\\0&0&0\end{bmatrix}^T$`],
        ['6.5', T`$\begin{bmatrix}2&1&3&4\\3&2&1&2\\1&1&1&-1\\0&1&-2&-6\end{bmatrix}\cdot X=\begin{bmatrix}1&0&1&0\\0&-1&0&-2\end{bmatrix}^T-\begin{bmatrix}1&2&0\\1&0&-3\\0&-2&0\\0&0&1\end{bmatrix}\cdot\begin{bmatrix}1&0\\-1&1\\0&-1\end{bmatrix}$`],
        ['6.6', T`$\begin{bmatrix}2&1&-1\\3&1&-2\\1&0&1\end{bmatrix}\cdot X-\begin{bmatrix}1&0&-2\\-1&2&0\end{bmatrix}^T=2\circ\begin{bmatrix}0&1\\-1&-1\\1&0\end{bmatrix}\cdot\begin{bmatrix}3&0\\1&-3\end{bmatrix}$`],
        ['6.7', T`$\begin{bmatrix}2&1&-1\\3&1&-1\\1&0&1\end{bmatrix}\cdot X+\begin{bmatrix}-1&0&2\\-1&0&-1\end{bmatrix}^T=\begin{bmatrix}1&-2\\-1&0\\1&1\end{bmatrix}\cdot\begin{bmatrix}0&-1\\1&0\end{bmatrix}$`],
        ['6.8', T`$X\cdot\begin{bmatrix}1&-3&-1\\-2&7&2\\3&2&-4\end{bmatrix}-2\circ\begin{bmatrix}1&2&2\\1&2&1\\2&1&1\end{bmatrix}^T=\begin{bmatrix}0&1\\1&1\\1&0\end{bmatrix}\cdot\begin{bmatrix}2&0&2\\2&4&-2\end{bmatrix}$`]], '', 1),
        wzory: [T`$AX=B\Rightarrow X=A^{-1}B$; $\ XA=B\Rightarrow X=BA^{-1}$.`, T`Najpierw obliczamy całą prawą stronę, potem macierz odwrotną.`], gen: genEq, items: items86 },
      { id: '8.7', name: 'Twierdzenie Cauchy’ego', statement: S(T`Korzystając z twierdzenia Cauchy’ego,`, [['7.1', T`udowodnić, że iloczyn dwóch liczb, z których każda jest sumą kwadratów dwóch liczb całkowitych, jest też sumą kwadratów dwóch liczb całkowitych.`], ['7.2', T`udowodnić, że iloczyn dwóch liczb, z których każda jest sumą kwadratów czterech liczb całkowitych, jest też sumą kwadratów czterech liczb całkowitych.`], ['7.3', T`udowodnić, że iloczyn dwóch liczb, z których każda jest postaci $a^3+b^3+c^3-3abc$, gdzie $a,b,c\in\mathbb{Z}$, jest też tej postaci.`]],
        T`<div class="ltail"><b>Wskazówka do punktu 7.1.</b> Można rozważyć następujące macierze: $$A=\begin{bmatrix}a_1&-b_1\\b_1&a_1\end{bmatrix}\qquad\text{oraz}\qquad B=\begin{bmatrix}a_2&-b_2\\b_2&a_2\end{bmatrix}$$</div><div class="ltail"><b>Wskazówka do punktu 7.2.</b> Można rozważyć następujące macierze: $$A=\begin{bmatrix}a_1&b_1&c_1&d_1\\-b_1&a_1&-d_1&c_1\\-c_1&d_1&a_1&-b_1\\-d_1&-c_1&b_1&a_1\end{bmatrix}\qquad\text{oraz}\qquad B=\begin{bmatrix}a_2&b_2&c_2&d_2\\-b_2&a_2&-d_2&c_2\\-c_2&d_2&a_2&-b_2\\-d_2&-c_2&b_2&a_2\end{bmatrix}$$</div><div class="ltail"><b>Inna wskazówka do punktu 7.2.</b> Można rozważyć następujące macierze: $$A=\begin{bmatrix}a_1+b_1i&-c_1-d_1i\\c_1-d_1i&a_1-b_1i\end{bmatrix}\qquad\text{oraz}\qquad B=\begin{bmatrix}a_2+b_2i&-c_2-d_2i\\c_2-d_2i&a_2-b_2i\end{bmatrix}$$</div><div class="ltail"><b>Wskazówka do punktu 7.3.</b> Można rozważyć następujące macierze: $$A=\begin{bmatrix}a_1&b_1&c_1\\c_1&a_1&b_1\\b_1&c_1&a_1\end{bmatrix}\qquad\text{oraz}\qquad B=\begin{bmatrix}a_2&b_2&c_2\\c_2&a_2&b_2\\b_2&c_2&a_2\end{bmatrix}$$</div>`, 1),
        wzory: [T`Twierdzenie Cauchy’ego: $\det(AB)=\det A\cdot\det B$.`], gen: genCirc, items: items87 },
      { id: '8.8', name: 'Wyznaczniki z Cauchy’ego', statement: S(T`Korzystając z Twierdzenia Cauchy’ego obliczyć następujące wyznaczniki:`, [
        ['8.1', T`$\left|\begin{array}{cccc}\frac{1-{a_1}^n{b_1}^n}{1-a_1b_1}&\frac{1-{a_1}^n{b_2}^n}{1-a_1b_2}&\cdots&\frac{1-{a_1}^n{b_n}^n}{1-a_1b_n}\\\cdots&&&\\\frac{1-{a_n}^n{b_1}^n}{1-a_nb_1}&\frac{1-{a_n}^n{b_2}^n}{1-a_nb_2}&\cdots&\frac{1-{a_n}^n{b_n}^n}{1-a_nb_n}\end{array}\right|$`],
        ['8.2', T`$\left|\begin{array}{cccc}\cos(\alpha_1-\beta_1)&\cos(\alpha_1-\beta_2)&\cdots&\cos(\alpha_1-\beta_n)\\\cdots&&&\\\cos(\alpha_n-\beta_1)&\cos(\alpha_n-\beta_2)&\cdots&\cos(\alpha_n-\beta_n)\end{array}\right|$`]], '', 1),
        wzory: [T`$\frac{1-x^n}{1-x}=1+x+\ldots+x^{n-1}$.`, T`$\cos(\alpha-\beta)=\cos\alpha\cos\beta+\sin\alpha\sin\beta$ — iloczyn macierzy $n\times2$ i $2\times n$.`], gen: genCirc,
        items: [
          { label: '8.1', gk: 'circ', type: 'choice', qKeep: true, q: 'Ile wynosi wyznacznik 8.1?', choice: { multi: false, opts: [T`$\prod_{1\leqslant k<l\leqslant n}(a_l-a_k)(b_l-b_k)$`, T`$\prod_{k<l}(a_l-a_k)$`, T`$0$`, T`$\prod_{k}(1-a_kb_k)$`], correct: [0] },
            sol: [T`$\frac{1-a_i^nb_j^n}{1-a_ib_j}=\sum_{k=0}^{n-1}a_i^kb_j^k$ — element $(i,j)$ to iloczyn $i$-tego wiersza macierzy $V_a=[a_i^k]$ i $j$-tej kolumny macierzy $V_b^T$.`, T`Zatem macierz to $V_a\cdot V_b^T$, gdzie $V_a$, $V_b$ — macierze Vandermonde’a.`, T`Cauchy: $\det=\det V_a\cdot\det V_b^T=\prod_{k<l}(a_l-a_k)\cdot\prod_{k<l}(b_l-b_k)$.`] },
          { label: '8.2', gk: 'circ', type: 'choice', qKeep: true, q: T`Ile wynosi wyznacznik 8.2 dla $n\geqslant3$?`, choice: { multi: false, opts: [T`$0$ (a dla $n=2$: $\sin(\alpha_2-\alpha_1)\sin(\beta_2-\beta_1)$)`, T`$\prod\cos(\alpha_i-\beta_i)$`, T`$1$`, T`$\cos(\sum\alpha_i-\sum\beta_i)$`], correct: [0] },
            sol: [T`$\cos(\alpha_i-\beta_j)=\cos\alpha_i\cos\beta_j+\sin\alpha_i\sin\beta_j$, więc macierz to iloczyn $P\cdot Q$, gdzie $P$ ($n\times2$) ma wiersze $(\cos\alpha_i,\sin\alpha_i)$, a $Q$ ($2\times n$) kolumny $(\cos\beta_j,\sin\beta_j)$.`, T`Dla $n\geqslant3$ dopisujemy do $P$ kolumny zer, a do $Q$ wiersze zer — iloczyn się nie zmienia, a każdy czynnik ma wyznacznik $0$. Cauchy: <b>$\det=0$</b>.`, T`Dla $n=2$: $\det=\det P\cdot\det Q=\sin(\alpha_2-\alpha_1)\sin(\beta_2-\beta_1)$; dla $n=1$: $\cos(\alpha_1-\beta_1)$.`] },
        ] },
      { id: '8.9', name: 'Wyznacznik cykliczny', statement: T`Obliczyć <i>wyznacznik cykliczny</i> stopnia $n\geqslant 2$ $$\mathcal{D}_n=\left|\begin{array}{cccccc}a_1&a_2&a_3&\cdots&a_{n-1}&a_n\\a_2&a_3&a_4&\cdots&a_n&a_1\\a_3&a_4&a_5&\cdots&a_1&a_2\\\cdots&&&&&\\a_n&a_1&a_2&\cdots&a_{n-2}&a_{n-1}\end{array}\right|$$`,
        wzory: [T`$f(x)=a_1+a_2x+\ldots+a_nx^{n-1}$, $\varepsilon_k$ — pierwiastki $n$-tego stopnia z jedynki.`, T`Mnożymy $\mathcal D$ przez macierz Vandermonde’a $[\varepsilon_k^{\,j}]$ i stosujemy Cauchy’ego.`], gen: genCirc,
        items: [{ label: '8.9', gk: 'circ', type: 'choice', qKeep: true, q: T`Ile wynosi $\mathcal D_n$? ($f(x)=a_1+a_2x+\ldots+a_nx^{n-1}$, $\varepsilon_k=\cos\frac{2k\pi}{n}+i\sin\frac{2k\pi}{n}$)`,
          choice: { multi: false, opts: [T`$(-1)^{\frac{(n-1)(n-2)}{2}}\prod_{k=0}^{n-1}f(\varepsilon_k)$`, T`$\prod_{k=0}^{n-1}f(\varepsilon_k)$`, T`$(a_1+\ldots+a_n)^n$`, T`$a_1a_2\cdots a_n$`], correct: [0] },
          sol: [T`Kolumna $(1,\varepsilon,\varepsilon^2,\ldots,\varepsilon^{n-1})$ pomnożona przez $\mathcal D$ daje $f(\varepsilon)\cdot(1,\varepsilon^{-1},\ldots)$ — każdy pierwiastek z jedynki daje „wektor własny”.`, T`Zapisując to dla wszystkich $\varepsilon_k$: $\mathcal D\cdot V=V'\cdot\mathrm{diag}(f(\varepsilon_k))$, gdzie $V$, $V'$ — macierze Vandermonde’a różniące się kolejnością kolumn.`, T`Z twierdzenia Cauchy’ego $\det\mathcal D=\pm\prod_k f(\varepsilon_k)$; znak to znak permutacji odwracającej $n-1$ elementów: $(-1)^{\frac{(n-1)(n-2)}{2}}$.`, T`Np. $\mathcal D_2=a_1^2-a_2^2$, $\mathcal D_3=-(a_1^3+a_2^3+a_3^3-3a_1a_2a_3)$.`] },
          Object.assign(genCirc(), { label: 'przykład', qKeep: true })] },
    ],
  });
  AQ.LIN.autoQ('l8');
})();
