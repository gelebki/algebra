/* Algebra liniowa I — Lista 5: eliminacja Gaussa, układy z parametrem, zadania tekstowe */
(function () {
  'use strict';
  const A = AQ, R = A.R, T = String.raw, L = A.LIN, Cx = A.C;
  const C = (a, b = 0) => Cx.C(a, b);
  const S = (lead, subs, tail, cols) => lead + (subs && subs.length ? `<div class="lsg${cols === 1 ? ' one' : ''}">` + subs.map(([n, t]) => `<span class="lsi"><b>${n}.</b> ${t}</span>`).join('') + '</div>' : '') + (tail || '');
  const note = t => `<div class="lnote">${t}</div>`;
  L.S = S; L.note = note;

  /* ---------- losowe układy (do „Podobnych”) ---------- */
  const rint = (a, b) => R.int(a, b);
  const randRow = n => [...Array(n)].map(() => rint(-4, 4));
  const rank = (M, K = L.QF) => { const G = L.gauss(M.map(r => r.concat([0])), K); return G.status === 'none' ? -1 : M[0].length - (G.free ? G.free.length : 0); };
  function randSys(kind, n, m, K = L.QF) {
    for (let t = 0; t < 500; t++) {
      let Am;
      if (kind === 'one') { Am = [...Array(n)].map(() => randRow(n)); if (K === L.QF) { const d = Math.abs(L.det(Am)); if (!d || d > 6) continue; } else if (L.det(Am) % K.p === 0) continue; }
      else {
        const r = kind === 'inf2' ? n - 2 : n - 1, base = [...Array(r)].map(() => randRow(n));
        Am = base.slice(); while (Am.length < m) { const c = [...Array(r)].map(() => R.pick([-2, -1, 1, 2])); Am.push([...Array(n)].map((_, j) => base.reduce((s, row, k) => s + c[k] * row[j], 0))); }
        if (Am.some(row => row.some(v => Math.abs(v) > 12))) continue;
        Am = R.shuffle(Am);
      }
      if (Am.some(row => row.every(v => v === 0)) || Am.some(row => row.filter(v => v).length < 2)) continue;
      if (K.p) Am = Am.map(row => row.map(v => ((v % K.p) + K.p) % K.p));
      const x = [...Array(n)].map(() => rint(-3, 3));
      let M = Am.map(row => row.concat([row.reduce((s, v, j) => s + v * x[j], 0)]));
      if (K.p) M = M.map(row => row.map(v => ((v % K.p) + K.p) % K.p));
      if (kind === 'none') { const i = rint(0, m - 1); M[i][n] += R.pick([1, 2, 3]); if (K.p) M[i][n] %= K.p; }
      const G = L.gauss(M, K); const want = kind === 'one' ? 'one' : kind === 'none' ? 'none' : 'inf';
      if (G.status !== want) continue;
      if (want === 'inf' && G.sol.some(s => !s.free && [s.cst, ...s.co.map(c => c[1])].some(v => Math.abs(v[1]) > 6))) continue;
      return M;
    }
    return [[1, 1, 2], [1, -1, 0]];
  }
  // podpunkt: układ (zapis układu albo macierzy uzupełnionej) + pola odpowiedzi + kroki Gaussa
  function gaussItem(label, M, opt = {}) {
    const K = opt.K || L.QF, G = L.gauss(M, K), n = M[0].length - 1;
    const disp = opt.matrix ? L.matTex(M.map(r => r.map(v => K.of(v))), K) : L.sysTex(M);
    const gk = opt.gk || (G.status === 'one' ? 'one' : G.status === 'none' ? 'none' : 'inf');
    const it = { label, gk, qKeep: !!opt.q, q: opt.q ? opt.q(disp) : undefined, fields: L.gaussFields(G, n, K), sol: G.steps, keys: G.free ? G.free.map(L.xv) : [],
      qtail: G.status === 'inf' ? L.gaussQ(G.free) : L.gaussQ([], true) };
    if (G.status === 'none') L.setMC(it, L.NONE, L.noneAlts(M, K));
    return it;
  }
  const genGauss = (K, matrix) => gk => {
    const kind = gk === 'none' ? 'none' : gk === 'inf' ? (Math.random() < 0.4 ? 'inf2' : 'inf') : 'one';
    const n = K.p ? 4 : R.pick([3, 3, 4]), m = kind === 'one' ? n : R.pick([3, 4]);
    const M = randSys(kind, n, kind === 'one' ? n : m, K), it = gaussItem('', M, { K, matrix });
    const what = matrix ? 'o macierzy uzupełnionej' : '';
    return { gk, q: T`Rozwiąż metodą eliminacji Gaussa nad ${K.p ? T`ciałem $\mathbb{Z}_{${K.p}}$` : T`$\mathbb{R}$`} układ ${what} $$${matrix ? L.matTex(M.map(r => r.map(v => K.of(v))), K) : L.sysTex(M)}$$ ${it.qtail}`, fields: it.fields, steps: it.sol, keys: it.keys, mc: it.mc, mcCorrect: it.mcCorrect };
  };

  /* ---------- dane z listy ---------- */
  const S51 = [
    ['1.1', [[-9, 6, 7, 10, 3], [-6, 4, 2, 3, 2], [-3, 2, -11, -15, 1]]], ['1.2', [[-9, 10, 3, 7, 7], [-4, 7, 1, 3, 5], [7, 5, -4, -6, 3]]],
    ['1.3', [[12, 9, 3, 10, 13], [4, 3, 1, 2, 3], [8, 6, 2, 5, 7]]], ['1.4', [[-6, 9, 3, 2, 4], [-2, 3, 5, 4, 2], [-4, 6, 4, 3, 3]]],
    ['1.5', [[1, 2, 3, 4, 1], [2, 5, 4, 5, 4], [3, 8, 6, 8, 10], [1, 3, 2, 3, 6]]], ['1.6', [[1, -1, -2, 2, -2], [3, -2, -4, 6, -4], [2, 0, 1, 5, -1], [1, 1, 3, 3, 1]]],
    ['1.7', [[2, 1, -1, 1, 1], [3, -2, 2, -3, 2], [5, 1, -1, 2, -1], [2, -1, 1, -3, 4]]], ['1.8', [[2, -1, 1, -1, 1], [2, -1, 0, -3, 2], [3, 0, -1, 1, -3], [2, 2, -2, 5, -6]]],
    ['1.9', [[1, 1, 0, 0, 0, 1], [1, 1, 1, 0, 0, 4], [0, 1, 1, 1, 0, -3], [0, 0, 1, 1, 1, 2], [0, 0, 0, 1, 1, -1]]],
    ['1.10', [[1, 1, -9, 6, 7, 10, 3], [0, 0, -6, 4, 2, 3, 2], [0, 0, -3, 2, -11, -15, 1]]],
  ];
  const S53 = [
    ['3.1', [[-6, 9, 3, 2, 4], [-2, 3, 5, 4, 2], [-4, 6, 4, 3, 3]]], ['3.2', [[-9, 10, 3, 7, 7], [-4, 7, 1, 3, 5], [7, 5, -4, -6, 3]]],
    ['3.3', [[5, 3, 5, 12, 10], [2, 2, 3, 5, 4], [1, 7, 9, 4, 2]]], ['3.4', [[-9, 6, 7, 10, 3], [-6, 4, 2, 3, 2], [-3, 2, -11, -15, 1]]],
    ['3.5', [[12, 9, 3, 10, 13], [4, 3, 1, 2, 3], [8, 6, 2, 5, 7]]], ['3.6', [[1, -3, -3, -14, 8], [2, -6, -3, -1, -5], [3, -9, -5, -6, -4]]],
    ['3.7', [[1, 1, 3, -2, 3, 1], [2, 2, 4, -1, 3, 2], [3, 3, 5, -2, 3, 1], [2, 2, 8, -3, 9, 2]]], ['3.8', [[1, -2, -1, -2, -3, -2], [3, -6, -2, -4, -5, -3], [3, -6, -4, -8, -13, -9], [2, -4, -1, -1, -2, -1]]],
    ['3.9', [[2, 1, 3, -2, 1, 4], [6, 3, 5, -4, 3, 5], [2, 1, 7, -4, 1, 11], [4, 2, 2, -3, 3, 6]]], ['3.10', [[12, 14, -15, 23, 27, 5], [16, 18, -22, 29, 37, 8], [18, 20, -21, 32, 41, 9], [10, 12, -16, 20, 23, 4]]],
    ['3.11', [[3, 2, -5, 7], [3, 4, -9, 9], [5, 2, -8, 8], [8, 1, -7, 12]]], ['3.12', [[6, 4, 5, 2, 3, 1], [3, 2, 4, 1, 2, 3], [3, 2, -2, 1, 0, -7], [9, 6, 1, 3, 2, 2]]],
    ['3.13', [[3, 2, 2, 2, 2], [2, 3, 2, 5, 3], [9, 1, 4, -5, 1], [2, 2, 3, 4, 5], [7, 1, 6, -1, 7]]], ['3.14', [[1, 2, 3, 4, 5, 13], [2, 1, 2, 3, 4, 10], [2, 2, 1, 2, 3, 11], [2, 2, 2, 1, 2, 6], [2, 2, 2, 2, 1, 3]]],
    ['3.15', [[12, -18, 102, -174, -216, 132], [14, -21, 119, -203, -252, 154], [0, 0, 1, 2, 3, -1], [0, 0, 4, 5, 6, -2], [0, 0, 7, 8, 9, -3]]],
  ];
  const sysItem = (label, M, matrix) => { const it = gaussItem(label, M, { matrix }); it.qKeep = true; it.q = T`$$${matrix ? L.matTex(M.map(r => r.map(v => L.QF.of(v))), L.QF) : L.sysTex(M)}$$ ${it.qtail}`; return it; };

  /* ---------- 5.4: układy z parametrem ---------- */
  const fA = e => ({ vars: ['a'], samples: [{ a: 0.37 }, { a: 1.61 }, { a: -2.3 }, { a: 5.2 }], ans: e });
  const P = {
    '4.1': T`\left\{\begin{array}{rcrcrcl}ax&+&y&+&z&=&1\\x&+&y&-&z&=&a\\x&-&y&+&az&=&1\end{array}\right.`,
    '4.2': T`\left\{\begin{array}{rcrcrcl}x&+&ay&+&z&=&1\\2x&+&y&+&z&=&a\\x&+&y&+&az&=&a^2\end{array}\right.`,
    '4.3': T`\left\{\begin{array}{rcrcrcl}x&+&y&+&z&=&a\\x&+&ay&+&a^2z&=&1\\ax&+&ay&+&a^2z&=&1\end{array}\right.`,
    '4.4': T`\left\{\begin{array}{rcrcrcl}2ax&+&4y&-&az&=&4\\2x&+&y&+&az&=&1\\(2a+4)x&+&6y&+&az&=&3\end{array}\right.`,
    '4.5': T`\left\{\begin{array}{rcrcl}(2a+1)x&+&(a-3)y&=&a+1\\(a+2)x&-&2y&=&2a\end{array}\right.`,
    '4.6': T`\left\{\begin{array}{rcrcrcl}(a+1)x&+&y&+&z&=&a^2+3a\\x&+&(a+1)y&+&z&=&a^3+3a^2\\x&+&y&+&(a+1)z&=&a^4+3a^3\end{array}\right.`,
  };
  const genQ = T`Wskaż wartości $a$, dla których układ jest sprzeczny, a potem wzory na niewiadome dla tych $a$, przy których rozwiązanie jest jedno.`;
  const parItem = (label, bad, fs, sol) => ({ label, gk: 'par', qKeep: true, q: T`$$${P[label]}$$ ${genQ}`, keys: ['a', ';'],
    fields: [{ label: '\\text{sprzeczny dla } a', kind: 'set', ans: bad.length ? () => bad.map(v => C(v)) : 'brak', allowBrak: true }, ...fs.map(([lab, f]) => Object.assign({ label: lab, allowBrak: true }, fA(f)))], sol });
  const parSpecial = (label, a0, q, fs, sol) => ({ label: label + ` (a=${a0})`, gk: 'par', qKeep: true, q: T`$$${P[label]}$$ ${q}`, fields: fs, sol, keys: fs.flatMap(f => f.vars || []) });
  const pv = (lab, e, vars) => ({ label: lab, vars, ans: e });
  const items54 = [
    parItem('4.1', [-1, 3], [['x', '-(a^2+3)/((a-3)(a+1))'], ['y', 'a(a-1)/(a-3)'], ['z', '(a-1)(a+3)/((a+1)(a-3))']], [
      T`Zaczynamy od równania bez parametru przy $x$: zamieniamy $w_1\leftrightarrow w_2$. Macierz: $$\left[\begin{array}{rrr|r}1&1&-1&a\\a&1&1&1\\1&-1&a&1\end{array}\right]$$`,
      T`$w_2\leftarrow w_2-a\,w_1$, $\ w_3\leftarrow w_3-w_1$: $$\left[\begin{array}{ccc|c}1&1&-1&a\\0&1-a&1+a&1-a^2\\0&-2&a+1&1-a\end{array}\right]$$`,
      T`Usuwamy $y$ z $w_2$: $w_2\leftarrow 2w_2+(1-a)w_3$. Przy $y$: $2(1-a)+(1-a)(-2)=0$. Przy $z$: $2(1+a)+(1-a)(a+1)=(a+1)(3-a)$. Prawa strona: $2(1-a^2)+(1-a)^2=(1-a)(a+3)$.`,
      T`Zostaje równanie $(a+1)(3-a)\,z=(1-a)(a+3)$.`,
      T`Dla $a=-1$: $0\cdot z=2\cdot2=4$ — sprzeczność. Dla $a=3$: $0\cdot z=(-2)\cdot6=-12$ — sprzeczność. <b>Układ jest sprzeczny dla $a\in\{-1,3\}$.</b>`,
      T`Dla pozostałych $a$: $z=\frac{(1-a)(a+3)}{(a+1)(3-a)}=\frac{(a-1)(a+3)}{(a+1)(a-3)}$.`,
      T`Z $w_3$: $-2y+(a+1)z=1-a$, więc $y=\frac{(a+1)z-(1-a)}{2}=\frac{(a-1)\left[(a+3)+(a-3)\right]}{2(a-3)}=\frac{a(a-1)}{a-3}$.`,
      T`Z $w_1$: $x=a-y+z$; po sprowadzeniu do wspólnego mianownika: <b>$x=-\frac{a^2+3}{(a-3)(a+1)}$, $y=\frac{a(a-1)}{a-3}$, $z=\frac{(a-1)(a+3)}{(a+1)(a-3)}$</b>.`]),
    parItem('4.2', [0], [['x', '(a-1)/(2a)'], ['y', '(1-2a)/(2a)'], ['z', '(2a^2+1)/(2a)']], [
      T`$w_2\leftarrow w_2-2w_1$, $\ w_3\leftarrow w_3-w_1$: $$\left[\begin{array}{ccc|c}1&a&1&1\\0&1-2a&-1&a-2\\0&1-a&a-1&a^2-1\end{array}\right]$$`,
      T`Wiersz $w_3$ to $(1-a)y+(a-1)z=(a-1)(a+1)$. Dla $a=1$ jest to $0=0$ — osobny przypadek (podpunkt z $a=1$).`,
      T`Dla $a\neq1$ dzielimy $w_3$ przez $a-1$: $-y+z=a+1$, czyli $z=y+a+1$.`,
      T`Wstawiamy do $w_2$: $(1-2a)y-(y+a+1)=a-2$, czyli $-2a\,y=2a-1$.`,
      T`Dla $a=0$: $0=-1$ — sprzeczność. <b>Układ jest sprzeczny tylko dla $a=0$.</b>`,
      T`Dla $a\neq0,1$: $y=\frac{1-2a}{2a}$, $z=y+a+1=\frac{2a^2+1}{2a}$, a z $w_1$: $x=1-ay-z=\frac{a-1}{2a}$.`,
      T`<b>$x=\frac{a-1}{2a}$, $y=\frac{1-2a}{2a}$, $z=\frac{2a^2+1}{2a}$</b> (dla $a=1$ wzór na $x$ daje $0$, ale $y$ i $z$ nie są wtedy wyznaczone jednoznacznie).`]),
    parSpecial('4.2', 1, T`Rozwiąż układ dla $a=1$, przyjmując $z$ za parametr.`, [{ label: 'x', ans: C(0) }, pv('y', '1-z', ['z'])],
      [T`Dla $a=1$: $x+y+z=1$, $2x+y+z=1$, $x+y+z=1$ — pierwsze i trzecie równanie są takie same.`, T`Odejmując pierwsze od drugiego: $x=0$. Wtedy $y+z=1$.`, T`<b>$x=0$, $y=1-z$, $z\in\mathbb R$</b> — nieskończenie wiele rozwiązań.`]),
    parItem('4.3', [0], [['x', '0'], ['y', '(a^2+a+1)/a'], ['z', '-(a+1)/a']], [
      T`$w_3-w_2$: $(a-1)x=0$. $\ w_2-w_1$: $(a-1)y+(a^2-1)z=1-a$.`,
      T`Dla $a=1$ wszystkie trzy równania to $x+y+z=1$ — osobny przypadek (podpunkt z $a=1$).`,
      T`Dla $a\neq1$ dzielimy przez $a-1$: $x=0$ oraz $y+(a+1)z=-1$. Z $w_1$: $y+z=a$.`,
      T`Odejmujemy: $a\,z=-1-a$. Dla $a=0$: $0=-1$ — sprzeczność. <b>Układ jest sprzeczny tylko dla $a=0$.</b>`,
      T`Dla $a\neq0,1$: $z=-\frac{a+1}{a}$, $y=a-z=\frac{a^2+a+1}{a}$. <b>$x=0$, $y=\frac{a^2+a+1}{a}$, $z=-\frac{a+1}{a}$</b>.`]),
    parSpecial('4.3', 1, T`Rozwiąż układ dla $a=1$, przyjmując $y$ i $z$ za parametry.`, [pv('x', '1-y-z', ['y', 'z'])],
      [T`Dla $a=1$ każde równanie to $x+y+z=1$.`, T`<b>$x=1-y-z$, $y,z\in\mathbb R$</b> — nieskończenie wiele rozwiązań (płaszczyzna).`]),
    { label: '4.4', gk: 'par', qKeep: true, type: 'choice', q: T`$$${P['4.4']}$$ Dla jakich $a$ układ ma rozwiązanie?`, choice: { multi: false, opts: ['dla żadnego $a$ — układ jest zawsze sprzeczny', 'dla każdego $a$', 'dla $a\\neq0$', 'tylko dla $a=0$'], correct: [0] },
      sol: [T`Zauważmy, że lewa strona $w_3$ to dokładnie suma lewych stron $w_1+2w_2$: $(2a+2\cdot2)x+(4+2\cdot1)y+(-a+2a)z=(2a+4)x+6y+az$.`,
        T`Prawe strony: $w_1+2w_2$ daje $4+2\cdot1=6$, a w $w_3$ stoi $3$. Odejmując: $0=3-6=-3$.`, T`<b>Układ jest sprzeczny dla każdego $a$.</b>`] },
    parItem('4.5', [-4], [['x', '2(a-1)/(a+4)'], ['y', '-(3a+2)/(a+4)']], [
      T`Układ $2\times2$ rozwiązujemy wyznacznikami: $W=\left|\begin{array}{cc}2a+1&a-3\\a+2&-2\end{array}\right|=-2(2a+1)-(a-3)(a+2)=-a^2-3a+4=-(a+4)(a-1)$.`,
      T`$W_x=\left|\begin{array}{cc}a+1&a-3\\2a&-2\end{array}\right|=-2(a+1)-2a(a-3)=-2(a-1)^2$, $\ W_y=\left|\begin{array}{cc}2a+1&a+1\\a+2&2a\end{array}\right|=(3a+2)(a-1)$.`,
      T`Dla $W\neq0$ ($a\neq-4$, $a\neq1$): $x=\frac{W_x}{W}=\frac{2(a-1)}{a+4}$, $y=\frac{W_y}{W}=-\frac{3a+2}{a+4}$.`,
      T`$a=-4$: $W=0$, a $W_x=-50\neq0$ — <b>układ sprzeczny</b>.`,
      T`$a=1$: $W=W_x=W_y=0$, oba równania to $3x-2y=2$ — nieskończenie wiele rozwiązań (podpunkt z $a=1$).`]),
    parSpecial('4.5', 1, T`Rozwiąż układ dla $a=1$, przyjmując $y$ za parametr.`, [pv('x', '(2y+2)/3', ['y'])],
      [T`Dla $a=1$: $3x-2y=2$ i $3x-2y=2$ — to samo równanie.`, T`<b>$x=\frac{2y+2}{3}$, $y\in\mathbb R$</b> — prosta, nieskończenie wiele rozwiązań.`]),
    parItem('4.6', [], [['x', '2-a^2'], ['y', '2a-1'], ['z', 'a^3+2a^2-a-1']], [
      T`Dodajemy wszystkie trzy równania: $(a+3)(x+y+z)=a^4+4a^3+4a^2+3a=a(a+3)(a^2+a+1)$.`,
      T`Dla $a\neq-3$: $x+y+z=a(a^2+a+1)$. Każde równanie to „$a\cdot$(jedna niewiadoma) $+\,(x+y+z)$”, np. pierwsze: $ax+(x+y+z)=a^2+3a$.`,
      T`Dla $a\neq0$: $x=a+3-(a^2+a+1)=2-a^2$, $\ y=a^2+3a-(a^2+a+1)=2a-1$, $\ z=a^3+3a^2-(a^2+a+1)=a^3+2a^2-a-1$.`,
      T`$a=0$: wszystkie równania to $x+y+z=0$; $a=-3$: prawe strony są zerami, a układ ma rozwiązania $x=y=z$. <b>Układ nigdy nie jest sprzeczny</b>.`]),
    Object.assign(parSpecial('4.6', -3, T`Rozwiąż układ dla $a=-3$, przyjmując $z$ za parametr.`, [pv('x', 'z', ['z']), pv('y', 'z', ['z'])],
      [T`Dla $a=-3$: $-2x+y+z=0$, $x-2y+z=0$, $x+y-2z=0$ (prawe strony: $9-9=0$, $-27+27=0$, $81-81=0$).`, T`Odejmując drugie od pierwszego: $-3x+3y=0$, czyli $x=y$; wtedy z drugiego $z=x$.`, T`<b>$x=y=z$, $z\in\mathbb R$</b>.`]), { mcCorrect: T`x=z,\quad y=z`, mc: [{ tex: T`x=-z,\quad y=-z`, why: 'Błąd znaku — sprawdź: $-2z+z+z=0$.' }, { tex: T`x=y=z=0\text{ (tylko zerowe)}`, why: 'Dla $a=-3$ wyznacznik jest zerem, więc są też rozwiązania niezerowe.' }, { tex: T`\text{układ sprzeczny}`, why: 'Układ jednorodny ma zawsze rozwiązanie zerowe.' }] }),
    parSpecial('4.6', 0, T`Rozwiąż układ dla $a=0$, przyjmując $y$ i $z$ za parametry.`, [pv('x', '-y-z', ['y', 'z'])],
      [T`Dla $a=0$ każde równanie to $x+y+z=0$.`, T`<b>$x=-y-z$, $y,z\in\mathbb R$</b>.`]),
  ];
  // generator: układ 2×2 z parametrem, rozwiązywany wyznacznikami
  function genPar() {
    for (let t = 0; t < 400; t++) {
      const r1 = rint(-4, 4), r2 = rint(-4, 4); if (r1 === r2) continue;
      // W(a) = k(a−r1)(a−r2); budujemy macierz [[a+p, q],[s, a+u]] z W = (a+p)(a+u) − qs
      const p = rint(-3, 3), u = -(r1 + r2) - p, qs = p * u - r1 * r2; if (!qs) continue;
      const q = R.pick([1, -1, 2, -2, 3].filter(d => qs % d === 0)), s = qs / q; if (Math.abs(s) > 6) continue;
      const b1 = rint(-3, 3), b2 = rint(-3, 3); if (!b1 && !b2) continue;
      const W = a => (a + p) * (a + u) - q * s, Wx = a => b1 * (a + u) - q * b2, Wy = a => (a + p) * b2 - s * b1;
      const bad = [r1, r2].filter(r => Wx(r) !== 0 || Wy(r) !== 0); if (bad.length !== 2) continue;
      const lin = (k) => (k === 0 ? 'a' : 'a' + (k > 0 ? '+' + k : k));
      const sys = T`\left\{\begin{array}{rcrcl}(${lin(p)})x&${q < 0 ? '-' : '+'}&${Math.abs(q) === 1 ? '' : Math.abs(q)}y&=&${b1}\\${s === 1 ? '' : s === -1 ? '-' : s}x&+&(${lin(u)})y&=&${b2}\end{array}\right.`;
      return { gk: 'par', q: T`$$${sys}$$ ${genQ}`, keys: ['a', ';'],
        fields: [{ label: '\\text{sprzeczny dla } a', kind: 'set', ans: () => bad.map(v => C(v)), allowBrak: true }, Object.assign({ label: 'x', allowBrak: true }, fA(`(${b1}(a+(${u}))-(${q})*(${b2}))/((a+(${p}))(a+(${u}))-(${q * s}))`)), Object.assign({ label: 'y', allowBrak: true }, fA(`((a+(${p}))*(${b2})-(${s})*(${b1}))/((a+(${p}))(a+(${u}))-(${q * s}))`))],
        steps: [T`Wyznacznik główny: $W=(${lin(p)})(${lin(u)})-(${q})\cdot(${s})=a^2${p + u ? (p + u > 0 ? '+' : '') + (p + u) + 'a' : ''}${p * u - q * s ? (p * u - q * s > 0 ? '+' : '') + (p * u - q * s) : ''}=(a${-r1 > 0 ? '+' : ''}${-r1 || ''})(a${-r2 > 0 ? '+' : ''}${-r2 || ''})$.`.replace(/\(a\)/g, 'a'),
          T`$W_x=${b1}(${lin(u)})-(${q})\cdot${b2 < 0 ? '(' + b2 + ')' : b2}$, $\ W_y=(${lin(p)})\cdot${b2 < 0 ? '(' + b2 + ')' : b2}-${s < 0 ? '(' + s + ')' : s}\cdot${b1 < 0 ? '(' + b1 + ')' : b1}$.`,
          T`Dla $a=${r1}$ i $a=${r2}$ jest $W=0$, ale $W_x$ lub $W_y\neq0$ — <b>układ sprzeczny dla $a\in\{${Math.min(r1, r2)},${Math.max(r1, r2)}\}$</b>.`,
          T`Dla pozostałych $a$: $x=\frac{W_x}{W}$, $y=\frac{W_y}{W}$.`] };
    }
  }

  /* ---------- 5.5, 5.6, 5.7 ---------- */
  const tab55 = `<table class="mtab2"><tr><th></th><th>A</th><th>B</th><th>C</th><th>D</th><th>E</th></tr><tr><th>a</th><td>1</td><td>2</td><td>0</td><td>4</td><td>1</td></tr><tr><th>b</th><td>2</td><td>1</td><td>4</td><td>5</td><td>1</td></tr><tr><th>c</th><td>1</td><td>3</td><td>3</td><td>5</td><td>4</td></tr><tr><th>d</th><td>1</td><td>1</td><td>2</td><td>3</td><td>1</td></tr></table>`;
  const tab56 = `<table class="mtab2"><tr><th></th><th>Błażej</th><th>Fortunat</th><th>Ireneusz</th><th>Kosma</th><th>Mikołajek</th></tr><tr><th>łączna liczba zdobytych p–któw</th><td>21</td><td>26</td><td>28</td><td>34</td><td>30</td></tr></table>`;
  const G56 = [[1, 2, 4, 3], [0, 4, 8, 1], [3, 0, 9, 5], [2, 5, 2, 3], [1, 3, 7, 4]], NAMES = ['Błażej', 'Fortunat', 'Ireneusz', 'Kosma', 'Mikołajek'];
  function bars(G) { // wykres słupkowy jak na liście
    const W = 330, H = 170, x0 = 36, cols = ['#2d5a5a', '#3f7f7f', '#55a7a7', '#6fd0d0'], bw = 9, gap = (W - x0) / G.length;
    let s = `<svg viewBox="0 0 ${W} ${H + 34}" width="100%" style="max-width:${W}px;display:block;margin:6px auto;color:var(--text)" role="img" aria-label="wykres liczby poprawnych odpowiedzi">`;
    for (let k = 0; k <= 9; k++) { const y = H - k * 17; s += `<line x1="${x0}" x2="${W}" y1="${y}" y2="${y}" stroke="currentColor" stroke-opacity="${k ? .12 : .6}"/>` + (k ? `<text x="${x0 - 4}" y="${y + 4}" font-size="10" text-anchor="end" fill="currentColor">${k}</text>` : ''); }
    G.forEach((g, i) => { g.forEach((v, j) => { s += `<rect x="${x0 + i * gap + 10 + j * bw}" y="${H - v * 17}" width="${bw - 1}" height="${v * 17}" fill="${cols[j]}"/>`; }); s += `<text x="${x0 + i * gap + 10 + 2 * bw}" y="${H + 14}" font-size="10" text-anchor="middle" fill="currentColor">${NAMES[i]}</text>`; });
    ['a', 'b', 'c', 'd'].forEach((l, j) => { s += `<rect x="${x0 + j * 74}" y="${H + 22}" width="9" height="9" fill="${cols[j]}"/><text x="${x0 + 12 + j * 74}" y="${H + 30}" font-size="9" fill="currentColor">- pytania za ${l} pkt</text>`; });
    s += `<text transform="translate(10 ${H / 2}) rotate(-90)" font-size="10" text-anchor="middle" fill="currentColor">liczba poprawnie rozwiązanych zadań</text>`;
    return s + '</svg>';
  }
  // schemat ulic z 5.7 (węzły i kierunki jak na rysunku z listy)
  const NODES = { L: [60, 725], Bt: [530, 1190], Rt: [1215, 510], Tp: [745, 40], O: [640, 610], P1: [310, 940], P2: [855, 835], P3: [960, 290], P4: [640, 145], P5: [407, 377], P6: [170, 615] };
  const EDGES = { a: ['P6', 'L', 'P1'], b: ['P1', 'Bt', 'P2'], c: ['P2', 'Rt', 'P3'], d: ['P3', 'Tp', 'P4'], e: ['P4', 'P5'], f: ['P5', 'P6'], A: ['P1', 'O'], B: ['O', 'P2'], C: ['P3', 'O'], D: ['O', 'P4'], E: ['P5', 'O'], F: ['O', 'P6'] };
  function street(rev) {
    const sc = 0.25, X = p => (NODES[p][0] * sc).toFixed(1), Y = p => (NODES[p][1] * sc + 4).toFixed(1);
    let s = `<svg viewBox="0 0 315 305" width="100%" style="max-width:315px;display:block;margin:6px auto;color:var(--text)" role="img" aria-label="schemat ulic osiedla"><defs><marker id="ar${rev ? 'r' : 'n'}" viewBox="0 0 10 10" refX="5" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path d="M0 0L10 5L0 10z" fill="var(--accent)"/></marker></defs>`;
    for (const [k, path] of Object.entries(EDGES)) {
      const pth = rev && 'ABCD'.includes(k) ? path.slice().reverse() : path;
      const pts = pth.map(p => X(p) + ',' + Y(p)).join(' ');
      s += `<polyline points="${pts}" fill="none" stroke="${k === k.toUpperCase() ? 'var(--accent)' : 'currentColor'}" stroke-opacity="${k === k.toUpperCase() ? 1 : .55}" stroke-width="2"/>`;
      const a = pth[pth.length - 2], b = pth[pth.length - 1], mx = (+X(a) + +X(b)) / 2, my = (+Y(a) + +Y(b)) / 2;
      s += `<line x1="${(+X(a) * .45 + mx * .55).toFixed(1)}" y1="${(+Y(a) * .45 + my * .55).toFixed(1)}" x2="${mx.toFixed(1)}" y2="${my.toFixed(1)}" stroke="var(--accent)" stroke-width="2" marker-end="url(#ar${rev ? 'r' : 'n'})"/>`;
      const lp = path.length === 3 ? path[1] : null, lx = lp ? +X(lp) + (X(lp) < 150 ? 12 : -12) : mx + 8, ly = lp ? +Y(lp) + (Y(lp) < 150 ? 14 : -6) : my - 6;
      s += `<text x="${lx.toFixed(1)}" y="${ly.toFixed(1)}" font-size="13" font-style="italic" fill="currentColor">${k}</text>`;
    }
    return s + '</svg>';
  }
  // bilans skrzyżowań: wjeżdża = wyjeżdża
  function flows(g, rev) {
    const { B, C: Cc, D, E, F, f } = g;
    if (!rev) { const A1 = B + D + F - Cc - E, a = f + F, b = a - A1, c = b + B, d = c - Cc, e = d + D; return { A: A1, a, b, c, d, e }; }
    const A1 = B + D + E - Cc - F, a = f + F, b = a + A1, c = b - B, d = c + Cc, e = d - D; return { A: A1, a, b, c, d, e };
  }
  function item57(label, g, rev) {
    const r = flows(g, rev), keys = ['A', 'a', 'b', 'c', 'd', 'e'];
    const eqs = rev ? [T`\text{środek: } B+D+E=A+C+F`, T`a+A=b`, T`b=c+B`, T`c+C=d`, T`d=e+D`, T`f+F=a`] : [T`\text{środek: } A+C+E=B+D+F`, T`a=b+A`, T`b+B=c`, T`c=d+C`, T`d+D=e`, T`f+F=a`];
    return { label, gk: rev ? 'rev' : 'flow', qKeep: true, q: T`Odcinki $B,C,D,E,F,f$: ${g.B}, ${g.C}, ${g.D}, ${g.E}, ${g.F}, ${g.f} przejazdów${rev ? ' — przy <b>odwróconym</b> kierunku ruchu na odcinkach $A$, $B$, $C$, $D$' : ''}. Ile razy radiowóz przejechał pozostałe odcinki?` + street(rev),
      fields: keys.map(k => ({ label: k, ans: C(r[k]), restrict: ['int'] })),
      sol: [T`Na każdym skrzyżowaniu radiowóz tyle razy wjeżdża, ile wyjeżdża. Zapisujemy bilans dla wszystkich 7 skrzyżowań: $${eqs.join(',\\quad ')}$, oraz $e=f+E$ (to ostatnie służy do sprawdzenia).`,
        rev ? T`Środek: $A=B+D+E-C-F=${g.B}+${g.D}+${g.E}-${g.C}-${g.F}=${r.A}$.` : T`Środek: $A=B+D+F-C-E=${g.B}+${g.D}+${g.F}-${g.C}-${g.E}=${r.A}$.`,
        T`Idziemy wzdłuż obwodnicy: $a=f+F=${r.a}$, $b=${r.b}$, $c=${r.c}$, $d=${r.d}$, $e=${r.e}$.`,
        T`Sprawdzenie: $e=f+E=${g.f}+${g.E}=${g.f + g.E}$ ✓. <b>$A=${r.A}$, $a=${r.a}$, $b=${r.b}$, $c=${r.c}$, $d=${r.d}$, $e=${r.e}$</b>`] };
  }
  function gen57(gk) {
    const rev = gk === 'rev';
    for (let t = 0; t < 500; t++) {
      const g = { B: rint(1, 9), C: rint(1, 9), D: rint(1, 9), E: rint(1, 9), F: rint(1, 9), f: rint(1, 9) }, r = flows(g, rev);
      if (Object.values(r).some(v => v < 0) || r.e !== g.f + g.E) continue;
      const it = item57('', g, rev); it.steps = it.sol; delete it.sol; delete it.qKeep; return it;
    }
  }
  function gen56() {
    for (;;) {
      const pts = [rint(1, 5), rint(1, 5), rint(1, 5), rint(1, 5)], G = [...Array(4)].map(() => [...Array(4)].map(() => rint(0, 6)));
      if (!L.det(G)) continue;
      const tot = G.map(r => r.reduce((s, v, j) => s + v * pts[j], 0));
      const M = G.map((r, i) => r.concat([tot[i]])), Gs = L.gauss(M);
      return { gk: 'pkt', q: T`Czterech uczniów rozwiązało test; za poprawne odpowiedzi na pytania typu $a,b,c,d$ dostaje się odpowiednio $a,b,c,d$ punktów. Liczby poprawnych odpowiedzi (kolejno za $a,b,c,d$) i sumy punktów: ${G.map((r, i) => T`$(${r.join(',')})\to ${tot[i]}$`).join('; ')}. Wyznacz $a,b,c,d$.`,
        fields: ['a', 'b', 'c', 'd'].map((l, j) => ({ label: l, ans: C(pts[j]) })), steps: [T`Każdy uczeń daje równanie liniowe: liczba odpowiedzi za $a$ razy $a$ plus … równa się jego sumie.`, ...Gs.steps.slice(0, -1), T`<b>$a=${pts[0]}$, $b=${pts[1]}$, $c=${pts[2]}$, $d=${pts[3]}$</b>`] };
    }
  }

  const sysGrid = (arr, matrix, cols) => arr.map(([l, M]) => [l, '$' + (matrix ? L.matTex(M.map(r => r.map(v => L.QF.of(v))), L.QF) : L.sysTex(M)) + '$']);
  A.addList({
    num: 5, id: 'l5', title: 'Lista 5', name: 'Eliminacja Gaussa i układy z parametrem', hue: 'l5', pdf: 'pdf/AL-lista5.pdf',
    blurb: 'Układy równań liniowych metodą Gaussa nad $\\mathbb R$ i $\\mathbb Z_7$, układy z parametrem, zadania tekstowe.',
    tasks: [
      { id: '5.1', name: 'Eliminacja Gaussa', statement: S(T`Stosując metodę eliminacji Gaussa rozwiązać nad ciałem $\mathbb{R}$ następujące układy równań liniowych<sup>1</sup>:`, sysGrid(S51), note(T`<sup>1</sup>Układ 1.8. jest oznaczony. Układy 1.5., 1.6., 1.9., 1.10. są nieoznaczone. Układ 1.7. jest sprzeczny.`), 1),
        wzory: [T`Dozwolone operacje na wierszach: zamiana dwóch wierszy, pomnożenie wiersza przez liczbę $\neq0$, dodanie do wiersza wielokrotności innego wiersza.`, T`Wiersz $0\ldots0\,|\,b$ z $b\neq0$ — układ sprzeczny.`, T`Zmienne bez „schodka” są parametrami — wtedy rozwiązań jest nieskończenie wiele.`],
        gen: genGauss(L.QF, false), items: S51.map(([l, M]) => sysItem(l, M, false)) },
      { id: '5.2', name: 'Gauss nad Z₇', statement: T`Stosując metodę eliminacji Gaussa rozwiązać nad ciałem $\mathbb{Z}_7$ układ czterech równań liniowych o czterech niewiadomych $x_1$, $x_2$, $x_3$, $x_4$ $$${L.sysTex([[2, 5, 1, 2, 2], [3, 1, 4, 2, 3], [4, 3, 1, 2, 2], [1, 2, 3, 3, 4]])}$$`,
        wzory: [T`W $\mathbb{Z}_7$ dzielenie to mnożenie przez odwrotność: $2^{-1}=4$, $3^{-1}=5$, $4^{-1}=2$, $5^{-1}=3$, $6^{-1}=6$.`, T`Po każdym działaniu bierzemy resztę z dzielenia przez $7$.`],
        gen: genGauss(L.ZP(7), false), items: [(() => { const it = gaussItem('5.2', [[2, 5, 1, 2, 2], [3, 1, 4, 2, 3], [4, 3, 1, 2, 2], [1, 2, 3, 3, 4]], { K: L.ZP(7), gk: 'one' }); it.q = 'Podaj rozwiązanie (elementy $0,\\ldots,6$).'; it.qKeep = true; return it; })()] },
      { id: '5.3', name: 'Macierz uzupełniona', statement: S(T`Stosując metodę eliminacji Gaussa rozwiązać nad ciałem $\mathbb{R}$ następujące układy równań liniowych o macierzy uzupełnionej postaci<sup>2</sup>:`, sysGrid(S53, true), note(T`<sup>2</sup>Układy 3.8., 3.9., 3.13. są nieoznaczone.`)),
        wzory: [T`Macierz uzupełniona $[A\,|\,b]$: wiersz to równanie, kolumna to niewiadoma; ostatnia kolumna to prawe strony.`, T`Rząd $A$ mniejszy od rzędu $[A|b]$ — układ sprzeczny; równe i mniejsze od liczby niewiadomych — nieskończenie wiele rozwiązań.`],
        gen: genGauss(L.QF, true), items: S53.map(([l, M]) => sysItem(l, M, true)) },
      { id: '5.4', name: 'Układy z parametrem', statement: S(T`W zależności od parametru $a$ rozwiązać nad ciałem $\mathbb{R}$ następujące układy równań liniowych:`, Object.entries(P).map(([k, v]) => [k, '$' + v + '$'])),
        wzory: [T`Przy dzieleniu przez wyrażenie z parametrem trzeba osobno rozpatrzyć wartości, dla których jest ono zerem.`, T`Układ $2\times2$: $W=a_{11}a_{22}-a_{12}a_{21}$; $W\neq0$ — jedno rozwiązanie $x=\frac{W_x}{W}$, $y=\frac{W_y}{W}$; $W=0$ i $W_x\neq0$ lub $W_y\neq0$ — sprzeczny.`],
        gen: genPar, items: items54 },
      { id: '5.5', name: 'Wyroby i detale', statement: T`W wytwórni montowane są wyroby $A$, $B$, $C$, $D$ oraz $E$ z czterech typów detali $a$, $b$, $c$ oraz $d$. Liczby detali wchodzących w skład poszczególnych wyrobów podane są w tabeli ${tab55}` + S('', [['5.1', T`Czy można obliczyć ile ważą wyroby $D$ oraz $E$, jeżeli wyroby $A$, $B$ i $C$ ważą odpowiednio 12, 20 i 19 dag? Jeżeli odpowiedź jest pozytywna, proszę podać ich wagę.`], ['5.2', T`Ile ważą detale $a$, $b$ oraz $c$, jeżeli detal $d$ waży 1 dag?<sup>3</sup>`]], note(T`<sup>3</sup>Wagi wyrobów $A$, $B$ oraz $C$ są podane w punkcie 5.1.`), 1),
        wzory: [T`Waga wyrobu = suma (liczba detali danego typu $\times$ waga detalu).`, T`Jeśli kolumna wyrobu jest kombinacją kolumn $A$, $B$, $C$, to jego wagę da się obliczyć bez znajomości wag detali.`],
        gen: genGauss(L.QF, false),
        items: [
          { label: '5.1', gk: 'one', qKeep: true, q: T`Co można powiedzieć o wagach wyrobów $D$ i $E$ (w dag)?`, fields: [{ label: 'D', ans: C(44), allowBrak: true }, { label: 'E', ans: 'brak', allowBrak: true }], mcCorrect: T`D=44,\quad E\text{ — nie da się wyznaczyć}`, mc: [{ tex: T`D=44,\quad E=19`, why: 'To wynik dla $d=1$ — ale w 5.1 waga $d$ nie jest znana, a $E$ od niej zależy.' }, { tex: T`\text{nie da się wyznaczyć ani } D\text{, ani } E`, why: 'Kolumna $D$ to $2A+B$, więc $D=2\cdot12+20$ da się policzyć.' }, { tex: T`D=32,\quad E=19`, why: 'Sprawdź kombinację: kolumna $D=(4,5,5,3)$ to $2\cdot(1,2,1,1)+(2,1,3,1)$.' }],
            sol: [T`Oznaczmy wagi detali $a,b,c,d$. Z tabeli: $A=a+2b+c+d=12$, $B=2a+b+3c+d=20$, $C=4b+3c+2d=19$ — trzy równania, cztery niewiadome.`,
              T`Rozwiązanie zależy od parametru $d$: $a=\frac{53-d}{13}$, $b=\frac{31-5d}{13}$, $c=\frac{41-2d}{13}$ (eliminacja Gaussa).`,
              T`$D=4a+5b+5c+3d$. Kolumna $D=(4,5,5,3)$ to $2\cdot(1,2,1,1)+(2,1,3,1)$, czyli $2A+B$. Zatem $D=2\cdot12+20=44$ niezależnie od $d$.`,
              T`$E=a+b+4c+d=\frac{248-d}{13}$ — zależy od $d$, więc nie da się go wyznaczyć. <b>$D=44$ dag, wagi $E$ nie da się obliczyć.</b>`] },
          { label: '5.2', gk: 'one', qKeep: true, q: T`Podaj wagi detali $a$, $b$, $c$ (w dag), jeśli $d=1$ dag.`, fields: [{ label: 'a', ans: C(4) }, { label: 'b', ans: C(2) }, { label: 'c', ans: C(3) }],
            sol: [T`Wstawiamy $d=1$ do równań z 5.1: $a+2b+c=11$, $2a+b+3c=19$, $4b+3c=17$.`, ...L.gauss([[1, 2, 1, 11], [2, 1, 3, 19], [0, 4, 3, 17]]).steps.slice(1, -1), T`<b>$a=4$, $b=2$, $c=3$</b> (dag). Sprawdzenie: $E=4+2+12+1=19$.`] },
        ] },
      { id: '5.6', name: 'Test pięciu kolegów', statement: T`Pięciu kolegów (Błażej, Fortunat, Ireneusz, Kosma i Mikołajek) rozwiązywało test złożony z 25 pytań. Każda odpowiedź na pytanie została oceniona według reguły: 0 punktów gdy odpowiedź na pytanie była nieprawidłowa, maksymalna liczba punktów gdy odpowiedź na pytanie była prawidłowa (w zależności od stopnia trudności pytania, za prawidłową odpowiedź na pytanie można było zdobyć $a$, $b$, $c$ lub $d$ punktów), pośredniej liczby punktów za odpowiedź nie przyznawano. Na wykresie poniżej możemy odczytać ile prawidłowych odpowiedzi udzielił każdy z kolegów odpowiednio za $a$, $b$, $c$ oraz $d$ punktów. Wiemy, że każdy z kolegów zdobył następującą liczbę punktów ${tab56} Wyznaczyć liczby $a$, $b$, $c$ oraz $d$.` + bars(G56),
        wzory: [T`Jeden kolega = jedno równanie: $n_a\cdot a+n_b\cdot b+n_c\cdot c+n_d\cdot d=\text{suma punktów}$.`, T`Pięć równań, cztery niewiadome — jedno równanie posłuży do sprawdzenia.`],
        gen: gen56,
        items: [{ label: '5.6', gk: 'pkt', fields: ['a', 'b', 'c', 'd'].map((l, j) => ({ label: l, ans: C([3, 4, 1, 2][j]) })),
          sol: [T`Z wykresu (kolejno za $a,b,c,d$): Błażej $1,2,4,3$; Fortunat $0,4,8,1$; Ireneusz $3,0,9,5$; Kosma $2,5,2,3$; Mikołajek $1,3,7,4$.`,
            T`Równania: $a+2b+4c+3d=21$, $4b+8c+d=26$, $3a+9c+5d=28$, $2a+5b+2c+3d=34$, $a+3b+7c+4d=30$.`, ...L.gauss(G56.map((r, i) => r.concat([[21, 26, 28, 34, 30][i]]))).steps.slice(1, -1), T`<b>$a=3$, $b=4$, $c=1$, $d=2$</b>`] }] },
      { id: '5.7', name: 'Radiowóz na osiedlu', statement: T`Ruch pojazdów na drogach osiedla odbywa się jednokierunkowo, zgodnie ze schematem zamieszczonym na rysunku poniżej. Odcinki dróg osiedlowych oznaczone są literami: $a$, $b$, $c$, $d$, $e$ $f$, $A$, $B$, $C$, $D$, $E$ i $F$. Nocą osiedle jest patrolowane przez radiowozy policyjne. Pewnej nocy zaobserwowano, że wzdłuż odcinków $B$, $C$, $D$, $E$, $F$ i $f$ radiowóz przejechał odpowiednio <b class="acc">(7.1.)</b> 8, 3, 2, 7, 1, 3 <b class="acc">(7.2.)</b> 7, 4, 3, 8, 4, 3 razy. Ile razy radiowóz przejechał wzdłuż pozostałych odcinków? Proszę odpowiedzieć na to samo pytanie przy założeniu, że na odcinkach $A$, $B$, $C$ i $D$ jest przeciwny kierunek ruchu.` + street(false),
        wzory: [T`Prawo zachowania na skrzyżowaniu: liczba wjazdów = liczba wyjazdów.`, T`Siedem skrzyżowań daje siedem równań; jedno z nich wynika z pozostałych — służy do sprawdzenia.`],
        gen: gen57,
        items: [item57('7.1', { B: 8, C: 3, D: 2, E: 7, F: 1, f: 3 }, false), item57('7.2', { B: 7, C: 4, D: 3, E: 8, F: 4, f: 3 }, false), item57('7.1 (odwrotnie)', { B: 8, C: 3, D: 2, E: 7, F: 1, f: 3 }, true), item57('7.2 (odwrotnie)', { B: 7, C: 4, D: 3, E: 8, F: 4, f: 3 }, true)] },
    ],
  });
  AQ.LIN.autoQ('l5');
})();
