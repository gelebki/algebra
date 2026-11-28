/* Algebra liniowa — wspólny silnik: ułamki, eliminacja Gaussa krok po kroku (nad Q i Z_p), wyznaczniki, permutacje */
(function () {
  'use strict';
  const A = AQ, T = String.raw;
  const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
  /* ---------- ułamki ---------- */
  const F = (n, d = 1) => { if (d < 0) { n = -n; d = -d; } const g = gcd(n, d) || 1; return [n / g, d / g]; };
  const fa = (x, y) => F(x[0] * y[1] + y[0] * x[1], x[1] * y[1]), fs = (x, y) => F(x[0] * y[1] - y[0] * x[1], x[1] * y[1]);
  const fm = (x, y) => F(x[0] * y[0], x[1] * y[1]), fdv = (x, y) => F(x[0] * y[1], x[1] * y[0]);
  const fz = x => x[0] === 0, fv = x => x[0] / x[1];
  const ftex = x => (x[1] === 1 ? String(x[0]) : (x[0] < 0 ? '-' : '') + T`\frac{${Math.abs(x[0])}}{${x[1]}}`);
  /* ---------- ciała ---------- */
  const QF = { add: fa, sub: fs, mul: fm, div: fdv, z: x => fz(x), of: n => F(n), tex: ftex, neg: x => [-x[0], x[1]], isInt: x => x[1] === 1, val: fv, one: x => x[0] === x[1] };
  const ZP = p => {
    const md = n => ((n % p) + p) % p, inv = a => { for (let x = 1; x < p; x++) if ((a * x) % p === 1) return x; return 0; };
    return { p, add: (x, y) => md(x + y), sub: (x, y) => md(x - y), mul: (x, y) => md(x * y), div: (x, y) => md(x * inv(y)), inv, z: x => md(x) === 0, of: n => md(n), tex: x => String(x), neg: x => md(-x), isInt: () => true, val: x => x, one: x => x === 1 };
  };
  /* ---------- zapis ---------- */
  const xs = j => 'x_' + (j + 1), xv = j => 'x' + (j + 1);
  // macierz uzupełniona
  function matTex(M, K, bar = true) {
    const n = M[0].length, b = bar === true ? n - 1 : bar === false ? n : bar; const spec = 'r'.repeat(b) + (b < n ? '|' + 'r'.repeat(n - b) : '');
    return T`\left[\begin{array}{${spec}}` + M.map(r => r.map(K.tex).join('&')).join(T`\\`) + T`\end{array}\right]`;
  }
  // układ równań w zapisie z listy (kolumny wyrównane)
  function sysTex(M, names) {
    const n = M[0].length - 1;
    const rows = M.map(r => {
      const cells = []; let first = true;
      for (let j = 0; j < n; j++) {
        const c = r[j];
        if (c === 0) { cells.push(first ? '' : '', ''); continue; }
        const ab = Math.abs(c), term = (ab === 1 ? '' : ab) + (names ? names[j] : xs(j));
        if (first) { cells.push('', (c < 0 ? '-' : '') + term); first = false; } else cells.push(c < 0 ? '-' : '+', term);
      }
      return cells.slice(1).join('&') + '&=&' + r[n];
    });
    return T`\left\{\begin{array}{${'r' + 'cr'.repeat(n - 1) + 'cr'}}` + rows.join(T`\\`) + T`\end{array}\right.`;
  }
  const lin = (coefs, K, names, cst) => { // c0 + Σ c_j x_j
    let s = cst && !K.z(cst) ? K.tex(cst) : '';
    coefs.forEach(([j, c]) => {
      if (K.z(c)) return; const t = K.tex(c), neg = /^-/.test(t), ab = neg ? t.slice(1) : t;
      s += (neg ? '-' : s ? '+' : '') + (ab === '1' ? '' : ab) + (names ? names[j] : xs(j));
    });
    return s || '0';
  };

  /* ---------- eliminacja Gaussa z krokami ---------- */
  // M: macierz uzupełniona (liczby całkowite), K: QF lub ZP(p). Zwraca { steps, status, sol }.
  function gauss(M0, K = QF, opt = {}) {
    let M = opt.raw ? M0.map(r => r.slice()) : M0.map(r => r.map(v => K.of(v)));
    const R = opt.rhs || 1, m = M.length, n = M[0].length - R, steps = [], Q = K === QF;
    const rowTex = i => 'w_{' + (i + 1) + '}', CN = opt.colName || xs;
    const show = () => '$$' + matTex(M, K, n) + '$$';
    const normRow = r => { // nad Q: skracamy wiersz całkowity przez NWD, by liczby były małe
      if (!Q || !r.every(x => x[1] === 1)) return null;
      let g = 0; r.forEach(x => { g = gcd(g, x[0]); }); const lead = r.find(x => x[0] !== 0);
      const sg = lead && lead[0] < 0 && r.slice(0, n).some(x => x[0] !== 0) ? -1 : 1;
      if (g > 1 || sg < 0) { const d = g * sg || sg; r.forEach((x, k) => { r[k] = F(x[0] / d); }); return d; }
      return null;
    };
    steps.push((opt.intro || T`Zapisujemy macierz uzupełnioną układu (współczynniki | prawe strony)`) + (K.p ? T` — wszystkie rachunki wykonujemy modulo $${K.p}$` : '') + ': ' + show());
    let r = 0; const piv = [];
    for (let c = 0; c < n && r < m; c++) {
      let best = -1, bv = Infinity;
      for (let i = r; i < m; i++) if (!K.z(M[i][c])) { const v = Q ? Math.abs(fv(M[i][c])) * (M[i][c][1] === 1 ? 1 : 1000) : (K.one(M[i][c]) ? 0 : 1); const sc = v === 1 ? 0 : v; if (sc < bv) { bv = sc; best = i; } }
      if (best < 0) continue;
      const ops = [];
      if (best !== r) { [M[r], M[best]] = [M[best], M[r]]; ops.push(T`zamieniamy $${rowTex(r)}\leftrightarrow ${rowTex(best)}$`); }
      if (!Q && !K.one(M[r][c])) { const iv = K.inv(M[r][c]); M[r] = M[r].map(x => K.mul(x, iv)); ops.push(K.p ? T`mnożymy $${rowTex(r)}$ przez $${iv}$ (odwrotność $${K.tex(K.div(1, iv))}$ w $\mathbb{Z}_{${K.p}}$), żeby na przekątnej stała $1$` : T`dzielimy $${rowTex(r)}$ przez $${K.tex(K.div(K.of(1), iv))}$, żeby na przekątnej stała $1$`); }
      const p = M[r][c];
      for (let i = r + 1; i < m; i++) {
        const a = M[i][c]; if (K.z(a)) continue;
        if (Q) {
          const q = fdv(a, p);
          if (q[1] === 1 || !M[i].every(x => x[1] === 1)) {
            M[i] = M[i].map((x, k) => fs(x, fm(q, M[r][k])));
            const qt = ftex(q); ops.push(T`$${rowTex(i)}\leftarrow ${rowTex(i)}${/^-/.test(qt) ? '+' + qt.slice(1) : '-' + qt}\cdot ${rowTex(r)}$`.replace(/([+-])1\\cdot /, '$1'));
          } else { // bez ułamków: w_i ← p·w_i − a·w_r
            const pp = p[0], aa = a[0], g = gcd(pp, aa), u = pp / g, v = aa / g;
            M[i] = M[i].map((x, k) => fs(fm(F(u), x), fm(F(v), M[r][k])));
            ops.push(T`$${rowTex(i)}\leftarrow ${u === 1 ? '' : u === -1 ? '-' : u}${rowTex(i)}${v < 0 ? '+' + (v === -1 ? '' : -v) : '-' + (v === 1 ? '' : v)}${rowTex(r)}$ (bez ułamków)`);
          }
          const d = normRow(M[i]); if (d) ops.push(d === -1 ? T`mnożymy $${rowTex(i)}$ przez $-1$` : T`dzielimy $${rowTex(i)}$ przez $${d}$`);
        } else {
          M[i] = M[i].map((x, k) => K.sub(x, K.mul(a, M[r][k])));
          ops.push(T`$${rowTex(i)}\leftarrow ${rowTex(i)}-${K.tex(a)}\cdot ${rowTex(r)}$`);
        }
      }
      piv.push([r, c]); r++;
      if (ops.length) steps.push(T`Kolumna $${CN(c)}$: ` + ops.join(', ') + '. ' + show());
      // wiersz sprzeczny?
      const bad = M.findIndex(row => row.slice(0, n).every(K.z) && row.slice(n).some(x => !K.z(x)));
      if (bad >= 0) { steps.push(T`Wiersz $${rowTex(bad)}$ oznacza równanie $0=${K.tex(M[bad][n])}$ — sprzeczność. <b>Układ jest sprzeczny (nie ma rozwiązań).</b>`); return { steps, status: 'none' }; }
    }
    const zero = M.map((row, i) => row.every(K.z) ? i : -1).filter(i => i >= 0);
    if (zero.length) { M = M.filter(row => !row.every(K.z)); steps.push(T`Wiersze zerowe ($0=0$) nic nie wnoszą — skreślamy je. Zostaje postać schodkowa: ${show()}`); }
    // postać zredukowana: jedynki na schodkach i zera nad nimi (od dołu)
    const P = []; M.forEach((row, i) => { const c = row.findIndex((x, k) => k < n && !K.z(x)); P.push([i, c]); });
    for (let t = P.length - 1; t >= 0; t--) {
      const [i, c] = P[t], ops = [];
      if (!K.one(M[i][c])) { const pv = M[i][c]; M[i] = M[i].map(x => K.div(x, pv)); ops.push(T`dzielimy $${rowTex(i)}$ przez $${K.tex(pv)}$`); }
      for (let u = 0; u < i; u++) { const a = M[u][c]; if (K.z(a)) continue; M[u] = M[u].map((x, k) => K.sub(x, K.mul(a, M[i][k]))); const at = K.tex(a); ops.push(T`$${rowTex(u)}\leftarrow ${rowTex(u)}${/^-/.test(at) ? '+' + at.slice(1) : '-' + at}\cdot ${rowTex(i)}$`.replace(/([+-])1\\cdot /, '$1')); }
      if (ops.length) steps.push(T`Schodek w kolumnie $${CN(c)}$: ` + ops.join(', ') + '. ' + show());
    }
    const pc = P.map(x => x[1]), free = [...Array(n).keys()].filter(j => !pc.includes(j));
    if (R > 1) return { steps, status: free.length ? 'inf' : 'one', X: free.length ? null : M.map(row => row.slice(n)), K, free };
    // odczyt rozwiązania
    const sol = [...Array(n)].map((_, j) => {
      if (free.includes(j)) return { free: true };
      const i = pc.indexOf(j); return { cst: M[i][n], co: free.map(f => [f, K.neg(M[i][f])]) };
    });
    const lines = sol.map((s, j) => s.free ? null : T`${xs(j)}=${lin(s.co, K, null, s.cst)}`).filter(Boolean);
    if (free.length) steps.push(T`Zmienne bez schodka są wolne (parametry): $${free.map(xs).join(',\\ ')}\in${K.p ? T`\mathbb{Z}_{${K.p}}` : T`\mathbb{R}`}$. Z kolejnych wierszy odczytujemy pozostałe: $${lines.join(',\\quad ')}$.`);
    else steps.push(T`Każda niewiadoma ma swój schodek — <b>dokładnie jedno rozwiązanie</b>: $${lines.join(',\\quad ')}$.`);
    if (free.length) steps.push(T`<b>Układ ma nieskończenie wiele rozwiązań</b> (zależnych od ${free.length === 1 ? 'jednego parametru' : free.length + ' parametrów'}).`);
    return { steps, status: free.length ? 'inf' : 'one', sol, free, K };
  }
  // pola odpowiedzi dla rozwiązania
  function gaussFields(G, n, K = QF) {
    if (G.status === 'none') return [...Array(n)].map((_, j) => ({ label: xs(j), ans: 'brak', allowBrak: true }));
    const vars = G.free.map(xv);
    return G.sol.map((s, j) => s.free ? null : K.p ? { label: xs(j), kind: 'mod', mod: K.p, ans: String(s.cst) } : {
      label: xs(j), vars, allowBrak: true, ans: vars.length ? linStr(s) : A.C.C(fv(s.cst)),
    }).filter(Boolean);
  }
  // zapis wyrażenia liniowego dla parsera: "-1/3+2/3*x2+1/24*x4"
  const fstr = x => (x[1] === 1 ? String(x[0]) : x[0] + '/' + x[1]);
  function linStr(s) {
    let out = fz(s.cst) ? '' : fstr(s.cst);
    s.co.forEach(([f, c]) => { if (fz(c)) return; const t = fstr([Math.abs(c[0]), c[1]]); out += (c[0] < 0 ? '-' : out ? '+' : '') + (t === '1' ? '' : t + '*') + xv(f); });
    return out || '0';
  }
  /* własne odpowiedzi A–D (gdy pola są nietypowe: macierze, „brak” w całym układzie) */
  function setMC(it, correctTex, alts) {
    const seen = new Set([correctTex.replace(/\s/g, '')]), mc = [];
    for (const [tex, why] of alts) { const k = tex.replace(/\s/g, ''); if (seen.has(k)) continue; seen.add(k); mc.push({ tex, why }); }
    it.mcCorrect = correctTex; it.mc = mc; return it;
  }
  const NONE = T`\text{układ sprzeczny (brak rozwiązań)}`;
  // dla układu sprzecznego: „rozwiązania” powstałe przez pominięcie sprzecznego równania
  function noneAlts(M, K = QF) {
    const out = [];
    for (let drop = M.length - 1; drop >= 0 && out.length < 3; drop--) {
      const G = gauss(M.filter((_, i) => i !== drop), K); if (G.status === 'none') continue;
      const t = G.sol.map((s2, j) => s2.free ? null : xs(j) + '=' + lin(s2.co, K, null, s2.cst)).filter(Boolean).join(',\\quad ');
      out.push([t + (G.free.length ? ',\\quad ' + G.free.map(xs).join(',') + '\\in\\mathbb{R}' : ''), T`To rozwiązanie układu bez równania $${drop + 1}$. — ale z nim po eliminacji wychodzi równanie $0=c$ z $c\neq0$, czyli sprzeczność.`]);
    }
    const n = M[0].length - 1;
    out.push([[...Array(n)].map((_, j) => xs(j) + '=0').join(',\\quad '), T`Zera nie spełniają równań z niezerową prawą stroną.`]);
    out.push([T`\text{nieskończenie wiele rozwiązań}`, T`Wiersz $0\ldots0\,|\,c$ z $c\neq0$ to równanie $0=c$ — sprzeczność, a nie dowolność.`]);
    return out;
  }
  const gaussQ = (free, inconsistent) => inconsistent ? 'Wybierz rozwiązanie (albo „brak”, jeśli układ jest sprzeczny).'
    : free.length ? T`Wybierz rozwiązanie ogólne; parametrami są zmienne $${free.map(xs).join(',\\ ')}$.` : 'Wybierz rozwiązanie (albo „brak”, jeśli układ jest sprzeczny).';

  /* ---------- wyznaczniki ---------- */
  // liczby zespolone całkowite [re, im] — tex i iloczyny
  const Zc = A.Z;
  const ctex = z => Zc.tex(z[0], z[1]), cp = z => Zc.ptex(z[0], z[1]);
  function sarrus(M, texOf = ctex, mul = Zc.mul, add = Zc.add, sub = Zc.sub, isOne = z => z[0] === 1 && z[1] === 0) {
    const t = (i, j) => M[i][j], P = (a, b, c) => mul(mul(a, b), c);
    const plus = [[0, 0, 1, 1, 2, 2], [0, 1, 1, 2, 2, 0], [0, 2, 1, 0, 2, 1]], minus = [[0, 2, 1, 1, 2, 0], [0, 0, 1, 2, 2, 1], [0, 1, 1, 0, 2, 2]];
    const pt = q => [0, 2, 4].map(k => (texOf === ctex ? cp(t(q[k], q[k + 1])) : '(' + texOf(t(q[k], q[k + 1])) + ')')).join('\\cdot ');
    const pv = q => P(t(q[0], q[1]), t(q[2], q[3]), t(q[4], q[5]));
    const sp = plus.map(pv).reduce(add), sm = minus.map(pv).reduce(add), d = sub(sp, sm);
    return { d, steps: [T`Metoda Sarrusa: dopisujemy z prawej dwie pierwsze kolumny; iloczyny wzdłuż trzech przekątnych „w dół” bierzemy z plusem, „w górę” — z minusem.`,
      T`Z plusem: $${plus.map(pt).join('+')}=${plus.map(q => texOf(pv(q))).join('+')}=${texOf(sp)}$.`.replace(/\+-/g, '-'),
      T`Z minusem: $${minus.map(pt).join('+')}=${minus.map(q => texOf(pv(q))).join('+')}=${texOf(sm)}$.`.replace(/\+-/g, '-'),
      T`$\det=${texOf(sp)}-${/^-|[+-]/.test(texOf(sm)) ? '(' + texOf(sm) + ')' : texOf(sm)}=${texOf(d)}$. <b>Wynik: $${texOf(d)}$</b>`] };
  }
  const detTex = M => T`\left|\begin{array}{${'c'.repeat(M[0].length)}}` + M.map(r => r.join('&')).join(T`\\`) + T`\end{array}\right|`;
  const det = M => M.length === 1 ? M[0][0] : M[0].reduce((s, a, j) => s + (j % 2 ? -1 : 1) * a * det(M.slice(1).map(r => r.filter((_, k) => k !== j))), 0);

  /* ---------- permutacje ---------- */
  const inv = p => { let c = 0; for (let i = 0; i < p.length; i++) for (let j = i + 1; j < p.length; j++) if (p[i] > p[j]) c++; return c; };
  const permTex = p => T`\left(\begin{array}{${'c'.repeat(p.length)}}${p.map((_, i) => i + 1).join('&')}\\${p.join('&')}\end{array}\right)`;
  function invSteps(p) {
    const per = p.map((v, i) => p.slice(i + 1).filter(w => w < v).length);
    return [T`Inwersja to para pozycji, w której większa liczba stoi przed mniejszą. Dla każdej liczby w dolnym wierszu liczymy, ile mniejszych od niej stoi dalej (na prawo).`,
      p.map((v, i) => T`$${v}$: ${per[i]}`).join(', ') + '.', T`Razem: $${per.join('+')}=${inv(p)}$ inwersji — permutacja jest <b>${inv(p) % 2 ? 'nieparzysta' : 'parzysta'}</b>.`];
  }
  /* ---------- liczby zespolone o wymiernych częściach ---------- */
  const cq = (re, im = [0, 1]) => [typeof re === 'number' ? F(re) : re, typeof im === 'number' ? F(im) : im];
  const CQ = {
    add: (x, y) => [fa(x[0], y[0]), fa(x[1], y[1])], sub: (x, y) => [fs(x[0], y[0]), fs(x[1], y[1])],
    mul: (x, y) => [fs(fm(x[0], y[0]), fm(x[1], y[1])), fa(fm(x[0], y[1]), fm(x[1], y[0]))],
    z: x => fz(x[0]) && fz(x[1]), one: x => x[0][0] === 1 && x[0][1] === 1 && fz(x[1]), neg: x => [[-x[0][0], x[0][1]], [-x[1][0], x[1][1]]],
    of: v => (Array.isArray(v) ? (Array.isArray(v[0]) ? v : cq(v[0], v[1])) : cq(v)),
    inv: x => { const n2 = fa(fm(x[0], x[0]), fm(x[1], x[1])); return [fdv(x[0], n2), fdv([-x[1][0], x[1][1]], n2)]; },
    tex: x => { if (fz(x[1])) return ftex(x[0]); const it = ftex([Math.abs(x[1][0]), x[1][1]]), ip = (it === '1' ? '' : it) + 'i'; if (fz(x[0])) return (x[1][0] < 0 ? '-' : '') + ip; return ftex(x[0]) + (x[1][0] < 0 ? '-' : '+') + ip; },
    val: x => A.C.C(fv(x[0]), fv(x[1])), isInt: x => x[0][1] === 1 && x[1][1] === 1,
  };
  CQ.div = (x, y) => CQ.mul(x, CQ.inv(y));
  // liczba z napisu: "2-3i", "1/2", "i", "-i"
  const cqs = s => { const v = A.evaluate(A.parse(String(s), [])); const ra = A.ratApprox(v.re, 400) || [0, 1], ia = A.ratApprox(v.im, 400) || [0, 1]; return [F(ra[0], ra[1]), F(ia[0], ia[1])]; };
  const M_ = rows => rows.map(r => r.map(v => (typeof v === 'string' ? cqs(v) : CQ.of(v))));
  const mtex = (M, K = CQ) => T`\begin{bmatrix}` + M.map(r => r.map(K.tex).join('&')).join(T`\\`) + T`\end{bmatrix}`;
  const mT = M => M[0].map((_, j) => M.map(r => r[j]));
  const madd = (P, Q2, K = CQ) => P.map((r, i) => r.map((v, j) => K.add(v, Q2[i][j])));
  const msc = (c, P, K = CQ) => P.map(r => r.map(v => K.mul(c, v)));
  const mmul = (P, Q2, K = CQ) => P.map(r => Q2[0].map((_, j) => r.reduce((s, v, k) => K.add(s, K.mul(v, Q2[k][j])), K.of(0))));
  const mval = (M, K = CQ) => M.map(r => r.map(K.val));
  // nawias wokół liczby złożonej lub ujemnej
  const ptex = (x, K = CQ) => { const t = K.tex(x); return /[+-]/.test(t.slice(1)) || /^-/.test(t) ? '(' + t + ')' : t; };
  function mulSteps(P, Q2, nP = 'A', nQ = 'B', K = CQ) {
    if (P[0].length !== Q2.length) return { ok: false, steps: [T`Iloczyn $${nP}\cdot ${nQ}$ istnieje tylko, gdy liczba kolumn pierwszej macierzy jest równa liczbie wierszy drugiej. Tu wymiary to $${P.length}\times${P[0].length}$ i $${Q2.length}\times${Q2[0].length}$, a $${P[0].length}\neq${Q2.length}$. <b>Działanie niewykonalne.</b>`] };
    const R2 = mmul(P, Q2, K);
    const ex = (i, j) => P[i].map((v, k) => ptex(v, K) + '\\cdot ' + ptex(Q2[k][j], K)).join('+');
    return { ok: true, R: R2, steps: [T`Wymiary: $${P.length}\times${P[0].length}$ razy $${Q2.length}\times${Q2[0].length}$ — liczba kolumn pierwszej równa się liczbie wierszy drugiej, wynik ma wymiar $${P.length}\times${Q2[0].length}$.`,
      T`Element w wierszu $i$ i kolumnie $j$ to „$i$-ty wiersz razy $j$-ta kolumna”: mnożymy odpowiadające sobie liczby i dodajemy, np. $c_{11}=${ex(0, 0)}=${K.tex(R2[0][0])}$.`,
      T`Tak samo liczymy pozostałe elementy: $$${nP}\cdot ${nQ}=${mtex(R2, K)}$$`] };
  }
  // macierz odwrotna metodą [A | I] → [I | A^{-1}]
  function minvSteps(P, K = CQ) {
    const n = P.length, Mx = P.map((r, i) => r.concat([...Array(n)].map((_, j) => K.of(i === j ? 1 : 0))));
    const G = gauss(Mx, K, { raw: true, rhs: n, colName: j => 'k_{' + (j + 1) + '}', intro: T`Dopisujemy z prawej macierz jednostkową i sprowadzamy lewą część do jednostkowej, $[A\,|\,I]\to[I\,|\,A^{-1}]$` });
    if (G.status !== 'one') { G.steps.push(T`Po lewej nie da się uzyskać macierzy jednostkowej (pojawił się wiersz zerowy) — $\det A=0$. <b>Macierz nie jest odwracalna.</b>`); return { ok: false, steps: G.steps }; }
    G.steps.push(T`Po prawej stronie odczytujemy wynik: $$A^{-1}=${mtex(G.X, K)}$$`);
    return { ok: true, X: G.X, steps: G.steps };
  }
  A.LIN = { setMC, NONE, noneAlts, linStr, fstr, CQ, cq, cqs, M_, mtex, mT, madd, msc, mmul, mval, mulSteps, ptex, minvSteps,  F, fa, fs, fm, fdv, fv, ftex, QF, ZP, matTex, sysTex, gauss, gaussFields, gaussQ, xs, xv, lin, sarrus, ctex, detTex, det, inv, permTex, invSteps, gcd };
})();
/* podpunkty bez własnej treści: bierzemy ich tekst z treści zadania (siatka podpunktów z listy) */
AQ.LIN.autoQ = function (id) {
  const L = AQ.lists.find(l => l.id === id); if (!L) return;
  for (const t of L.tasks) for (const it of t.items) {
    if (it.q || it.type === 'order') continue;
    const lab = String(it.label || '').split(' ')[0].replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    const m = new RegExp('<b>' + lab + '\\.</b> ([\\s\\S]*?)</span>').exec(t.statement || '');
    if (m) it.q = m[1];
  }
};
