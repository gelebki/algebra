/* Algebra liniowa I — Lista 7: obliczanie wyznaczników, wyznaczniki stopnia n, wzory Cramera */
(function () {
  'use strict';
  const A = AQ, R = A.R, T = String.raw, L = A.LIN, Cx = A.C;
  const C = (a, b = 0) => Cx.C(a, b), S = L.S, rint = (a, b) => R.int(a, b);
  const CQ = L.CQ;

  /* ---------- wyznacznik metodą Gaussa (do postaci trójkątnej) ---------- */
  // M: macierz liczb (całkowite/ułamki/zespolone w zapisie tekstowym) — K = CQ; albo liczby mod p — K = ZP
  function detGauss(M0, K = CQ) {
    let M = K === CQ ? L.M_(M0) : M0.map(r => r.map(v => K.of(v)));
    const n = M.length, steps = [], show = () => '$$' + T`\left|\begin{array}{${'r'.repeat(n)}}` + M.map(r => r.map(K.tex).join('&')).join(T`\\`) + T`\end{array}\right|$$`;
    let fac = K.of(1), facT = [];
    const w = i => 'w_{' + (i + 1) + '}';
    // wspólne czynniki wierszy (liczby całkowite)
    if (K === CQ) M.forEach((r, i) => { if (!r.every(x => CQ.isInt(x) && L.F(x[1][0])[0] === 0)) return; let g = 0; r.forEach(x => { g = L.gcd(g, x[0][0]); }); if (g > 1) { M[i] = r.map(x => CQ.of(x[0][0] / g)); fac = K.mul(fac, K.of(g)); facT.push(T`$${g}$ z $${w(i)}$`); } });
    if (K === CQ) M.forEach((r, i) => { if (!r.some(x => x[0][1] !== 1)) return; let l = 1; r.forEach(x => { l = l * x[0][1] / L.gcd(l, x[0][1]); }); if (l > 1 && r.every(x => fz0(x[1]))) { M[i] = r.map(x => [L.fm(x[0], L.F(l)), [0, 1]]); fac = K.div(fac, K.of(l)); facT.push(T`$\frac{1}{${l}}$ z $${w(i)}$ (mnożymy wiersz przez $${l}$, żeby pozbyć się ułamków)`); } });
    steps.push(T`Sprowadzamy wyznacznik do postaci trójkątnej operacjami na wierszach: dodanie wielokrotności innego wiersza nie zmienia wyznacznika, zamiana wierszy zmienia znak, a wspólny czynnik wiersza wyciągamy przed wyznacznik.` + (facT.length ? T` Najpierw wyciągamy: ${facT.join(', ')}.` : '') + show());
    for (let c = 0; c < n; c++) {
      let piv = -1; for (let i = c; i < n; i++) if (!K.z(M[i][c])) { if (piv < 0 || K.one(M[i][c]) || (K === CQ && CQ.isInt(M[i][c]) && !CQ.isInt(M[piv][c]))) piv = i; if (K.one(M[i][c])) break; }
      if (piv < 0) { steps.push(T`W kolumnie $${c + 1}$ od przekątnej w dół są same zera — po sprowadzeniu do postaci trójkątnej na przekątnej stoi $0$. <b>Wyznacznik $=0$</b>`); return { d: K.of(0), steps }; }
      const ops = [];
      if (piv !== c) { [M[c], M[piv]] = [M[piv], M[c]]; fac = K.neg(fac); ops.push(T`zamieniamy $${w(c)}\leftrightarrow ${w(piv)}$ (zmiana znaku)`); }
      for (let i = c + 1; i < n; i++) { const a = M[i][c]; if (K.z(a)) continue; const q = K.div(a, M[c][c]); M[i] = M[i].map((x, k) => K.sub(x, K.mul(q, M[c][k]))); const qt = K.tex(q); ops.push(T`$${w(i)}\leftarrow ${w(i)}${/^-/.test(qt) ? '+' + qt.slice(1) : '-' + (/[+-]/.test(qt) ? '(' + qt + ')' : qt)}\cdot ${w(c)}$`.replace(/([+-])1\\cdot /, '$1')); }
      if (ops.length) steps.push(T`Kolumna $${c + 1}$: ${ops.join(', ')}.` + show());
    }
    let d = fac; M.forEach((r, i) => { d = K.mul(d, r[i]); });
    steps.push(T`Wyznacznik macierzy trójkątnej to iloczyn elementów na przekątnej: $${!K.one(fac) ? (K.tex(fac).length > 1 && /[+-]/.test(K.tex(fac).slice(1)) ? '(' + K.tex(fac) + ')' : K.tex(fac)) + '\\cdot ' : ''}${M.map((r, i) => L.ptex(r[i], K)).join('\\cdot ')}=${K.tex(d)}$. <b>Wynik: $${K.tex(d)}$</b>`);
    return { d, steps };
  }
  const fz0 = x => x[0] === 0;
  L.detGauss = detGauss;
  const detItem = (label, M, gk = 'dg', K = CQ) => { const r = detGauss(M, K); return { label, gk, fields: [K === CQ ? { label: '\\det', ans: CQ.val(r.d) } : { label: '\\det', kind: 'mod', mod: K.p, ans: String(r.d) }], sol: r.steps }; };
  const symItem = (label, vars, f, ...rest) => { const gk = typeof rest[rest.length - 1] === 'string' ? rest.pop() : 'dg', sol = rest.pop(), alts = rest;
    const it = { label, gk, keys: vars, fields: [typeof f === 'string' ? { label: '\\det', vars, ans: f } : { label: '\\det', ans: C(f({})) }], sol };
    if (alts.length && typeof f === 'string') { const tx = A.toTex(A.parse(f, vars)).replace(/\\cdot /g, ''); L.setMC(it, tx, alts); }
    return it; };
  const dtx = M => T`\left|\begin{array}{${'c'.repeat(M[0].length)}}` + M.map(r => r.join('&')).join(T`\\`) + T`\end{array}\right|`;
  function genDet(gk) {
    if (gk === 'dzp') { const p = R.pick([5, 7]), M = [...Array(4)].map(() => [...Array(4)].map(() => rint(0, p - 1))); const it = detItem('', M, gk, L.ZP(p)); return { gk, q: T`Oblicz w ciele $\mathbb{Z}_{${p}}$: $$${dtx(M)}$$`, fields: it.fields, steps: it.sol }; }
    const n = R.pick([3, 4, 4]), M = [...Array(n)].map(() => [...Array(n)].map(() => rint(-3, 4))); const it = detItem('', M.map(r => r.map(String)), gk);
    return { gk, q: T`Oblicz wyznacznik $$${dtx(M)}$$`, fields: it.fields, steps: it.sol };
  }

  /* ---------- 7.1 ---------- */
  const fr = (p, q) => T`\frac{${p}}{${q}}`;
  const M16 = [['3/4', 2, '-1/2', -5], [1, -2, '3/2', 8], ['5/6', '-4/3', '4/3', '14/3'], ['2/5', '-4/5', '1/2', '12/5']];
  const M17 = [['2+3i', '1+2i', '-i', '-1-i'], ['1+2i', '1+2i', 'i', '-1+i'], ['3+3i', '2+2i', '2+i', '-1+i'], ['3+5i', '1+3i', '-i', '-1-i']];
  const M114 = [[1, 3, 2, 1, 4], [2, 1, 5, 1, 2], [3, 4, 1, 0, 1], [2, 1, 1, 5, 2], [3, -1, 1, -1, 1]];
  const M115 = [[10, 50, 90, 30, 70, 110], [50, 90, 10, 70, 110, 30], [90, 10, 50, 110, 30, 70], [30, 70, 110, 50, 90, 10], [70, 110, 30, 90, 10, 50], [110, 30, 70, 10, 50, 90]];
  const M116 = [[3, 2, 3, 2, 3, 2], [4, 1, 4, 5, 1, 5], [1, 4, 4, 1, 4, 4], [1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 2, 1], [1, -1, 1, -1, 1, -1]];
  const fixGauss = (M, extra) => { const r = detGauss(M.map(r => r.map(String))); return extra ? [extra, ...r.steps] : r.steps; };
  const items71 = [
    symItem('1.1', [], () => 0, [T`Każda kolumna ma postać $(1,1,1)+b_j\cdot(a_1,a_2,a_3)$ — jest kombinacją dwóch tych samych wektorów $(1,1,1)$ i $(a_1,a_2,a_3)$.`, T`Trzy kolumny w przestrzeni rozpiętej przez dwa wektory są liniowo zależne, np. odejmując: $k_2-k_1=(b_2-b_1)(a_1,a_2,a_3)$, $k_3-k_1=(b_3-b_1)(a_1,a_2,a_3)$ — dwie proporcjonalne kolumny.`, T`<b>Wynik: $0$</b>`]),
    Object.assign(detItem('1.2', [[246, 427, 327], [1014, 543, 443], [-342, 721, 621]].map(r => r.map(String))), { fields: [{ label: '\\det', ans: C(-29400000), show: '-29400000' }], mcCorrect: '-29400000', mc: [{ tex: '29400000', why: 'Błąd znaku — sprawdź zamiany wierszy.' }, { tex: '-2940000', why: 'Zgubione zero przy wyciąganiu czynników z wierszy.' }, { tex: '-294000', why: 'Zgubione dwa zera.' }] }),
    symItem('1.3', [], () => 0, [T`Kolumny to $(x^2)$, $((x+1)^2)$, $((x+2)^2)$, $((x+3)^2)$ dla $x=a,b,c,d$.`, T`Dla każdego $x$: $(x+3)^2-3(x+2)^2+3(x+1)^2-x^2=0$ (sprawdź: współczynniki przy $x^2$, $x$ i wyrazy wolne się zerują).`, T`Zatem $k_4-3k_3+3k_2-k_1=0$ — kolumny są liniowo zależne. <b>Wynik: $0$</b>`]),
    detItem('1.4', [[10, 20, 10, 30], [40, 50, 10, 30], [100, 100, 20, 60], [60, 70, 10, 80]].map(r => r.map(String))),
    symItem('1.5', [], () => 0, [T`Ostatni wiersz: $\frac{b+c}{2}+\frac{c+a}{2}+\frac{a+b}{2}=a+b+c$, a w każdym innym wierszu suma pierwszych trzech elementów to też $a+b+c$.`, T`Zatem $k_1+k_2+k_3=(a+b+c)\cdot k_4$ — kolumny są liniowo zależne.`, T`<b>Wynik: $0$</b>`]),
    detItem('1.6', M16),
    detItem('1.7', M17),
    detItem('1.8', [[1, 2, 3, 4], [2, 3, 4, 1], [3, 4, 1, 2], [4, 1, 2, 3]], 'dzp', L.ZP(5)),
    symItem('1.9', ['a', 'b', 'c', 'd'], '14a+15b-24c+23d', [T`Rozwijamy względem trzeciego wiersza (Laplace): $\det=a\,A_{31}+b\,A_{32}+c\,A_{33}+d\,A_{34}$, gdzie $A_{3j}=(-1)^{3+j}M_{3j}$.`,
      T`$A_{31}=\left|\begin{array}{ccc}3&4&1\\-2&3&2\\-1&4&3\end{array}\right|=14$, $A_{32}=-\left|\begin{array}{ccc}2&4&1\\4&3&2\\3&4&3\end{array}\right|=15$.`, T`$A_{33}=\left|\begin{array}{ccc}2&3&1\\4&-2&2\\3&-1&3\end{array}\right|=-24$, $A_{34}=-\left|\begin{array}{ccc}2&3&4\\4&-2&3\\3&-1&4\end{array}\right|=23$.`, T`<b>Wynik: $14a+15b-24c+23d$</b>`]),
    symItem('1.10', ['a', 'b', 'c', 'd'], '-10a+25b-35c+5d', [T`Rozwijamy względem drugiej kolumny: $\det=a\,A_{12}+b\,A_{22}+c\,A_{32}+d\,A_{42}$.`,
      T`$A_{12}=-\left|\begin{array}{ccc}4&4&-3\\2&3&-2\\4&5&-1\end{array}\right|=-10$, $A_{22}=\left|\begin{array}{ccc}5&2&-1\\2&3&-2\\4&5&-1\end{array}\right|=25$.`, T`$A_{32}=-\left|\begin{array}{ccc}5&2&-1\\4&4&-3\\4&5&-1\end{array}\right|=-35$, $A_{42}=\left|\begin{array}{ccc}5&2&-1\\4&4&-3\\2&3&-2\end{array}\right|=5$.`, T`<b>Wynik: $-10a+25b-35c+5d=-5(2a-5b+7c-d)$</b>`]),
    symItem('1.11', ['a', 'b', 'c', 'd'], 'a*b*c*d', [T`-abcd`, 'Zły znak dopełnienia algebraicznego $(-1)^{i+j}$.'], [T`0`, 'Wyznacznik nie jest zerem — rozwiń względem wiersza z jednym niezerowym elementem.'], [T`abc`, 'Zgubiony czynnik $d$ z pierwszego rozwinięcia.'], [T`Rozwijamy względem czwartego wiersza $(d,0,0,0)$: $\det=d\cdot(-1)^{4+1}\left|\begin{array}{ccc}0&2&a\\0&b&0\\c&4&5\end{array}\right|$.`, T`Ten wyznacznik rozwijamy względem pierwszej kolumny: $c\cdot(-1)^{3+1}\left|\begin{array}{cc}2&a\\b&0\end{array}\right|=c\cdot(0-ab)=-abc$.`, T`$\det=-d\cdot(-abc)$. <b>Wynik: $abcd$</b>`]),
    symItem('1.12', ['a', 'b', 'c', 'd'], 'a*b*c*d', [T`-abcd`, 'Zły znak dopełnienia: $(-1)^{4+4}=+1$.'], [T`abcd+30`, 'Elementy spoza przekątnej nie wchodzą do wyniku — po rozwinięciach zostają same zera.'], [T`0`, 'Wyznacznik nie jest zerem.'], [T`Rozwijamy względem czwartego wiersza $(0,0,0,d)$: $\det=d\left|\begin{array}{ccc}a&3&0\\0&b&0\\1&2&c\end{array}\right|$.`, T`Rozwijamy względem trzeciej kolumny: $c\left|\begin{array}{cc}a&3\\0&b\end{array}\right|=abc$.`, T`<b>Wynik: $abcd$</b>`]),
    symItem('1.13', ['x', 'y', 'z', 'u', 'v'], 'x*y*z*u*v', [T`-xyzuv`, 'Zły znak — wszystkie rozwinięcia są po elementach z przekątnej, znak $+$.'], [T`xyzuv-aeg`, 'Elementy spoza przekątnej znikają w rozwinięciach.'], [T`0`, 'Wyznacznik nie jest zerem.'], [T`Ostatni wiersz $(0,0,0,0,v)$: rozwijamy — zostaje $v$ razy wyznacznik bez ostatniego wiersza i kolumny.`, T`W nim czwarta kolumna to $(0,0,0,u)$: zostaje $u$ razy wyznacznik $3\times3$ $\left|\begin{array}{ccc}x&a&b\\0&y&0\\0&e&z\end{array}\right|$.`, T`Ten rozwijamy względem pierwszej kolumny: $x(yz-0\cdot e)=xyz$.`, T`<b>Wynik: $xyzuv$</b>`]),
    detItem('1.14', M114.map(r => r.map(String))),
    Object.assign(detItem('1.15', M115.map(r => r.map(String))), { fields: [{ label: '\\det', ans: C(-1492992000000), show: '-1492992000000' }], mcCorrect: '-1492992000000', mc: [{ tex: '1492992000000', why: 'Błąd znaku.' }, { tex: '-1492992', why: 'Zapomniano o czynniku $10^6$ wyciągniętym z wierszy.' }, { tex: '-149299200000', why: 'Wyciągnięto $10^5$ zamiast $10^6$.' }], sol: fixGauss(M115, T`Każdy wiersz zawiera tylko liczby $10,30,50,70,90,110$ — z każdego wiersza wyciągamy $10$ (razem $10^6$), a dalej liczymy metodą Gaussa.`) }),
    detItem('1.16', M116.map(r => r.map(String))),
  ];

  /* ---------- 7.2 ---------- */
  const div72 = (label, M, nums, p, n) => ({ label, type: 'order', gk: 'dg', qKeep: true, q: T`Ułóż dowód, że wyznacznik $${dtx(M)}$ dzieli się przez $${p}$.`,
    order: { steps: [T`Do ostatniej kolumny dodajemy ${n === 3 ? T`$100\cdot k_1+10\cdot k_2$` : T`$10^4k_1+10^3k_2+10^2k_3+10k_4$`} — wyznacznik się nie zmienia.`,
      T`W ostatniej kolumnie stoją wtedy liczby zapisane cyframi wierszy: $${nums.join(',\\ ')}$.`, T`Każda z nich dzieli się przez $${p}$, więc z ostatniej kolumny wyciągamy $${p}$ przed wyznacznik.`,
      T`Zostaje $${p}$ razy wyznacznik o elementach całkowitych, czyli liczba całkowita podzielna przez $${p}$. $\blacksquare$`], extra: [T`Wyznacznik macierzy o elementach podzielnych przez $${p}$ jest równy $${p}$.`] } });

  /* ---------- 7.3 ---------- */
  const chn = (label, q, opts, sol, gk = 'dn') => ({ label, gk, type: 'choice', qKeep: true, q, choice: { multi: false, opts, correct: [0] }, sol });
  const fn = (label, f, sol) => ({ label, gk: 'dn', keys: ['n'], fields: [{ label: 'D_n', vars: ['n'], samples: [{ n: 2 }, { n: 3 }, { n: 5 }, { n: 7 }], ans: f }], sol });
  const rec = (p, s, D1, D2, form) => [T`Rozwijamy względem pierwszego wiersza: $D_n=${p}D_{n-1}-${s}D_{n-2}$ (drugi składnik po rozwinięciu minora względem pierwszej kolumny).`,
    T`Wartości początkowe: $D_1=${D1}$, $D_2=${D2}$.`, T`Równanie charakterystyczne $t^2-${p}t+${s}=0$; rozwiązanie ogólne dopasowujemy do $D_1$, $D_2$.`, T`<b>$D_n=${form}$</b> (sprawdź: $D_1=${D1}$, $D_2=${D2}$).`];
  function genTri() { // trójprzekątniowy: p na przekątnej, q nad, r pod
    const p = rint(2, 5), q = rint(1, 3), r = rint(1, 3), N = rint(4, 6); let a = 1, b = p; for (let k = 2; k <= N; k++) [a, b] = [b, p * b - q * r * a];
    return { gk: 'dn', q: T`Oblicz wyznacznik stopnia $${N}$ macierzy z $${p}$ na przekątnej, $${q}$ bezpośrednio nad nią i $${r}$ bezpośrednio pod nią (pozostałe zera).`, fields: [{ label: `D_${N}`, ans: C(b), restrict: ['int'] }],
      steps: [T`Rozwinięcie względem pierwszego wiersza daje rekurencję $D_n=${p}D_{n-1}-${q * r}D_{n-2}$, z $D_0=1$, $D_1=${p}$.`, T`Kolejno: ${(() => { const o = []; let x = 1, y = p; for (let k = 2; k <= N; k++) { [x, y] = [y, p * y - q * r * x]; o.push(T`$D_${k}=${y}$`); } return o.join(', '); })()}.`, T`<b>$D_${N}=${b}$</b>`] };
  }

  /* ---------- 7.7, 7.8 Cramer ---------- */
  const cram = (label, Mtx, names, K = CQ) => {
    const M = L.M_(Mtx), n = M.length, W = detGauss(M.map(r => r.slice(0, n).map(K.tex)), K).d;
    const Wi = [...Array(n)].map((_, j) => detGauss(M.map(r => r.slice(0, n).map((v, k) => K.tex(k === j ? r[n] : v))), K).d);
    if (K.z(W)) return null;
    const x = Wi.map(w => K.div(w, W));
    return { label, gk: 'cr', fields: names.map((nm, j) => ({ label: nm, ans: K.val(x[j]) })),
      sol: [T`Wzory Cramera: $${names[0]}=\frac{W_{${names[0]}}}{W}$ itd., gdzie $W$ — wyznacznik macierzy współczynników, a $W_{${names[0]}}$ — ten sam wyznacznik z kolumną ${names[0]} zastąpioną kolumną prawych stron.`,
        T`$W=${K.tex(W)}\neq0$ — układ ma dokładnie jedno rozwiązanie.`, T`${names.map((nm, j) => T`$W_{${nm}}=${K.tex(Wi[j])}$`).join(', ')}.`,
        T`<b>${names.map((nm, j) => T`$${nm}=\frac{${K.tex(Wi[j])}}{${K.tex(W)}}=${K.tex(x[j])}$`).join(', ')}</b>`] };
  };
  function genCram() {
    for (;;) {
      const n = R.pick([2, 3, 3]), M = [...Array(n)].map(() => [...Array(n)].map(() => rint(-4, 4))), d = L.det(M); if (!d || Math.abs(d) > 30) continue;
      const x = [...Array(n)].map(() => rint(-4, 4)), Mx = M.map(r => r.concat([r.reduce((s, v, j) => s + v * x[j], 0)]));
      const names = n === 2 ? ['x', 'y'] : ['x', 'y', 'z'], it = cram('', Mx, names);
      return { gk: 'cr', q: T`Korzystając ze wzorów Cramera rozwiąż układ $$${L.sysTex(Mx, names)}$$`, fields: it.fields, steps: it.sol };
    }
  }

  /* ---------- 7.10–7.13 ---------- */
  const G710 = L.gauss([[1, 0, -3, 9, 1], [3, 1, 0, -3, 0], [-1, 3, 1, 0, 0], [0, -1, 3, 1, 0]]);
  const ord = (label, q, steps, extra, gk) => ({ label, type: 'order', gk, qKeep: true, q, order: { steps, extra } });
  function genInterp() {
    for (;;) {
      const c = [rint(-3, 3), rint(-3, 3), rint(-2, 2)]; if (!c[2]) continue; const xs = R.shuffle([-2, -1, 0, 1, 2]).slice(0, 3).sort((a, b) => a - b), ys = xs.map(x => c[0] + c[1] * x + c[2] * x * x);
      return { gk: 'int', q: T`Wyznacz wielomian $f$ stopnia co najwyżej $2$, dla którego ${xs.map((x, i) => T`$f(${x})=${ys[i]}$`).join(', ')}.`, keys: ['x'], fields: [{ label: 'f(x)', vars: ['x'], ans: `${c[2]}x^2+(${c[1]})x+(${c[0]})` }],
        steps: [T`Szukamy $f(x)=p+qx+rx^2$. Każdy warunek daje równanie liniowe: ${xs.map((x, i) => T`$p${x < 0 ? '-' : '+'}${Math.abs(x)}q+${x * x}r=${ys[i]}$`).join(', ')}.`,
          T`Wyznacznik układu to wyznacznik Vandermonde’a $\prod_{k<l}(x_l-x_k)\neq0$ — rozwiązanie jest dokładnie jedno.`, T`Rozwiązując (Cramer albo Gauss): $p=${c[0]}$, $q=${c[1]}$, $r=${c[2]}$.`, T`<b>$f(x)=${c[2]}x^2${c[1] ? (c[1] > 0 ? '+' : '') + c[1] + 'x' : ''}${c[0] ? (c[0] > 0 ? '+' : '') + c[0] : ''}$</b>`.replace(/([^0-9])1x/g, '$1x')] };
    }
  }
  function genStock() {
    for (;;) {
      const P = [...Array(3)].map(() => [...Array(3)].map(() => 100 * rint(1, 8))); if (!L.det(P)) continue;
      const k = [rint(1, 9), rint(1, 9), rint(1, 9)], V = P.map(r => r.reduce((s, v, j) => s + v * k[j], 0));
      return { gk: 'cr', q: T`Inwestor kupił akcje spółek $A$, $B$, $C$. Ceny jednej akcji w trzech kolejnych dniach: ${P.map((r, d) => T`dzień ${d + 1}: $${r.join(',\\ ')}$`).join('; ')} zł. Wartość jego akcji w tych dniach: $${V.join(',\\ ')}$ zł. Ile akcji każdej spółki kupił?`,
        fields: ['A', 'B', 'C'].map((l, j) => ({ label: l, ans: C(k[j]) })), steps: [T`Niewiadome — liczby akcji. Każdy dzień daje równanie: cena $A$·liczba $A$ + … = wartość.`, ...L.gauss(P.map((r, i) => r.map(v => v / 100).concat([V[i] / 100]))).steps.slice(0, -1), T`<b>$A=${k[0]}$, $B=${k[1]}$, $C=${k[2]}$</b>`] };
    }
  }

  const mat = rows => T`\left|\begin{array}{${'c'.repeat(rows[0].length)}}` + rows.map(r => r.join('&')).join(T`\\`) + T`\end{array}\right|`;
  A.addList({
    num: 7, id: 'l7', title: 'Lista 7', name: 'Wyznaczniki i wzory Cramera', hue: 'l7', pdf: 'pdf/AL-lista7.pdf',
    blurb: 'Wyznaczniki metodą Gaussa i Laplace’a, wyznaczniki stopnia $n$, Vandermonde, wzory Cramera, zastosowania.',
    tasks: [
      { id: '7.1', name: 'Obliczanie wyznaczników', statement: S(T`Obliczyć następujące wyznaczniki:`, [
        ['1.1', '$' + mat([['1+a_1b_1', '1+a_1b_2', '1+a_1b_3'], ['1+a_2b_1', '1+a_2b_2', '1+a_2b_3'], ['1+a_3b_1', '1+a_3b_2', '1+a_3b_3']]) + '$'], ['1.2', '$' + mat([[246, 427, 327], [1014, 543, 443], [-342, 721, 621]]) + '$'],
        ['1.3', '$' + mat(['a', 'b', 'c', 'd'].map(x => [x + '^2', `(${x}+1)^2`, `(${x}+2)^2`, `(${x}+3)^2`])) + '$'], ['1.4', '$' + mat([[10, 20, 10, 30], [40, 50, 10, 30], [100, 100, 20, 60], [60, 70, 10, 80]]) + '$'],
        ['1.5', '$' + mat([['a', 'b', 'c', 1], ['b', 'c', 'a', 1], ['c', 'a', 'b', 1], [fr('b+c', 2), fr('c+a', 2), fr('a+b', 2), 1]]) + '$'], ['1.6', '$' + mat([[fr(3, 4), 2, '-' + fr(1, 2), -5], [1, -2, fr(3, 2), 8], [fr(5, 6), '-' + fr(4, 3), fr(4, 3), fr(14, 3)], [fr(2, 5), '-' + fr(4, 5), fr(1, 2), fr(12, 5)]]) + '$'],
        ['1.7', '$' + mat(M17) + '$'], ['1.8', '$' + mat([[1, 2, 3, 4], [2, 3, 4, 1], [3, 4, 1, 2], [4, 1, 2, 3]]) + '$ w ciele $\\mathbb{Z}_5$'],
        ['1.9', '$' + mat([[2, 3, 4, 1], [4, -2, 3, 2], ['a', 'b', 'c', 'd'], [3, -1, 4, 3]]) + '$'], ['1.10', '$' + mat([[5, 'a', 2, -1], [4, 'b', 4, -3], [2, 'c', 3, -2], [4, 'd', 5, -1]]) + '$'],
        ['1.11', '$' + mat([[1, 0, 2, 'a'], [2, 0, 'b', 0], [3, 'c', 4, 5], ['d', 0, 0, 0]]) + '$'], ['1.12', '$' + mat([['a', 3, 0, 5], [0, 'b', 0, 2], [1, 2, 'c', 3], [0, 0, 0, 'd']]) + '$'],
        ['1.13', '$' + mat([['x', 'a', 'b', 0, 'c'], [0, 'y', 0, 0, 'd'], [0, 'e', 'z', 0, 'f'], ['g', 'h', 'k', 'u', 'l'], [0, 0, 0, 0, 'v']]) + '$'], ['1.14', '$' + mat(M114) + '$'],
        ['1.15', '$' + mat(M115) + '$'], ['1.16', '$' + mat(M116) + '$.']]),
        wzory: [T`Dodanie do wiersza (kolumny) wielokrotności innego nie zmienia wyznacznika; zamiana dwóch wierszy zmienia znak.`, T`Rozwinięcie Laplace’a: $\det A=\sum_j a_{ij}(-1)^{i+j}M_{ij}$ — najlepiej względem wiersza/kolumny z wieloma zerami.`, T`Wyznacznik macierzy trójkątnej to iloczyn przekątnej; liniowo zależne kolumny — wyznacznik $0$.`],
        gen: genDet, items: items71 },
      { id: '7.2', name: 'Podzielność wyznacznika', statement: S(T`Wiedząc, że`, [
        ['2.1', T`17 dzieli każdą z liczb 204, 527 oraz 255 wykazać, że również $${mat([[2, 0, 4], [5, 2, 7], [2, 5, 5]])}$ dzieli się przez 17.`], ['2.2', T`37 dzieli każdą z liczb 185, 518 oraz 851 wykazać, że również $${mat([[1, 8, 5], [5, 1, 8], [8, 5, 1]])}$ dzieli się przez 37.`],
        ['2.3', T`41 dzieli każdą z liczb 24026, 40262, 2624, 26240 oraz 62402 wykazać, że również $${mat([[2, 4, 0, 2, 6], [4, 0, 2, 6, 2], [0, 2, 6, 2, 4], [2, 6, 2, 4, 0], [6, 2, 4, 0, 2]])}$ dzieli się przez 41.`]], '', 1),
        wzory: [T`Dodanie do kolumny kombinacji innych kolumn nie zmienia wyznacznika.`, T`$100k_1+10k_2+k_3$ — w kolumnie powstają liczby z cyfr wiersza.`], gen: genDet,
        items: [div72('2.1', [[2, 0, 4], [5, 2, 7], [2, 5, 5]], [204, 527, 255], 17, 3), div72('2.2', [[1, 8, 5], [5, 1, 8], [8, 5, 1]], [185, 518, 851], 37, 3), div72('2.3', [[2, 4, 0, 2, 6], [4, 0, 2, 6, 2], [0, 2, 6, 2, 4], [2, 6, 2, 4, 0], [6, 2, 4, 0, 2]], [24026, 40262, 2624, 26240, 62402], 41, 5),
          detItem('wartość 2.1', [[2, 0, 4], [5, 2, 7], [2, 5, 5]].map(r => r.map(String)))] },
      { id: '7.3', name: 'Wyznaczniki stopnia n', statement: S(T`Dla dowolnej liczby naturalnej $n\geqslant 2$ obliczyć następujące wyznaczniki stopnia $n$:`, [
        ['3.1', T`$\left|\begin{array}{cccccc}1&2&2&\cdots&2&2\\2&2&2&\cdots&2&2\\2&2&3&\cdots&2&2\\\cdots&&&&&\\2&2&2&\cdots&n-1&2\\2&2&2&\cdots&2&n\end{array}\right|$`],
        ['3.2', T`$\left|\begin{array}{cccccc}1&2&3&\cdots&n-1&n\\2&3&4&\cdots&n&1\\3&4&5&\cdots&1&2\\\cdots&&&&&\\n-1&n&1&\cdots&n-3&n-2\\n&1&2&\cdots&n-2&n-1\end{array}\right|$`],
        ['3.3', T`$\left|\begin{array}{cccccccc}2&1&0&0&\cdots&0&0&0\\1&2&1&0&\cdots&0&0&0\\0&1&2&1&\cdots&0&0&0\\\cdots&&&&&&&\\0&0&0&0&\cdots&1&2&1\\0&0&0&0&\cdots&0&1&2\end{array}\right|$`],
        ['3.4', T`$\left|\begin{array}{cccccccc}3&2&0&0&\cdots&0&0&0\\1&3&2&0&\cdots&0&0&0\\0&1&3&2&\cdots&0&0&0\\\cdots&&&&&&&\\0&0&0&0&\cdots&1&3&2\\0&0&0&0&\cdots&0&1&3\end{array}\right|$`],
        ['3.5', T`$\left|\begin{array}{cccccccc}5&2&0&0&\cdots&0&0&0\\2&5&2&0&\cdots&0&0&0\\0&2&5&2&\cdots&0&0&0\\\cdots&&&&&&&\\0&0&0&0&\cdots&2&5&2\\0&0&0&0&\cdots&0&2&5\end{array}\right|$`],
        ['3.6', T`$\left|\begin{array}{cccccc}1&2&3&\cdots&n-1&n\\-1&0&3&\cdots&n-1&n\\-1&-2&0&\cdots&n-1&n\\\cdots&&&&&\\-1&-2&-3&\cdots&0&n\\-1&-2&-3&\cdots&-(n-1)&0\end{array}\right|$`],
        ['3.7', T`$\left|\begin{array}{ccccc}1&a_1&a_2&\cdots&a_{n-1}\\1&a_1+b_1&a_2&\cdots&a_{n-1}\\1&a_1&a_2+b_2&\cdots&a_{n-1}\\\cdots&&&&\\1&a_1&a_2&\cdots&a_{n-1}+b_{n-1}\end{array}\right|$.`]], '', 1),
        wzory: [T`Odejmowanie jednego wiersza od pozostałych często daje postać trójkątną.`, T`Macierz trójprzekątniowa: $D_n=aD_{n-1}-bcD_{n-2}$.`, T`$D_n=pD_{n-1}-qD_{n-2}$: jeśli $t^2-pt+q=(t-r_1)(t-r_2)$, $r_1\neq r_2$, to $D_n=\alpha r_1^n+\beta r_2^n$.`],
        gen: genTri,
        items: [
          chn('3.1', 'Ile wynosi ten wyznacznik?', [T`$-2(n-2)!$`, T`$2(n-2)!$`, T`$n!$`, T`$-2(n-1)!$`], [T`Od każdego wiersza (oprócz drugiego) odejmujemy wiersz drugi $(2,2,\ldots,2)$.`, T`Pierwszy wiersz staje się $(-1,0,\ldots,0)$, a wiersz $i\geqslant3$ ma jedyny niezerowy element $i-2$ na przekątnej.`, T`Rozwijamy względem pierwszego wiersza: $-1$ razy wyznacznik trójkątny o przekątnej $2,1,2,\ldots,n-2$.`, T`<b>$D_n=-1\cdot2\cdot(n-2)!=-2(n-2)!$</b>`]),
          chn('3.2', 'Ile wynosi ten wyznacznik?', [T`$(-1)^{\frac{n(n-1)}{2}}\cdot\frac{(n+1)n^{n-1}}{2}$`, T`$\frac{(n+1)n^{n-1}}{2}$`, T`$(-1)^{n}\,n^{n}$`, T`$\frac{n(n+1)}{2}$`], [T`Dodajemy wszystkie kolumny do pierwszej: w każdym wierszu suma to $\frac{n(n+1)}{2}$ — wyciągamy ją przed wyznacznik.`, T`Odejmujemy od każdego wiersza poprzedni (od dołu): w nowych wierszach stoją liczby $1$ oraz jedno $1-n$.`, T`Pozostały wyznacznik stopnia $n-1$ (po rozwinięciu względem pierwszej kolumny) liczymy, dodając wszystkie wiersze — wychodzi $(-1)^{\frac{n(n-1)}{2}}n^{n-2}$.`, T`<b>$D_n=(-1)^{\frac{n(n-1)}{2}}\cdot\frac{(n+1)n^{n-1}}{2}$</b> (np. $D_2=-3$, $D_3=-18$, $D_4=160$).`]),
          fn('3.3', 'n+1', rec(2, 1, 2, 3, 'n+1')),
          fn('3.4', '2^(n+1)-1', rec(3, 2, 3, 7, '2^{n+1}-1')),
          fn('3.5', '(4^(n+1)-1)/3', rec(5, 4, 5, 21, '\\frac{4^{n+1}-1}{3}')),
          chn('3.6', 'Ile wynosi ten wyznacznik?', [T`$n!$`, T`$0$`, T`$(-1)^n n!$`, T`$1$`], [T`Dodajemy pierwszy wiersz $(1,2,3,\ldots,n)$ do każdego następnego.`, T`W wierszu $i$ pod przekątną: $-j+j=0$; na przekątnej: $0+i=i$; nad przekątną: $j+j=2j$.`, T`Postać trójkątna z przekątną $1,2,\ldots,n$. <b>$D_n=n!$</b>`]),
          chn('3.7', 'Ile wynosi ten wyznacznik?', [T`$b_1b_2\cdots b_{n-1}$`, T`$a_1a_2\cdots a_{n-1}$`, T`$(a_1+b_1)\cdots(a_{n-1}+b_{n-1})$`, T`$0$`], [T`Od każdego wiersza odejmujemy pierwszy.`, T`Wiersz $i\geqslant2$ staje się $(0,\ldots,0,b_{i-1},0,\ldots,0)$ — $b_{i-1}$ na przekątnej.`, T`Postać trójkątna z przekątną $1,b_1,\ldots,b_{n-1}$. <b>$D_n=b_1b_2\cdots b_{n-1}$</b>`]),
        ] },
      { id: '7.4', name: 'Vandermonde i wielomian', statement: S(T`Dla dowolnej liczby naturalnej $n\geqslant 2$ udowodnić następujące równości:`, [
        ['4.1', T`$\left|\begin{array}{cccccc}1&a_1&{a_1}^2&\cdots&{a_1}^{n-2}&{a_1}^{n-1}\\1&a_2&{a_2}^2&\cdots&{a_2}^{n-2}&{a_2}^{n-1}\\\cdots&&&&&\\1&a_n&{a_n}^2&\cdots&a_n^{n-2}&a_n^{n-1}\end{array}\right|=\prod_{1\leqslant k<l\leqslant n}(a_l-a_k)$`],
        ['4.2', T`$\left|\begin{array}{cccccc}x&0&0&\cdots&0&a_0\\-1&x&0&\cdots&0&a_1\\0&-1&x&\cdots&0&a_2\\\cdots&&&&&\\0&0&0&\cdots&x&a_{n-1}\\0&0&0&\cdots&-1&a_n\end{array}\right|=a_0+a_1x+\ldots a_nx^n.$`]], '', 1),
        wzory: [T`Odejmowanie od kolumny poprzedniej pomnożonej przez $a_1$ zeruje pierwszy wiersz (poza jedynką).`, T`Indukcja względem $n$.`], gen: genInterp,
        items: [
          ord('4.1', 'Ułóż dowód wzoru Vandermonde’a (indukcja względem $n$).', [T`Dla $n=2$: $\left|\begin{array}{cc}1&a_1\\1&a_2\end{array}\right|=a_2-a_1$ — wzór prawdziwy.`, T`Krok: od każdej kolumny (od ostatniej) odejmujemy poprzednią pomnożoną przez $a_1$; pierwszy wiersz staje się $(1,0,\ldots,0)$.`, T`W wierszu $l$ stoi wtedy $(1,\ a_l-a_1,\ a_l(a_l-a_1),\ \ldots,\ a_l^{n-2}(a_l-a_1))$.`, T`Rozwijamy względem pierwszego wiersza i z wierszy $l=2,\ldots,n$ wyciągamy $(a_l-a_1)$; zostaje wyznacznik Vandermonde’a dla $a_2,\ldots,a_n$.`, T`Z założenia indukcyjnego: $\prod_{l>1}(a_l-a_1)\cdot\prod_{2\leqslant k<l}(a_l-a_k)=\prod_{1\leqslant k<l\leqslant n}(a_l-a_k)$. $\blacksquare$`], [T`Wyznacznik Vandermonde’a jest zawsze dodatni.`], 'int'),
          ord('4.2', 'Ułóż dowód równości 4.2 (indukcja względem $n$).', [T`Rozwijamy względem pierwszego wiersza $(x,0,\ldots,0,a_0)$.`, T`Pierwszy składnik: $x$ razy wyznacznik tej samej postaci dla $a_1,\ldots,a_n$; z założenia indukcyjnego to $x(a_1+a_2x+\ldots+a_nx^{n-1})$.`, T`Drugi składnik: $a_0\cdot(-1)^{1+(n+1)}$ razy wyznacznik trójkątny z $n$ jedynkami $-1$ na przekątnej, czyli $a_0(-1)^{n+2}(-1)^n=a_0$.`, T`Suma: $a_0+a_1x+\ldots+a_nx^n$. $\blacksquare$`], [T`Wyznacznik jest równy $x^n$.`], 'int'),
        ] },
      { id: '7.5', name: 'Wyznacznik „krzyżowy”', statement: T`Dla dowolnej liczby naturalnej $k$ wykazać, że jeżeli stopień wyznacznika $n=2k$, to $$\left|\begin{array}{ccccc}a&0&\cdots&0&b\\0&a&\cdots&b&0\\\cdots&&&&\\0&b&\cdots&a&0\\b&0&\cdots&0&a\end{array}\right|=(a^2-b^2)^k.$$`,
        wzory: [T`Rozwinięcie względem pierwszego i ostatniego wiersza zmniejsza stopień o $2$.`], gen: genDet,
        items: [ord('dowód', 'Ułóż dowód (indukcja względem $k$).', [T`Dla $k=1$: $\left|\begin{array}{cc}a&b\\b&a\end{array}\right|=a^2-b^2$.`, T`Krok: rozwijamy względem pierwszego wiersza $(a,0,\ldots,0,b)$ — powstają dwa minory stopnia $2k-1$.`, T`Każdy z nich rozwijamy względem ostatniego wiersza; w obu zostaje wyznacznik tej samej postaci stopnia $2k-2$, oznaczmy go $D_{k-1}$.`, T`Daje to $D_k=a\cdot a\cdot D_{k-1}-b\cdot b\cdot D_{k-1}=(a^2-b^2)D_{k-1}$, więc $D_k=(a^2-b^2)^k$. $\blacksquare$`], [T`$D_k=(a-b)^{2k}$.`], 'dg')] },
      { id: '7.6', name: 'Macierz skośnie symetryczna', statement: T`Niech $\mathbb{K}$ będzie ciałem charakterystyki różnej od 2. Macierz kwadratową $A=[a_{ij}]_{i,j}\in M_n(\mathbb{K})$ nazywamy <i>skośno-symetryczną</i>, jeśli $a_{ji}=-a_{ij}$. Udowodnić, że gdy stopień takiej macierzy jest nieparzysty, to jej wyznacznik jest równy zero. <b>Uwaga:</b> z warunku $a_{ji}=-a_{ij}$ wynika, że $a_{ii}=0$. <b>Wskazówka:</b> $A^T=-A$.`,
        wzory: [T`$\det A^T=\det A$, $\det(cA)=c^n\det A$.`], gen: genDet,
        items: [ord('dowód', 'Ułóż dowód.', [T`Z definicji $A^T=-A$.`, T`Zatem $\det A=\det A^T=\det(-A)=(-1)^n\det A$.`, T`Dla $n$ nieparzystego: $\det A=-\det A$, czyli $2\det A=0$.`, T`W ciele charakterystyki różnej od $2$ można podzielić przez $2$: $\det A=0$. $\blacksquare$`], [T`$\det(-A)=-\det A$ dla każdego $n$.`], 'dg')] },
      { id: '7.7', name: 'Interpretacja układu 2×2', statement: S(T`Rozwiązać nad ciałem $\mathbb{R}$ następujące układy równań liniowych, a następnie podać ich interpretację geometryczną:`, [['7.1', T`$\left\{\begin{array}{rcrcr}2x&-&y&=&-3\\2x&-&y&=&1\end{array}\right.$`], ['7.2', T`$\left\{\begin{array}{rcrcr}4x&-&y&=&2\\x&-&y&=&-1\end{array}\right.$`], ['7.3', T`$\left\{\begin{array}{rcrcr}3x&+&y&=&2\\9x&+&3y&=&6\end{array}\right.$`]]),
        wzory: [T`Każde równanie to prosta na płaszczyźnie; rozwiązanie to punkty wspólne.`, T`Proste równoległe różne — brak rozwiązań; przecinające się — jeden punkt; pokrywające się — nieskończenie wiele.`], gen: genCram,
        items: [
          { label: '7.1', gk: 'cr', fields: [{ label: 'x', ans: 'brak', allowBrak: true }, { label: 'y', ans: 'brak', allowBrak: true }], sol: [T`Lewe strony są takie same, a prawe różne: $-3\neq1$ — sprzeczność.`, T`<b>Brak rozwiązań.</b> Geometrycznie: dwie <b>równoległe</b> różne proste $y=2x+3$ i $y=2x-1$.`] },
          { label: '7.2', gk: 'cr', fields: [{ label: 'x', ans: C(1), allowBrak: true }, { label: 'y', ans: C(2), allowBrak: true }], sol: [T`Odejmujemy drugie równanie od pierwszego: $3x=3$, więc $x=1$, a $y=x+1=2$.`, T`<b>$x=1$, $y=2$.</b> Geometrycznie: proste $y=4x-2$ i $y=x+1$ <b>przecinają się</b> w punkcie $(1,2)$.`] },
          { label: '7.3', gk: 'cr', keys: ['y'], fields: [{ label: 'x', vars: ['y'], ans: '(2-y)/3', allowBrak: true }], qKeep: true, q: T`$\left\{\begin{array}{rcrcr}3x&+&y&=&2\\9x&+&3y&=&6\end{array}\right.$ Podaj $x$ w zależności od parametru $y$.`, sol: [T`Drugie równanie to pierwsze pomnożone przez $3$ — zostaje jedno równanie $3x+y=2$.`, T`<b>$x=\frac{2-y}{3}$, $y\in\mathbb R$.</b> Geometrycznie: obie proste się <b>pokrywają</b> ($y=-3x+2$) — nieskończenie wiele rozwiązań.`] },
        ] },
      { id: '7.8', name: 'Wzory Cramera', statement: S(T`Korzystając ze Wzorów Cramera rozwiązać nad ciałem $\mathbb{C}$ (odpowiednio, $\mathbb{R}$) następujące układy równań liniowych:`, [
        ['8.1', T`$\left\{\begin{array}{rcrcr}(4-3i)x&+&(2+i)y&=&5+5i\\(2-i)x&-&(2+3i)y&=&-1-i\end{array}\right.$`], ['8.2', '$' + L.sysTex([[1, -2, 3, -7], [3, 1, 4, 5], [2, 5, 1, 18]], ['x', 'y', 'z']) + '$'],
        ['8.3', '$' + L.sysTex([[1, 2, -3, 0, 0], [4, 8, -7, 1, 1], [1, 2, -1, 1, 1], [1, -1, -4, -6, 0]]) + '$'], ['8.4', '$' + L.sysTex([[2, 2, -1, 1, 4], [4, 3, -1, 2, 6], [8, 5, -3, 4, 12], [3, 3, -2, 2, 6]]) + '$'],
        ['8.5', '$' + L.sysTex([[6, 5, -2, 4, -4], [9, -1, 4, -1, 13], [3, 4, 2, -2, 1], [3, -9, 2, 0, 11]]) + '$'], ['8.6', '$' + L.sysTex([[2, -3, 4, -3, 0], [3, -1, 11, -13, 0], [4, 5, -7, -2, 0], [13, -25, 1, 11, 0]]) + '$']], '', 1),
        wzory: [T`$x_j=\frac{W_j}{W}$, gdzie $W_j$ — wyznacznik z $j$-tą kolumną zastąpioną kolumną prawych stron (dla $W\neq0$).`, T`$W=0$ — wzory Cramera nie działają; układ jednorodny ma wtedy nieskończenie wiele rozwiązań.`],
        gen: genCram,
        items: [cram('8.1', [['4-3i', '2+i', '5+5i'], ['2-i', '-2-3i', '-1-i']], ['x', 'y']), cram('8.2', [[1, -2, 3, -7], [3, 1, 4, 5], [2, 5, 1, 18]], ['x', 'y', 'z']),
          cram('8.3', [[1, 2, -3, 0, 0], [4, 8, -7, 1, 1], [1, 2, -1, 1, 1], [1, -1, -4, -6, 0]], ['x_1', 'x_2', 'x_3', 'x_4']), cram('8.4', [[2, 2, -1, 1, 4], [4, 3, -1, 2, 6], [8, 5, -3, 4, 12], [3, 3, -2, 2, 6]], ['x_1', 'x_2', 'x_3', 'x_4']),
          cram('8.5', [[6, 5, -2, 4, -4], [9, -1, 4, -1, 13], [3, 4, 2, -2, 1], [3, -9, 2, 0, 11]], ['x_1', 'x_2', 'x_3', 'x_4']),
          { label: '8.6', gk: 'cr', keys: ['x4'], fields: ['x_1', 'x_2', 'x_3'].map(l => ({ label: l, vars: ['x4'], ans: 'x4' })), mcCorrect: T`x_1=x_2=x_3=x_4,\ x_4\in\mathbb R`, mc: [{ tex: T`x_1=x_2=x_3=x_4=0\text{ (tylko zerowe)}`, why: '$W=0$, więc układ jednorodny ma też rozwiązania niezerowe.' }, { tex: T`x_1=-x_4,\ x_2=x_3=x_4`, why: 'Błąd znaku — wstaw $x_1=x_2=x_3=x_4=1$ do równań: wszystkie się zerują.' }, { tex: T`\text{układ sprzeczny}`, why: 'Układ jednorodny nigdy nie jest sprzeczny — zawsze ma rozwiązanie zerowe.' }], qKeep: true, q: T`$${L.sysTex([[2, -3, 4, -3, 0], [3, -1, 11, -13, 0], [4, 5, -7, -2, 0], [13, -25, 1, 11, 0]])}$ Podaj rozwiązanie, przyjmując $x_4$ za parametr.`,
            sol: [T`Wyznacznik główny $W=0$, więc wzorów Cramera nie można użyć; układ jest jednorodny, więc ma rozwiązanie zerowe i (skoro $W=0$) nieskończenie wiele innych.`, ...L.gauss([[2, -3, 4, -3, 0], [3, -1, 11, -13, 0], [4, 5, -7, -2, 0], [13, -25, 1, 11, 0]]).steps.slice(1)] }] },
      { id: '7.9', name: 'Kiedy jedno rozwiązanie?', statement: S(T`Dla jakich rzeczywistych wartości parametru $a$ rozwiązaniem następujących układów równań liniowych jest zbiór jednoelementowy?`, [['9.1', T`$\left\{\begin{array}{rcrcl}(1+a)x&-&ay&=&1+a\\ax&+&(1-a)y&=&a-1\end{array}\right.$`], ['9.2', T`$\left\{\begin{array}{rcrcrcl}ax&+&y&+&z&=&1\\x&+&ay&+&z&=&a\\x&+&y&+&az&=&a^2\end{array}\right.$`]], '', 1),
        wzory: [T`Układ $n\times n$ ma dokładnie jedno rozwiązanie $\iff W\neq0$.`], gen: genCram,
        items: [
          { label: '9.1', gk: 'cr', type: 'choice', choice: { multi: false, opts: ['dla każdego $a\\in\\mathbb R$', 'dla $a\\neq0$', 'dla $a\\neq\\pm1$', 'dla żadnego $a$'], correct: [0] }, sol: [T`$W=(1+a)(1-a)-(-a)\cdot a=1-a^2+a^2=1$.`, T`$W\neq0$ zawsze. <b>Rozwiązanie jest jedno dla każdego $a$.</b>`] },
          { label: '9.2', gk: 'cr', keys: [';'], qKeep: true, q: T`$\left\{\begin{array}{rcrcrcl}ax&+&y&+&z&=&1\\x&+&ay&+&z&=&a\\x&+&y&+&az&=&a^2\end{array}\right.$ Podaj wartości $a$, dla których rozwiązanie <b>nie</b> jest jednoelementowe.`, fields: [{ label: 'a', kind: 'set', ans: () => [C(1), C(-2)] }],
            sol: [T`$W=\left|\begin{array}{ccc}a&1&1\\1&a&1\\1&1&a\end{array}\right|=a^3-3a+2=(a-1)^2(a+2)$ (Sarrus).`, T`$W=0\iff a=1$ lub $a=-2$. <b>Jedno rozwiązanie dla $a\notin\{1,-2\}$.</b>`] }] },
      { id: '7.10', name: 'Usuwanie niewymierności', statement: T`Liczbę $\frac{1}{1+3\sqrt[4]{3}-\sqrt{3}}$ przedstawić w postaci $a+b\sqrt[4]{3}+c\sqrt{3}+d\sqrt[4]{27}$ dla pewnych liczb wymiernych $a$, $b$, $c$ oraz $d$.`,
        wzory: [T`$t=\sqrt[4]{3}$: $t^2=\sqrt3$, $t^3=\sqrt[4]{27}$, $t^4=3$.`, T`Warunek $(1+3t-t^2)(a+bt+ct^2+dt^3)=1$ daje układ czterech równań liniowych.`], gen: genCram,
        items: [{ label: '7.10', gk: 'cr', fields: ['a', 'b', 'c', 'd'].map((l, j) => ({ label: l, ans: C([29, 12, -7, 33][j] / 347) })),
          sol: [T`Oznaczmy $t=\sqrt[4]{3}$ ($t^4=3$) i szukamy $a,b,c,d$ z $(1+3t-t^2)(a+bt+ct^2+dt^3)=1$.`, T`Wymnażamy i zamieniamy $t^4=3$, $t^5=3t$: współczynniki przy $1,t,t^2,t^3$ to $a-3c+9d$, $3a+b-3d$, $-a+3b+c$, $-b+3c+d$.`,
            T`Porównujemy z $1=1+0t+0t^2+0t^3$ — układ: $a-3c+9d=1$, $3a+b-3d=0$, $-a+3b+c=0$, $-b+3c+d=0$.`, ...G710.steps.slice(1, -1).map(s => s.replace(/x_1/g, 'a').replace(/x_2/g, 'b').replace(/x_3/g, 'c').replace(/x_4/g, 'd')),
            T`<b>$a=\frac{29}{347}$, $b=\frac{12}{347}$, $c=-\frac{7}{347}$, $d=\frac{33}{347}$</b>`] }] },
      { id: '7.11', name: 'Wielomian z warunków', statement: T`Wyznaczyć wielomian $f(x)$ stopnia piątego o współczynnikach rzeczywistych dla którego $f(1)=-2$, $f'(1)=-7$, $f(2)=-4$, $f'(2)=25$, $f''(1)=-14$ oraz $f'''(1)=24$.`,
        wzory: [T`Wzór Taylora w punkcie $1$: $f(x)=\sum\frac{f^{(k)}(1)}{k!}(x-1)^k$.`], gen: genInterp,
        items: [{ label: '7.11', gk: 'int', keys: ['x'], fields: [{ label: 'f(x)', vars: ['x'], ans: '2x^5-4x^4-3x^2+5x-2' }],
          sol: [T`Piszemy $f$ w potęgach $(x-1)$: $f(x)=f(1)+f'(1)(x-1)+\frac{f''(1)}{2}(x-1)^2+\frac{f'''(1)}{6}(x-1)^3+p(x-1)^4+q(x-1)^5$.`, T`Znane współczynniki: $f(x)=-2-7(x-1)-7(x-1)^2+4(x-1)^3+p(x-1)^4+q(x-1)^5$.`,
            T`$f(2)=-2-7-7+4+p+q=-4$, więc $p+q=8$.`, T`$f'(x)=-7-14(x-1)+12(x-1)^2+4p(x-1)^3+5q(x-1)^4$, więc $f'(2)=-7-14+12+4p+5q=25$, czyli $4p+5q=34$.`,
            T`Z układu: $q=34-4\cdot8=2$, $p=6$.`, T`Po wymnożeniu: <b>$f(x)=2x^5-4x^4-3x^2+5x-2$</b>`] }] },
      { id: '7.12', name: 'Akcje czterech spółek', statement: T`W dniu 17 stycznia 2012 roku inwestor kupił akcje czterech spółek: $A$, $B$, $C$ oraz $D$ za łączną sumę 8300 złotych. W dniu 18 stycznia 2012 roku jego akcje były warte 6600 złotych, a dzień później już 8500 złotych. Gdy 20 stycznia 2012 roku inwestor sprzedał wszystkie swoje akcje otrzymał za nie łącznie 10300 złotych. Ile akcji której spółki kupił inwestor?` +
        (() => { const P = { A: [700, 600, 800, 700], B: [500, 100, 300, 500], C: [300, 300, 200, 100], D: [200, 300, 300, 400] }, col = { A: '#5fb0b0', B: '#e0a07f', C: '#a99cf0', D: '#7fd17f' }, X = d => 90 + d * 70, Y = v => 200 - v * 0.22;
          let g = `<svg viewBox="0 0 380 230" width="100%" style="max-width:380px;display:block;margin:8px auto;color:var(--text)" role="img" aria-label="wykres wartości jednej akcji spółek A, B, C, D w dniach 17–20 stycznia">`;
          for (let v = 100; v <= 800; v += 100) g += `<line x1="38" x2="370" y1="${Y(v)}" y2="${Y(v)}" stroke="currentColor" stroke-opacity=".25"/><text x="34" y="${Y(v) + 4}" font-size="10" text-anchor="end" fill="currentColor">${v}</text>`;
          [0, 1, 2, 3].forEach(d => { g += `<line x1="${X(d)}" x2="${X(d)}" y1="${Y(850)}" y2="200" stroke="currentColor" stroke-opacity=".25"/><text x="${X(d)}" y="214" font-size="11" text-anchor="middle" fill="currentColor">${17 + d}</text>`; });
          g += `<text x="372" y="226" font-size="10" text-anchor="end" fill="currentColor">stycznia</text><text transform="translate(10 105) rotate(-90)" font-size="10" text-anchor="middle" fill="currentColor">wartość jednej akcji</text>`;
          for (const k of 'ABCD') { g += `<polyline points="${P[k].map((v, d) => X(d) + ',' + Y(v)).join(' ')}" fill="none" stroke="${col[k]}" stroke-width="2"/><text x="${X(3) + 6}" y="${Y(P[k][3]) + 4}" font-size="11" fill="${col[k]}">spółka ${k}</text>`; }
          return g + '</svg>'; })(),
        wzory: [T`Dzień = równanie: $\sum(\text{cena akcji})\cdot(\text{liczba akcji})=\text{wartość}$.`], gen: genStock,
        items: [{ label: '7.12', gk: 'cr', fields: ['A', 'B', 'C', 'D'].map((l, j) => ({ label: l, ans: C([4, 6, 1, 11][j]) })),
          sol: [T`Niech $a,b,c,d$ — liczby akcji. Dzieląc ceny przez $100$: $7a+5b+3c+2d=83$, $6a+b+3c+3d=66$, $8a+3b+2c+3d=85$, $7a+5b+c+4d=103$.`, ...L.gauss([[7, 5, 3, 2, 83], [6, 1, 3, 3, 66], [8, 3, 2, 3, 85], [7, 5, 1, 4, 103]]).steps.slice(1, -1).map(s => s.replace(/x_1/g, 'a').replace(/x_2/g, 'b').replace(/x_3/g, 'c').replace(/x_4/g, 'd')), T`<b>$4$ akcje $A$, $6$ akcji $B$, $1$ akcja $C$, $11$ akcji $D$.</b>`] }] },
      { id: '7.13', name: 'Interpolacja Newtona', statement: T`Korzystając z Wyznacznika Vandermonde’a, por. Zadanie 7.4.1, oraz Wzorów Cramera udowodnić następujący klasyczny problem interpolacyjny Newtona. Dane są liczby rzeczywiste $a_1,a_2,\ldots,a_n$ oraz $b_1,b_2,\ldots,b_n$, przy czym liczby $a_1,a_2,\ldots,a_n$ są parami różne. Jak wyznaczyć (i czy w ogóle istnieje) wielomian $f(x)$, możliwie najniższego stopnia, o współczynnikach rzeczywistych, dla którego $f(a_i)=b_i$ dla każdego $i=1,2,\ldots,n$?`,
        wzory: [T`$f(x)=c_0+c_1x+\ldots+c_{n-1}x^{n-1}$ — $n$ niewiadomych, $n$ równań.`, T`Macierz układu to macierz Vandermonde’a.`], gen: genInterp,
        items: [ord('dowód', 'Ułóż rozumowanie.', [T`Szukamy $f(x)=c_0+c_1x+\ldots+c_{n-1}x^{n-1}$ (stopień co najwyżej $n-1$).`, T`Warunki $f(a_i)=b_i$ to układ $n$ równań liniowych z niewiadomymi $c_0,\ldots,c_{n-1}$; jego macierz ma wiersze $(1,a_i,a_i^2,\ldots,a_i^{n-1})$.`, T`Jej wyznacznik to wyznacznik Vandermonde’a $\prod_{k<l}(a_l-a_k)\neq0$, bo $a_i$ są parami różne.`, T`Ze wzorów Cramera układ ma dokładnie jedno rozwiązanie: $c_j=\frac{W_j}{W}$ — taki wielomian istnieje i jest jedyny wśród wielomianów stopnia $\leqslant n-1$. $\blacksquare$`], [T`Wielomian stopnia $n$ jest wyznaczony jednoznacznie przez $n$ punktów.`], 'int'),
          Object.assign(genInterp(), { label: 'przykład', qKeep: true, q: T`Wyznacz wielomian $f$ stopnia co najwyżej $2$, dla którego $f(0)=1$, $f(1)=3$, $f(2)=9$.`, fields: [{ label: 'f(x)', vars: ['x'], ans: '2x^2+1' }], sol: [T`$f(x)=p+qx+rx^2$: $p=1$, $p+q+r=3$, $p+2q+4r=9$.`, T`Stąd $q+r=2$, $2q+4r=8$, czyli $r=2$, $q=0$.`, T`<b>$f(x)=2x^2+1$</b>`] })] },
    ],
  });
  AQ.LIN.autoQ('l7');
})();
