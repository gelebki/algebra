/* Proseminarium — Lista 4: dzielenie wielomianów, twierdzenie Bézouta, pierwiastki */
(function () {
  'use strict';
  const A = AQ, R = A.R, T = String.raw;
  const rint = (a, b) => R.int(a, b);
  const S = (lead, subs, tail) => lead + `<div class="lsg one">` + subs.map(([n, t]) => `<span class="lsi"><b>${n}</b> ${t}</span>`).join('') + '</div>' + (tail || '');
  const yes = { label: 'odpowiedź', kind: 'yesno', ans: true };
  const it = (label, gk, q, correct, wrong, sol) => ({ label, gk, q, fields: [yes], mcCorrect: correct, mc: wrong.map(([tex, why]) => ({ tex, why })), sol });

  /* ---------- wielomiany o współczynnikach całkowitych: tablica od najwyższej potęgi ---------- */
  const trim = p => { let i = 0; while (i < p.length - 1 && p[i] === 0) i++; return p.slice(i); };
  const ptex = (p, v = 'x') => { p = trim(p); const n = p.length - 1; let s = ''; p.forEach((c, i) => { const e = n - i; if (!c) return; const ab = Math.abs(c), mon = e === 0 ? '' : e === 1 ? v : v + '^{' + e + '}'; s += (c < 0 ? '-' : s ? '+' : '') + (ab === 1 && mon ? '' : ab) + mon; }); return s || '0'; };
  const pmul = (a, b) => { const r = Array(a.length + b.length - 1).fill(0); a.forEach((x, i) => b.forEach((y, j) => { r[i + j] += x * y; })); return r; };
  const padd = (a, b) => { const n = Math.max(a.length, b.length), r = Array(n).fill(0); a.forEach((x, i) => { r[n - a.length + i] += x; }); b.forEach((x, i) => { r[n - b.length + i] += x; }); return trim(r); };
  const pval = (p, x) => p.reduce((s, c) => s * x + c, 0);
  function pdiv(P, D) { // D unormowany (współczynnik wiodący ±1)
    let r = P.slice(); const q = [];
    while (r.length >= D.length) { const c = r[0] / D[0]; q.push(c); r = r.map((v, i) => (i < D.length ? v - c * D[i] : v)).slice(1); }
    return { q: q.length ? q : [0], r: trim(r.length ? r : [0]) };
  }
  // kroki dzielenia pisemnego (każdy krok: dzielimy wyrazy wiodące, mnożymy, odejmujemy)
  function divSteps(P, D) {
    let r = P.slice(); const st = [], q = [];
    while (r.length >= D.length) {
      const c = r[0] / D[0], e = r.length - D.length, mono = Array(e + 1).fill(0); mono[0] = c; q.push(c);
      const sub = pmul(mono, D);
      st.push(T`$${ptex([r[0]].concat(Array(r.length - 1).fill(0)))}:${ptex([D[0]].concat(Array(D.length - 1).fill(0)))}=${ptex(mono)}$; mnożymy $${ptex(mono)}\cdot(${ptex(D)})=${ptex(sub)}$ i odejmujemy: zostaje $${ptex(trim(padd(r, sub.map(v => -v))))}$.`);
      r = r.map((v, i) => v - (sub[i] || 0)).slice(1);
    }
    return { q: q.length ? q : [0], r: trim(r.length ? r : [0]), st };
  }
  const pfac = roots => roots.reduce((acc, z) => pmul(acc, [1, -z]), [1]);

  /* ---------- generatory ---------- */
  function genDiv() {
    const D = [1, rint(-3, 3) || 1].concat(Math.random() < 0.4 ? [rint(1, 5)] : []), Q = [rint(1, 3), rint(-4, 4), rint(-5, 5)], Rr = Math.random() < 0.6 ? [0] : [rint(-6, 6) || 1];
    const P = padd(pmul(Q, D), Rr), d = divSteps(P, D), qt = ptex(d.q), rt = ptex(d.r);
    return it('', 'div', T`Wykonaj dzielenie wielomianów: $$(${ptex(P)}):(${ptex(D)})$$`, T`${qt}${rt === '0' ? '' : T`,\ \text{reszta } ${rt}`}`,
      [[T`${ptex(d.q.map((c, i) => (i === d.q.length - 1 ? -c : c)))}${rt === '0' ? '' : T`,\ \text{reszta } ${rt}`}`, 'Błąd znaku w ostatnim kroku odejmowania.'], [T`${qt}${rt === '0' ? T`,\ \text{reszta } 1` : ''}`, 'Przelicz ostatnią resztę — odejmujemy cały iloczyn.'], [T`${ptex(padd(d.q, [1]))}${rt === '0' ? '' : T`,\ \text{reszta } ${rt}`}`, 'Pomyłka w wyrazie wolnym ilorazu.']],
      [...d.st, T`<b>Iloraz: $${qt}$${rt === '0' ? ', reszta $0$' : T`, reszta: $${rt}$`}.</b> Sprawdzenie: (dzielnik)$\cdot$(iloraz)$+$(reszta) daje dzielną.`]);
  }
  function genRem() {
    const z = rint(-3, 3) || 2, P = [rint(1, 3), rint(-5, 5), rint(-5, 5), rint(-6, 6)], r = pval(P, z);
    return it('', 'rem', T`Nie wykonując dzielenia, oblicz resztę z dzielenia wielomianów: $$(${ptex(P)}):(x${z > 0 ? '-' + z : '+' + -z})$$`, String(r),
      [[String(pval(P, -z)), T`Podstawiono $x=${-z}$ — reszta z dzielenia przez $x-a$ to $W(a)$, a tu $a=${z}$.`], [String(r + 1), 'Pomyłka rachunkowa przy podstawianiu.'], ['0', 'Reszta nie musi być zerem — policz $W(a)$.']],
      [T`Twierdzenie Bézouta: reszta z dzielenia $W(x)$ przez $x-a$ to $W(a)$. Tu $a=${z}$.`, T`$W(${z})=${P.map((c, i) => c + '\\cdot' + (z < 0 ? '(' + z + ')' : z) + '^{' + (P.length - 1 - i) + '}').join('+').replace(/\+-/g, '-')}=${r}$.`, T`<b>Reszta: $${r}$</b>`]);
  }
  function genRoots() {
    const r1 = rint(-3, 3) || 1, p = rint(-4, 4), q = rint(1, 6), P = pmul([1, -r1], [1, p, q]), disc = p * p - 4 * q;
    const rest = disc < 0 ? T`\text{brak innych pierwiastków rzeczywistych}` : disc === 0 ? String(-p / 2) : Number.isInteger(Math.sqrt(disc)) ? T`${(-p - Math.sqrt(disc)) / 2},\ ${(-p + Math.sqrt(disc)) / 2}` : T`\frac{${-p}-\sqrt{${disc}}}{2},\ \frac{${-p}+\sqrt{${disc}}}{2}`;
    return it('', 'roots', T`Wiedząc, że $${r1}$ jest pierwiastkiem wielomianu $W(x)=${ptex(P)}$, znajdź pozostałe pierwiastki.`, rest,
      [[disc < 0 ? '0' : T`\text{brak innych pierwiastków rzeczywistych}`, disc < 0 ? 'Zero nie jest pierwiastkiem — wyraz wolny jest niezerowy.' : 'Policz wyróżnik ilorazu — jest nieujemny.'], [String(-r1), 'Pierwiastek $-a$ to nie to samo co $a$.'], [T`${ptex([1, p, q])}`, 'To iloraz — jego pierwiastki trzeba jeszcze wyznaczyć.']],
      [T`Skoro $${r1}$ jest pierwiastkiem, $W(x)$ dzieli się przez $(x${r1 > 0 ? '-' + r1 : '+' + -r1})$: iloraz to $${ptex([1, p, q])}$.`, T`$\Delta=${p}^2-4\cdot${q}=${disc}$${disc < 0 ? ' $<0$ — brak pierwiastków rzeczywistych.' : '.'}`, T`<b>${disc < 0 ? 'Brak innych pierwiastków rzeczywistych.' : T`Pozostałe pierwiastki: $${rest}$.`}</b>`]);
  }
  function genRem2() { // reszta z dzielenia przez (x-a)(x-b)
    const a = rint(-3, 3), b = a + rint(1, 3), P = [rint(1, 3), rint(-3, 3), rint(-4, 4), rint(-4, 4), rint(-5, 5)], A1 = pval(P, a), B1 = pval(P, b), k = (B1 - A1) / (b - a), m = A1 - k * a;
    if (!Number.isInteger(k)) return genRem();
    const R2 = ptex([k, m]);
    return it('', 'rem2', T`Nie wykonując dzielenia, oblicz resztę z dzielenia wielomianów: $$(${ptex(P)}):(${a === 0 ? 'x' : '(' + lf(a) + ')'}${b === 0 ? 'x' : '(' + lf(b) + ')'})$$`, R2,
      [[ptex([m, k]), 'Zamienione współczynniki reszty $ax+b$.'], [ptex([k, m + 1]), 'Pomyłka przy rozwiązywaniu układu.'], [String(A1), 'Reszta z dzielenia przez wielomian stopnia 2 ma stopień co najwyżej 1 — szukamy $ax+b$.']],
      [T`Reszta ma postać $R(x)=px+q$, bo dzielnik ma stopień $2$. Z $W(x)=(x-${a})(x-${b})\cdot Q(x)+px+q$: $W(${a})=${a}p+q$, $W(${b})=${b}p+q$.`, T`$W(${a})=${A1}$, $W(${b})=${B1}$. Odejmując: $${b - a}p=${B1 - A1}$, czyli $p=${k}$, $q=${m}$.`, T`<b>Reszta: $${R2}$</b>`]);
  }

  const lf = r => (r === 0 ? 'x' : 'x' + (r > 0 ? '-' + r : '+' + -r));
  const frac = (n, d) => { if (d < 0) { n = -n; d = -d; } const g = A.gcd(Math.abs(n), d) || 1; n /= g; d /= g; return d === 1 ? String(n) : (n < 0 ? '-' : '') + T`\frac{${Math.abs(n)}}{${d}}`; };
  function genEq() {
    const pp = R.pick([1, 2, -1, -2, 3]), qq = R.pick([1, 2, 3]), m1 = pp * pp + 2 * qq, n1 = 2 * pp * qq, m2 = pp * pp - 2 * qq, n2 = -2 * pp * qq;
    const st = (m, n) => T`p=${pp},\ q=${qq},\ m=${m1},\ n=${n1}\quad\text{lub}\quad p=${pp},\ q=${-qq},\ m=${m2},\ n=${n2}`;
    return it('', 'eq', T`Wyznacz współczynniki $m,n,p,q$ tak, aby wielomiany $P(x)=x^4${2 * pp > 0 ? '+' : ''}${2 * pp}x^3+mx^2+nx+${qq * qq}$ i $Q(x)=(x^2+px+q)^2$ były równe.`, st(),
      [[T`p=${pp},\ q=${qq},\ m=${m1},\ n=${n1}\ \text{(tylko)}`, T`Z $q^2=${qq * qq}$ są dwie możliwości: $q=\pm${qq}$.`], [T`p=${2 * pp},\ q=${qq},\ m=${4 * pp * pp + 2 * qq},\ n=${4 * pp * qq}`, 'Przy $x^3$: $2p$ jest współczynnikiem — dzielimy go przez $2$.'], [T`p=${pp},\ q=${-qq},\ m=${pp * pp + 2 * qq},\ n=${n2}`, 'Przy $x^2$: $m=p^2+2q$ — dla ujemnego $q$ zmienia się znak.']],
      [T`$(x^2+px+q)^2=x^4+2px^3+(p^2+2q)x^2+2pqx+q^2$.`, T`Porównanie: $2p=${2 * pp}$, więc $p=${pp}$; $q^2=${qq * qq}$, więc $q=\pm${qq}$.`, T`$m=p^2+2q$, $n=2pq$: dla $q=${qq}$: $m=${m1}$, $n=${n1}$; dla $q=${-qq}$: $m=${m2}$, $n=${n2}$.`, T`<b>Dwa rozwiązania (patrz wyżej).</b>`]);
  }
  function genPar7() { // 2x^3+cx^2+ax+b = (x-r1)(2x-1)(x-r3)
    const r1 = rint(2, 5), r3 = rint(-3, 3) || 1, P = pmul(pmul([1, -r1], [2, -1]), [1, -r3]);
    return it('', 'par', T`Wielomian $W(x)=2x^3${P[1] < 0 ? '' : '+'}${P[1]}x^2+ax+b$ jest podzielny przez $x-${r1}$ oraz przez $2x-1$. Oblicz współczynniki $a,b$. Wyznacz trzeci dzielnik stopnia pierwszego tego wielomianu.`, T`a=${P[2]},\ b=${P[3]},\ \text{trzeci dzielnik: } ${lf(r3)}`,
      [[T`a=${P[2]},\ b=${P[3]},\ \text{trzeci dzielnik: } ${lf(-r3)}`, T`Sprawdź znak: $W(${r3})=0$.`], [T`a=${-P[2]},\ b=${-P[3]},\ \text{trzeci dzielnik: } ${lf(r3)}`, 'Błąd znaku przy rozwiązywaniu układu.'], [T`a=${P[2] + 2},\ b=${P[3] - 4},\ \text{trzeci dzielnik: } ${lf(r3 + 1)}`, 'Z $2x-1$ podstawiamy $x=\\frac12$.']],
      [T`$W(${r1})=0$ i $W\left(\frac12\right)=0$ — dwa równania liniowe na $a,b$.`, T`Rozwiązanie: $a=${P[2]}$, $b=${P[3]}$, czyli $W(x)=${ptex(P)}$.`, T`Dzielimy przez $(x-${r1})(2x-1)=${ptex(pmul([1, -r1], [2, -1]))}$: iloraz $${lf(r3)}$.`, T`<b>$a=${P[2]}$, $b=${P[3]}$, trzeci dzielnik $${lf(r3)}$</b>`]);
  }
  function genPar8() { // W = 2x^4 + a x^3 - b x^2 + c x + d, podzielny przez (x-r1)(x-r2)
    for (let t = 0; t < 200; t++) {
      const r1 = rint(1, 3), r2 = -rint(1, 2), c = rint(-4, 4), d = rint(-4, 4);
      // W(r) = 2r^4 + a r^3 - b r^2 + c r + d = 0 dla r1, r2 — układ na a, b
      const e = r => [r ** 3, -(r ** 2), -(2 * r ** 4 + c * r + d)], [a1, b1, c1] = e(r1), [a2, b2, c2] = e(r2), D = a1 * b2 - a2 * b1; if (!D) continue;
      const an = c1 * b2 - c2 * b1, bn = a1 * c2 - a2 * c1, at = frac(an, D), bt = frac(bn, D); if (Math.abs(an / D) > 20 || Math.abs(bn / D) > 20) continue;
      const tri = ptex(pmul([1, -r1], [1, -r2]));
      return it('', 'par', T`Dla jakich wartości parametrów $a$ i $b$ wielomian $W(x)=2x^4+ax^3-bx^2${c ? (c > 0 ? '+' : '') + c + 'x' : ''}${d ? (d > 0 ? '+' : '') + d : ''}$ jest podzielny przez $${tri}$?`, T`a=${at},\ b=${bt}`,
        [[T`a=${frac(-an, D)},\ b=${frac(-bn, D)}`, 'Błąd znaku przy rozwiązywaniu układu.'], [T`a=${bt},\ b=${at}`, 'Zamienione wartości $a$ i $b$.'], [T`a=${frac(an, 2 * D)},\ b=${frac(bn, 2 * D)}`, 'Pomyłka o czynnik $2$.']],
        [T`$${tri}=(${lf(r1)})(${lf(r2)})$, więc warunek: $W(${r1})=0$ i $W(${r2})=0$.`, T`$W(${r1})=0$: $${a1}a${b1 < 0 ? '' : '+'}${b1}b=${c1}$; $\ W(${r2})=0$: $${a2}a${b2 < 0 ? '' : '+'}${b2}b=${c2}$.`, T`Rozwiązujemy układ: <b>$a=${at}$, $b=${bt}$</b>.`]);
    }
  }
  function genVal() {
    const r1 = rint(-3, 3), r2 = r1 + rint(1, 4), u = rint(5, 9), v = [r1 - 1, r2 + 1, r1 + 1 === r2 ? r2 + 2 : r1 + 1].find(z => z !== r1 && z !== r2 && (z - r1) * (z - r2) !== 0);
    const N = (u - r1) * (u - r2), Dn = (v - r1) * (v - r2);
    return it('', 'val', T`Wielomian $W(x)=ax^2+bx+c$ ma pierwiastki ${r1} i ${r2}. Oblicz $\frac{W(${u})}{W(${v})}$.`, frac(N, Dn), [[frac(-N, Dn), 'Błąd znaku w jednym z czynników.'], [frac(Dn, N), 'Odwrócony ułamek.'], [T`\text{nie da się obliczyć bez } a`, 'Współczynnik $a$ się skraca.']],
      [T`$W(x)=a(x-${r1})(x-${r2})$.`.replace(/x--/g, 'x+'), T`$W(${u})=a\cdot${u - r1}\cdot${u - r2}=${N}a$, $\ W(${v})=a\cdot(${v - r1})\cdot(${v - r2})=${Dn}a$.`, T`<b>$\frac{W(${u})}{W(${v})}=${frac(N, Dn)}$</b>`]);
  }
  function gen120() {
    const n = rint(3, 12), w = n ** 5 - 5 * n ** 3 + 4 * n;
    return it('', 'roots', T`Oblicz $W(${n})$ dla $W(x)=x^5-5x^3+4x$ i podaj, ile razy $120$ mieści się w tym wyniku.`, String(w / 120), [[String(w / 120 + 1), 'Pomyłka o jeden — przelicz iloczyn.'], [String(w / 60), 'Podzielono przez $60$ zamiast $120$.'], [String(w), 'To $W(n)$ — trzeba jeszcze podzielić przez $120$.']],
      [T`$W(${n})=(${n}-2)(${n}-1)\cdot${n}\cdot(${n}+1)(${n}+2)=${n - 2}\cdot${n - 1}\cdot${n}\cdot${n + 1}\cdot${n + 2}=${w}$.`, T`<b>$${w}:120=${w / 120}$</b> — wynik całkowity, zgodnie z zadaniem.`]);
  }

  /* ---------- zadania ---------- */
  const W = {
    eq: [T`Dwa wielomiany są równe $\iff$ mają równe współczynniki przy tych samych potęgach.`, T`$(x^2+px+q)^2=x^4+2px^3+(p^2+2q)x^2+2pqx+q^2$.`],
    div: [T`Dzielenie pisemne: dzielimy wyraz wiodący przez wyraz wiodący dzielnika, mnożymy, odejmujemy — powtarzamy.`, T`$P=D\cdot Q+R$, gdzie $\deg R<\deg D$.`, T`Wzory skróconego mnożenia: $(a+b)^3=a^3+3a^2b+3ab^2+b^3$, $a^2-b^2=(a-b)(a+b)$.`],
    bez: [T`Twierdzenie Bézouta: reszta z dzielenia $W(x)$ przez $x-a$ jest równa $W(a)$.`, T`$W(x)$ dzieli się przez $x-a\iff W(a)=0$.`, T`Reszta z dzielenia przez wielomian stopnia $2$ ma postać $px+q$; dla $x^2-1$: $x^2\equiv1$, więc $x^{2k}\equiv1$.`],
    roots: [T`Jeśli $a$ jest pierwiastkiem, to $W(x)=(x-a)Q(x)$ — dzielimy i szukamy pierwiastków $Q$.`, T`Pierwiastek dwukrotny $a$: $(x-a)^2\mid W(x)$, równoważnie $W(a)=0$ i $W'(a)=0$.`, T`Trójmian: $\Delta=b^2-4ac$, $x=\frac{-b\pm\sqrt\Delta}{2a}$.`],
    par: [T`Podzielność przez $(x-a)(x-b)$ $\iff W(a)=0$ i $W(b)=0$ (dla $a\neq b$).`, T`$x^2-x-2=(x-2)(x+1)$; $2x-1=2\left(x-\frac12\right)$.`],
    rem: [T`$W(x)=(x-1)(x+2)(x-3)\cdot Q(x)+R(x)$, $\deg R\leqslant2$.`, T`Wstawiając $x=1,-2,3$: $R(1)=W(1)$, $R(-2)=W(-2)$, $R(3)=W(3)$.`],
    val: [T`Wielomian kwadratowy o pierwiastkach $x_1,x_2$: $W(x)=a(x-x_1)(x-x_2)$.`],
    n120: [T`$x^5-5x^3+4x=x(x^2-1)(x^2-4)=(x-2)(x-1)x(x+1)(x+2)$.`, T`Wśród $k$ kolejnych liczb całkowitych jedna dzieli się przez $k$; iloczyn $5$ kolejnych dzieli się przez $5!=120$.`],
  };
  const ord = (label, q, steps, extra, gk) => ({ label, type: 'order', gk, q, order: { steps, extra } });

  A.addList({
    num: 14, id: 'p4', subject: 'pro', title: 'Lista 4', name: 'Dzielenie wielomianów', hue: 'p4',
    blurb: 'Równość wielomianów, dzielenie pisemne, twierdzenie Bézouta, reszty, pierwiastki i parametry.',
    tasks: [
      { id: 'P4.1', name: 'Równość wielomianów', statement: T`Wyznacz współczynniki $m,n,p,q$ tak, aby wielomiany $P(x)=x^4+2x^3+mx^2+nx+1$ i $Q(x)=(x^2+px+q)^2$ były równe.`, wzory: W.eq, gen: genEq,
        items: [it('1.', 'eq', '', T`p=1,\ q=1,\ m=3,\ n=2\quad\text{lub}\quad p=1,\ q=-1,\ m=-1,\ n=-2`,
          [[T`p=1,\ q=1,\ m=3,\ n=2\ \text{(tylko)}`, 'Z $q^2=1$ są dwie możliwości: $q=1$ i $q=-1$.'], [T`p=2,\ q=1,\ m=6,\ n=4`, 'Przy $x^3$: $2p=2$, więc $p=1$, nie $2$.'], [T`p=1,\ q=-1,\ m=1,\ n=-2`, 'Przy $x^2$: $m=p^2+2q=1-2=-1$.']],
          [T`Rozwijamy: $Q(x)=(x^2+px+q)^2=x^4+2px^3+(p^2+2q)x^2+2pqx+q^2$.`, T`Porównujemy współczynniki z $P(x)$: przy $x^3$: $2p=2$; przy $x^2$: $p^2+2q=m$; przy $x$: $2pq=n$; wyraz wolny: $q^2=1$.`, T`Stąd $p=1$, a $q=1$ lub $q=-1$.`, T`Dla $q=1$: $m=1+2=3$, $n=2$. Dla $q=-1$: $m=1-2=-1$, $n=-2$.`, T`<b>$(m,n,p,q)=(3,2,1,1)$ lub $(-1,-2,1,-1)$.</b>`])] },
      { id: 'P4.2', name: 'Dzielenie wielomianów', statement: S(T`Wykonaj dzielenie wielomianów:`, [['(a)', T`$\left((a-3b)(a+3b)-\frac16(2a-1{,}5b)(3a+6b)\right):\left(-\frac14b\right)$,`], ['(b)', T`$(x^3+4x^2+x-6):(x+2)$,`], ['(c)', T`$(6a^3+5a^2b-13ab^2-12b^3):(3a+4b)$,`], ['(d)', T`$(8x^3+12x^2y+6xy^2+y^3):(2x+y)$,`], ['(e)', T`$(x^5+2x^3-2x^2+x-2):(x^2+x+2)$,`], ['(f)', T`$(x^3+5x^2-x+30):(x^2-x+5)$.`]]), wzory: W.div, gen: genDiv,
        items: [
          it('(a)', 'div', '', T`5a+30b`, [[T`-5a-30b`, 'Dzielenie przez liczbę ujemną $-\\frac14b$ zmienia znak.'], [T`5a+30b^2`, 'Dzielimy też $b^2$ przez $b$.'], [T`\frac{5}{16}ab+\frac{15}{8}b^2`, 'To dzielna pomnożona przez $-\\frac14b$ — a trzeba przez nią podzielić.']],
            [T`$(a-3b)(a+3b)=a^2-9b^2$.`, T`$(2a-1{,}5b)(3a+6b)=6a^2+12ab-4{,}5ab-9b^2=6a^2+7{,}5ab-9b^2$, a $\frac16$ z tego to $a^2+1{,}25ab-1{,}5b^2$.`, T`Różnica: $a^2-9b^2-a^2-1{,}25ab+1{,}5b^2=-1{,}25ab-7{,}5b^2$.`, T`Dzielenie przez $-\frac14b$ to mnożenie przez $-\frac4b$: $(-1{,}25ab-7{,}5b^2)\cdot\left(-\frac4b\right)=5a+30b$.`, T`<b>$5a+30b$</b>`]),
          ...[['(b)', [1, 4, 1, -6], [1, 2]], ['(e)', [1, 0, 2, -2, 1, -2], [1, 1, 2]], ['(f)', [1, 5, -1, 30], [1, -1, 5]]].map(([l, P, D]) => { const d = divSteps(P, D), qt = ptex(d.q);
            return it(l, 'div', '', T`${qt}${ptex(d.r) === '0' ? '' : T`,\ \text{reszta } ${ptex(d.r)}`}`, [[ptex(d.q.map((c, i) => (i === d.q.length - 1 ? -c : c))), 'Błąd znaku przy odejmowaniu w ostatnim kroku.'], [ptex(padd(d.q, [0, 1])), 'Pomyłka w jednym ze współczynników ilorazu — przelicz odejmowanie.'], [T`${qt},\ \text{reszta } 1`, 'Reszta wychodzi $0$ — sprawdź ostatnie odejmowanie.']],
              [...d.st, T`<b>Iloraz: $${qt}$, reszta $${ptex(d.r)}$.</b>`]); }),
          it('(c)', 'div', '', T`2a^2-ab-3b^2`, [[T`2a^2+ab-3b^2`, 'Błąd znaku przy drugim wyrazie ilorazu.'], [T`2a^2-ab+3b^2`, 'Błąd znaku przy ostatnim wyrazie.'], [T`3a^2-ab-3b^2`, '$6a^3:3a=2a^2$.']],
            [T`$6a^3:3a=2a^2$; $2a^2(3a+4b)=6a^3+8a^2b$; zostaje $-3a^2b-13ab^2-12b^3$.`, T`$-3a^2b:3a=-ab$; $-ab(3a+4b)=-3a^2b-4ab^2$; zostaje $-9ab^2-12b^3$.`, T`$-9ab^2:3a=-3b^2$; $-3b^2(3a+4b)=-9ab^2-12b^3$; reszta $0$.`, T`<b>$2a^2-ab-3b^2$</b>`]),
          it('(d)', 'div', '', T`4x^2+4xy+y^2`, [[T`4x^2+2xy+y^2`, 'Sprawdź: $(2x+y)^2=4x^2+4xy+y^2$.'], [T`2x^2+4xy+y^2`, '$8x^3:2x=4x^2$.'], [T`4x^2-4xy+y^2`, 'Błąd znaku.']],
            [T`Dzielna to rozwinięty sześcian sumy: $8x^3+12x^2y+6xy^2+y^3=(2x)^3+3(2x)^2y+3(2x)y^2+y^3=(2x+y)^3$.`, T`Zatem $(2x+y)^3:(2x+y)=(2x+y)^2$.`, T`<b>$4x^2+4xy+y^2$</b>`]),
        ].sort((p, q) => p.label.localeCompare(q.label)) },
      { id: 'P4.3', name: 'Reszta bez dzielenia', statement: S(T`Nie wykonując dzielenia, oblicz resztę z dzielenia wielomianów:`, [['(a)', T`$(x^3-5x^2+6x+1):(x-3)$,`], ['(b)', T`$(3x^3+5x^2+2x-6):(x-1)$,`], ['(c)', T`$(x^{10}+x^4+x^2+x+1):(x^2-1)$,`], ['(d)', T`$(2x^5+3x^4-x^3+3x-1):((x-1)(x+2))$.`]]), wzory: W.bez, gen: gk => (gk === 'rem2' ? genRem2() : genRem()),
        items: [
          it('(a)', 'rem', '', '1', [['-1', 'Przelicz $W(3)=27-45+18+1$.'], ['0', 'Reszta to $W(3)$, a $W(3)\\neq0$.'], ['-65', 'Podstawiono $x=-3$ — dla $x-3$ podstawiamy $x=3$.']], [T`Bézout: reszta z dzielenia przez $x-3$ to $W(3)$.`, T`$W(3)=27-45+18+1=1$.`, T`<b>Reszta: $1$</b>`]),
          it('(b)', 'rem', '', '4', [['-6', 'To $W(0)$ — podstawiamy $x=1$.'], ['0', '$W(1)\\neq0$.'], ['-4', 'Przelicz: $3+5+2-6$.']], [T`Reszta z dzielenia przez $x-1$ to $W(1)$.`, T`$W(1)=3+5+2-6=4$.`, T`<b>Reszta: $4$</b>`]),
          it('(c)', 'rem2', '', T`x+4`, [[T`5`, 'Reszta z dzielenia przez wielomian stopnia 2 może zawierać $x$ — nie redukuj $x$.'], [T`x+5`, 'Wyrazów stałych po redukcji jest $4$: $x^{10}\\to1$, $x^4\\to1$, $x^2\\to1$ i $1$.'], [T`4x+1`, 'Zamienione współczynniki.']],
            [T`Modulo $x^2-1$ mamy $x^2\equiv1$, więc $x^{10}=(x^2)^5\equiv1$, $x^4\equiv1$, $x^2\equiv1$.`, T`$x^{10}+x^4+x^2+x+1\equiv1+1+1+x+1=x+4$ — to już stopień $<2$.`, T`(Inaczej: $R(x)=px+q$, $W(1)=5=p+q$, $W(-1)=3=-p+q$, więc $p=1$, $q=4$.)`, T`<b>Reszta: $x+4$</b>`]),
          it('(d)', 'rem2', '', T`7x-1`, [[T`-x+7`, 'Zamienione współczynniki reszty.'], [T`6`, 'Reszta z dzielenia przez wielomian stopnia 2 ma postać $px+q$, nie liczba.'], [T`7x+1`, 'Błąd znaku przy wyrazie wolnym: $q=6-7$.']],
            [T`Dzielnik ma stopień $2$, więc reszta to $R(x)=px+q$ i $W(x)=(x-1)(x+2)Q(x)+px+q$.`, T`$W(1)=2+3-1+3-1=6=p+q$; $\ W(-2)=-64+48+8-6-1=-15=-2p+q$.`, T`Odejmujemy: $3p=21$, $p=7$, $q=-1$.`, T`<b>Reszta: $7x-1$</b>`]),
        ] },
      { id: 'P4.4', name: 'Podzielność przez x−1', statement: T`Nie wykonując dzielenia, wykaż, że wielomian $P(x)=2x^4+5x^3-7x^2+18x-18$ jest podzielny przez $Q(x)=x-1$.`, wzory: W.bez, gen: genRem,
        items: [
          it('P(1)', 'rem', T`Oblicz $P(1)$ — od tego zależy podzielność przez $x-1$.`, '0', [['10', 'Wyraz wolny to $-18$: $2+5-7+18-18$.'], ['-36', 'Podstawiono $x=-1$ — dla $x-1$ podstawiamy $x=1$.'], ['36', 'Błąd znaku przy wyrazie wolnym.']],
            [T`Twierdzenie Bézouta: $x-1\mid P(x)\iff P(1)=0$.`, T`$P(1)=2\cdot1+5\cdot1-7\cdot1+18\cdot1-18=2+5-7+18-18$.`, T`<b>$P(1)=0$</b> — więc $P(x)$ dzieli się przez $x-1$.`]),
          ord('dowód', T`Ułóż dowód, że $P(x)=2x^4+5x^3-7x^2+18x-18$ jest podzielny przez $x-1$.`, [T`Z twierdzenia Bézouta: $Q(x)=x-1$ dzieli $P(x)$ wtedy i tylko wtedy, gdy $P(1)=0$.`, T`Liczymy $P(1)=2+5-7+18-18$.`, T`$P(1)=0$, więc $x-1\mid P(x)$ — bez wykonywania dzielenia. $\blacksquare$`], [T`$P(-1)=0$, więc $x-1\mid P(x)$.`], 'rem'),
        ] },
      { id: 'P4.5', name: 'Pozostałe pierwiastki', statement: T`Wiedząc, że 2 jest pierwiastkiem wielomianu $W(x)=x^3+2x^2-3x-10$, znajdź pozostałe pierwiastki.`, wzory: W.roots, gen: genRoots,
        items: [it('5.', 'roots', '', T`\text{brak innych pierwiastków rzeczywistych (w }\mathbb C\text{: }-2\pm i)`, [[T`-2,\ 5`, 'Iloraz to $x^2+4x+5$ — sprawdź jego wyróżnik.'], [T`-2`, '$x=-2$ daje $W(-2)=-8+8+6-10=-4\\neq0$.'], [T`1,\ 5`, 'Pierwiastki ilorazu liczymy z wyróżnika, a nie z wyrazu wolnego.']],
          [T`$W(x)$ dzieli się przez $x-2$: iloraz $x^2+4x+5$ (np. schemat Hornera: $1,\ 2+2=4,\ -3+8=5,\ -10+10=0$).`, T`$\Delta=16-20=-4<0$ — brak pierwiastków rzeczywistych.`, T`<b>Innych pierwiastków rzeczywistych nie ma</b> (w liczbach zespolonych: $-2\pm i$).`])] },
      { id: 'P4.6', name: 'Pierwiastek dwukrotny', statement: T`Liczba 3 jest dwukrotnym pierwiastkiem wielomianu $W(x)=x^4-3x^3+ax^2+bx-18$. Znajdź pozostałe pierwiastki wielomianu.`, wzory: W.roots, gen: genRoots,
        items: [it('6.', 'roots', '', T`\frac{-3-\sqrt{17}}{2},\ \frac{-3+\sqrt{17}}{2}`, [[T`\frac{3-\sqrt{17}}{2},\ \frac{3+\sqrt{17}}{2}`, 'Błąd znaku przy $p$: iloraz to $x^2+3x-2$.'], [T`-2,\ 1`, 'Iloraz to $x^2+3x-2$, nie $x^2+x-2$.'], [T`3`, '3 jest już policzone (dwukrotnie) — pytamy o pozostałe.']],
          [T`Dwukrotny pierwiastek: $W(3)=0$ i $W'(3)=0$. $W(3)=81-81+9a+3b-18=0$, czyli $3a+b=6$.`, T`$W'(x)=4x^3-9x^2+2ax+b$, $W'(3)=108-81+6a+b=0$, czyli $6a+b=-27$. Stąd $a=-11$, $b=39$.`, T`$W(x)=(x-3)^2(x^2+3x-2)$ — porównaj współczynniki: $(x^2-6x+9)(x^2+px+q)$ daje $p=3$, $q=-2$.`, T`$x^2+3x-2=0$: $\Delta=9+8=17$, $x=\frac{-3\pm\sqrt{17}}{2}$.`, T`<b>Pozostałe pierwiastki: $\frac{-3\pm\sqrt{17}}{2}$</b>`])] },
      { id: 'P4.7', name: 'Dzielniki i parametry', statement: T`Wielomian $W(x)=2x^3-15x^2+ax+b$ jest podzielny przez $x-4$ oraz przez $2x-1$. Oblicz współczynniki $a,b$. Wyznacz trzeci dzielnik stopnia pierwszego tego wielomianu.`, wzory: W.par, gen: genPar7,
        items: [it('7.', 'par', '', T`a=31,\ b=-12,\ \text{trzeci dzielnik: } x-3`, [[T`a=31,\ b=-12,\ \text{trzeci dzielnik: } x+3`, 'Sprawdź: $W(3)=54-135+93-12=0$.'], [T`a=-31,\ b=12,\ \text{trzeci dzielnik: } x-3`, 'Błąd znaku przy rozwiązywaniu układu.'], [T`a=7,\ b=84,\ \text{trzeci dzielnik: } x-2`, 'Z $2x-1$ podstawiamy $x=\\frac12$, nie $x=1$.']],
          [T`$W(4)=128-240+4a+b=0$, czyli $4a+b=112$.`, T`$2x-1\mid W\iff W\left(\frac12\right)=0$: $\frac14-\frac{15}{4}+\frac a2+b=0$, po pomnożeniu przez $4$: $2a+4b=14$, czyli $a+2b=7$.`, T`Z pierwszego $b=112-4a$; wstawiamy: $a+224-8a=7$, $a=31$, $b=-12$.`, T`$W(x)=2x^3-15x^2+31x-12=(x-4)(2x-1)(x-3)$ — porównaj: $(x-4)(2x-1)=2x^2-9x+4$, a $2x^3:2x^2=x$, wyraz wolny $-12:4=-3$.`, T`<b>$a=31$, $b=-12$, trzeci dzielnik: $x-3$</b>`])] },
      { id: 'P4.8', name: 'Podzielność przez trójmian', statement: T`Dla jakich wartości parametrów $a$ i $b$ wielomian $W(x)=2x^4+ax^3-bx^2+2x-2$ jest podzielny przez $x^2-x-2$?`, wzory: W.par, gen: genPar8,
        items: [it('8.', 'par', '', T`a=-\frac72,\ b=\frac32`, [[T`a=\frac72,\ b=-\frac32`, 'Błąd znaku — sprawdź $W(-1)=2-a-b-2-2$.'], [T`a=-\frac32,\ b=\frac72`, 'Zamienione wartości $a$ i $b$.'], [T`a=-7,\ b=3`, 'Zapomniano podzielić przez $2$ (z $6a=-21$).']],
          [T`$x^2-x-2=(x-2)(x+1)$, więc warunek: $W(2)=0$ i $W(-1)=0$.`, T`$W(2)=32+8a-4b+4-2=0$, czyli $8a-4b=-34$, $4a-2b=-17$.`, T`$W(-1)=2-a-b-2-2=0$, czyli $a+b=-2$.`, T`Z drugiego $b=-2-a$; wstawiamy: $4a+4+2a=-17$, $a=-\frac72$, $b=\frac32$.`, T`<b>$a=-\frac72$, $b=\frac32$</b>`])] },
      { id: 'P4.9', name: 'Reszta z trzech reszt', statement: T`Wielomian $W(x)$ przy dzieleniu przez dwumiany $(x-1)$, $(x+2)$, $(x-3)$ daje reszty równe odpowiednio 5, 2, 27. Wyznacz resztę z dzielenia tego wielomianu przez $(x-1)(x+2)(x-3)$.`, wzory: W.rem, gen: genRem2,
        items: [it('9.', 'rem2', '', T`2x^2+3x`, [[T`2x^2+3x+1`, 'Wyraz wolny wychodzi $0$: $R(1)=2+3+c=5$.'], [T`3x^2+2x`, 'Zamienione współczynniki.'], [T`5x+2`, 'Reszta ma stopień do $2$ — szukamy $px^2+qx+r$.']],
          [T`Dzielnik ma stopień $3$, więc reszta to $R(x)=px^2+qx+r$ i $W(1)=R(1)$, $W(-2)=R(-2)$, $W(3)=R(3)$.`, T`$p+q+r=5$, $4p-2q+r=2$, $9p+3q+r=27$.`, T`Odejmując pierwsze: $3p-3q=-3$ i $8p+2q=22$, czyli $p-q=-1$ i $4p+q=11$; stąd $p=2$, $q=3$, $r=0$.`, T`<b>Reszta: $2x^2+3x$</b>`])] },
      { id: 'P4.10', name: 'Iloraz wartości', statement: T`Wielomian $W(x)=ax^2+bx+c$ ma pierwiastki 2 i 4. Oblicz $\frac{W(8)}{W(3)}$.`, wzory: W.val, gen: genVal,
        items: [it('10.', 'val', '', '-24', [['24', 'Znak: $W(3)=a\\cdot1\\cdot(-1)<0$ przy $a>0$.'], ['-8', 'Policz $W(8)=a\\cdot6\\cdot4$.'], [T`\text{nie da się obliczyć bez } a`, 'Współczynnik $a$ się skraca.']],
          [T`$W(x)=a(x-2)(x-4)$ dla pewnego $a\neq0$.`, T`$W(8)=a\cdot6\cdot4=24a$, $\ W(3)=a\cdot1\cdot(-1)=-a$.`, T`<b>$\frac{W(8)}{W(3)}=\frac{24a}{-a}=-24$</b>`])] },
      { id: 'P4.11', name: 'Podzielność przez 120', statement: T`Uzasadnij, że dla dowolnej liczby naturalnej $n$ wartość wielomianu $W(x)=x^5-5x^3+4x$ jest liczbą podzielną przez 120.`, wzory: W.n120, gen: gen120,
        items: [ord('dowód', 'Ułóż uzasadnienie.', [T`Rozkładamy: $x^5-5x^3+4x=x(x^4-5x^2+4)=x(x^2-1)(x^2-4)$.`, T`$=(x-2)(x-1)x(x+1)(x+2)$ — iloczyn pięciu kolejnych liczb całkowitych.`, T`Wśród pięciu kolejnych liczb jest liczba podzielna przez $5$, przez $4$, przez $3$ i jeszcze jedna parzysta (inna niż podzielna przez $4$).`, T`Zatem iloczyn dzieli się przez $5\cdot4\cdot3\cdot2=120$. $\blacksquare$`], [T`Iloczyn pięciu kolejnych liczb dzieli się przez $5^2$.`], 'roots')] },
    ],
  });
})();
