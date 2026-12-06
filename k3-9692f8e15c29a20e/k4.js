/* Kolokwium 3 — 9 zadań z kolokwium: liczby zespolone, układy równań, płaszczyzna, parametr k, proste.
   Zadania 6, 8, 9 korzystają z generatorów z poprzedniej aplikacji (k1.js, k2.js). */
(function () {
  'use strict';
  const A = AQ, K = A.K, { T, R, Q, qt, par, qadd, sqf, sqrtTex, rsTex, V, vt, M, mk, mkMulti, retry, linTex } = K;
  const Z = A.Z, C = A.C.C;
  const sqrtInt = n => { if (n < 0) return null; const r = Math.round(Math.sqrt(n)); return r * r === n ? r : null; };
  const cT = (re, im) => A.niceC(C(re, im));
  const sgnT = s => (/^-/.test(s) ? s : '+' + s);
  const vm = m => T`\begin{vmatrix}${m.map(r => r.join('&')).join('\\\\')}\end{vmatrix}`;
  const bm = m => T`\begin{bmatrix}${m.map(r => r.join('&')).join('\\\\')}\end{bmatrix}`;
  const sum3 = a => a.reduce((x, y) => x + y, 0);
  // pełny rachunek Sarrusa: |…| = (a+b+c) − (d+e+f) = …
  function sarrusLine(m, name = 'W') {
    const s = K.sarrusTex(m), p = sum3(s.vp), n = sum3(s.vm);
    return { d: p - n, tex: T`\begin{aligned}${name}&=${vm(m)}\\&=${s.plus.join('+')}\\&\quad-\left(${s.minus.join('+')}\right)\\&=${p}-${par(String(n))}=${p - n}\end{aligned}` };
  }

  /* ========== 1. Równanie kwadratowe z liczbami zespolonymi ========== */
  // z² + b z + c = 0; Δ = p + q i, √Δ = ±(x + y i), x² = X, y² = Y (całkowite)
  function half(sg, X) { // sg·√X / 2 → {rat, tex}
    const r = sqrtInt(X);
    if (r !== null) return { rat: Q(sg * r, 2) };
    return { tex: rsTex(sg, 2, X) };
  }
  function rootTex(re0, sx, X, sy, Y) { // re0 + sx·√X/2 + (sy·√Y/2) i
    const h = half(sx, X), g = half(sy, Y);
    let re;
    if (h.rat) re = qt(qadd(Q(re0), h.rat));
    else re = (re0 ? re0 + sgnT(h.tex) : h.tex);
    let im;
    if (g.rat) { const v = g.rat; im = v[0] === 0 ? '' : v[1] === 1 && Math.abs(v[0]) === 1 ? (v[0] < 0 ? '-' : '') : qt(v); }
    else im = g.tex;
    if (g.rat && g.rat[0] === 0) return re;
    if (re === '0') return im + 'i';
    return re + sgnT(im) + 'i';
  }
  function cquadItem(b, c, Dl) {
    const [p, q] = Dl, mod = sqrtInt(p * p + q * q), X = (mod + p) / 2, Y = (mod - p) / 2, s = q > 0 ? 1 : -1;
    const x0 = sqrtTex(X), y0 = sqrtTex(Y), wT = T`${x0}${s > 0 ? '+' : '-'}${y0 === '1' ? '' : y0}i`;
    const eq = T`z^2${b ? (b > 0 ? '+' : '-') + (Math.abs(b) === 1 ? '' : Math.abs(b)) + 'z' : ''}${sgnT(Z.tex(c[0], c[1]).replace(/ /g, ''))}=0`;
    const z1 = rootTex(-b / 2, -1, X, -s, Y), z2 = rootTex(-b / 2, 1, X, s, Y);
    const set = (u, v) => T`z_1=${u},\quad z_2=${v}`;
    const m4c = [-4 * c[0], -4 * c[1]];
    const steps = [
      T`To zwykłe równanie kwadratowe $az^2+bz+c=0$, tylko $c$ jest liczbą zespoloną. Tu $a=1$, $b=${b}$, $c=${Z.tex(...c)}$. Liczymy deltę jak w liceum:`,
      T`$\Delta=b^2-4ac=${par(String(b))}^2-4\cdot${Z.ptex(...c)}=${b * b}${sgnT(Z.tex(...m4c).replace(/ /g, ''))}=${Z.tex(p, q)}$.`,
      T`Teraz potrzebujemy „pierwiastka” z $\Delta$, czyli liczby $w=x+yi$, dla której $w^2=\Delta$. Ponieważ $(x+yi)^2=x^2-y^2+2xyi$, porównujemy części: $x^2-y^2=${p}$, $\ 2xy=${q}$. Dodatkowo moduły: $x^2+y^2=|\Delta|=\sqrt{${par(String(p))}^2+${par(String(q))}^2}=${mod}$.`,
      T`Dodajemy stronami pierwsze i trzecie równanie: $2x^2=${mod}${sgnT(String(p))}=${mod + p}$, więc $x^2=${X}$, $x=\pm${x0}$. Odejmując: $2y^2=${mod - p}$, $y^2=${Y}$, $y=\pm${y0}$.`,
      T`Znak: $2xy=${q}${q > 0 ? '>' : '<'}0$, więc $x$ i $y$ mają ${q > 0 ? 'ten sam znak' : 'przeciwne znaki'}. Zatem $w=\pm\left(${wT}\right)$. Sprawdzenie: $(${wT})^2=${Z.tex(p, q)}$ ✓.`,
      T`Ze wzoru $z_{1,2}=\dfrac{-b\pm w}{2}$: $\ z_1=\dfrac{${-b}-(${wT})}{2}=${z1}$, $\ z_2=\dfrac{${-b}+${wT}}{2}=${z2}$.`,
    ];
    const zb1 = rootTex(b / 2, -1, X, -s, Y), zb2 = rootTex(b / 2, 1, X, s, Y);
    const zc1 = rootTex(-b / 2, -1, X, s, Y), zc2 = rootTex(-b / 2, 1, X, -s, Y);
    const zd1 = rootTex(-b / 2, -1, 4 * X, -s, 4 * Y), zd2 = rootTex(-b / 2, 1, 4 * X, s, 4 * Y);
    return mkMulti({ gk: 'cq', q: T`Rozwiąż równanie $${eq}$ w zbiorze liczb zespolonych.`,
      parts: [{ label: '\\Delta', tex: Z.tex(p, q), wrong: [[Z.tex(b * b + 4 * c[0], 4 * c[1]), 'To $b^2-4ac$ — minus przed $4ac$.'], [Z.tex(p, -q), 'Pilnuj znaku przy części urojonej.'], [Z.tex(-b * b - 4 * c[0], -4 * c[1]), 'Kwadrat liczby jest dodatni: $b^2\\geq0$.']] },
        { label: 'z_1,\\ z_2', tex: set(z1, z2), wrong: [[set(zc1, zc2), 'Znak w $w$: gdy $2xy' + (q > 0 ? '>' : '<') + '0$, to $x$ i $y$ mają ' + (q > 0 ? 'ten sam znak.' : 'przeciwne znaki.')], [set(zb1, zb2), 'We wzorze jest $-b$, a nie $b$.'], [set(zd1, zd2), 'Na końcu trzeba jeszcze podzielić przez $2a=2$.']] }],
      steps });
  }

  /* ========== 2. Pierwiastek n-tego stopnia z liczby zespolonej ========== */
  const angT = a => { a = Q(a[0], a[1]); if (!a[0]) return '0'; const n = a[0] === 1 ? '' : a[0] === -1 ? '-' : a[0]; return a[1] === 1 ? n + '\\pi' : T`\frac{${n}\pi}{${a[1]}}`; };
  const angV = a => (Math.PI * a[0]) / a[1];
  function crootItem(n, m, th0) { // pierwiastek główny: m(cos th0 + i sin th0), th0 = [p,q] (·π)
    const Rr = m ** n, psi = Q((n * th0[0]) % (2 * th0[1]), th0[1]);
    const re = Rr * Math.cos(angV(psi)), im = Rr * Math.sin(angV(psi));
    const wT = cT(re, im), reT = cT(re, 0), imT = cT(im, 0);
    const sq = v => qt(Q(Math.round(4 * v * v), 4));
    const roots = [], rootSteps = [];
    for (let k = 0; k < n; k++) {
      const a = Q(psi[0] + 2 * k * psi[1], psi[1] * n), v = angV(a), z = cT(m * Math.cos(v), m * Math.sin(v));
      roots.push(z);
      rootSteps.push(T`$k=${k}$: $\ z_${k}=${m === 1 ? '' : m}\left(\cos ${angT(a)}+i\sin ${angT(a)}\right)=${m === 1 ? '' : m + '\\left(' + cT(Math.cos(v), Math.sin(v)) + '\\right)='}${z}$`);
    }
    const setT = arr => arr.map((z, k) => T`z_${k}=${z}`).join(',\\quad ');
    const alt = f => setT([...Array(n)].map((_, k) => { const v = f(k); return cT(v[0], v[1]); }));
    const steps = [
      T`Pierwiastki z liczby zespolonej liczymy w postaci trygonometrycznej. Najpierw zamieniamy $w=${wT}$ na $w=|w|(\cos\psi+i\sin\psi)$.`,
      T`Moduł: $|w|=\sqrt{${re ? '(' + reT + ')^2' : '0^2'}+${im ? '(' + imT + ')^2' : '0^2'}}=\sqrt{${sq(re)}+${sq(im)}}=\sqrt{${Rr * Rr}}=${Rr}$.`,
      T`Kąt: $\cos\psi=\dfrac{${reT}}{${Rr}}=${cT(re / Rr, 0)}$, $\ \sin\psi=\dfrac{${imT}}{${Rr}}=${cT(im / Rr, 0)}$, więc $\psi=${angT(psi)}$ (kąt z tabelki wartości; ćwiartkę odczytujemy ze znaków $\cos$ i $\sin$).`,
      T`Wzór: $z_k=\sqrt[${n}]{|w|}\left(\cos\dfrac{\psi+2k\pi}{${n}}+i\sin\dfrac{\psi+2k\pi}{${n}}\right)$, $k=0,\ldots,${n - 1}$. Tu $\sqrt[${n}]{${Rr}}=${m}$, a kolejne kąty różnią się o $\frac{2\pi}{${n}}${n === 4 ? '=\\frac{\\pi}{2}' : ''}$.`,
      ...rootSteps,
      T`Wynik: ${n} pierwiastki, rozłożone co $${angT(Q(2, n))}$ na okręgu o promieniu $${m}$.`,
    ];
    const th = k => angV(Q(psi[0] + 2 * k * psi[1], psi[1] * n));
    return mk({ gk: 'cr', q: T`Oblicz $\sqrt[${n}]{${wT}}$ (wszystkie pierwiastki).`, tex: setT(roots),
      wrong: [[alt(k => [Rr * Math.cos(th(k)), Rr * Math.sin(th(k))]), 'Moduł też pierwiastkujemy: $\\sqrt[' + n + ']{' + Rr + '}=' + m + '$.'],
        [alt(k => { const v = angV(psi) + (2 * k * Math.PI) / n; return [m * Math.cos(v), m * Math.sin(v)]; }), 'Cały kąt $\\psi+2k\\pi$ dzielimy przez $' + n + '$ — także $\\psi$.'],
        [alt(k => { const v = -angV(psi) / n + (2 * k * Math.PI) / n; return [m * Math.cos(v), m * Math.sin(v)]; }), 'Zły kąt $\\psi$ — sprawdź znak $\\sin\\psi$ (ćwiartkę).']],
      steps });
  }

  /* ========== 3. Cramer i macierz odwrotna ========== */
  const X3 = ['x_1', 'x_2', 'x_3'];
  function cramerItem(m, b) {
    const W = M.det3(m), Ws = [0, 1, 2].map(j => sarrusLine(M.col(m, j, b), 'W_' + (j + 1)));
    const x = Ws.map(w => Q(w.d, W)), cof = M.cof(m), adj = M.T(cof);
    const pre = W === 1 ? '' : W === -1 ? '-' : (W < 0 ? '-' : '') + T`\frac{1}{${Math.abs(W)}}`;
    const invT = mm => pre + bm(mm);
    const xT = T`(${x.map(qt).join(',\\ ')})`;
    const minors = [0, 1, 2].map(i => [0, 1, 2].map(j => T`A_{${i + 1}${j + 1}}=${(i + j) % 2 ? '-' : '+'}${vm(M.minor(m, i, j))}=${cof[i][j]}`).join('\\\\')).map(r => r.replace(/A_\{/g, '&A_{')).join('\\\\');
    const prod = adj.map(r => r.map((a, k) => par(String(a)) + '\\cdot' + par(String(b[k]))).join('+'));
    const steps = [
      T`Zapisujemy układ jako $AX=B$: $\ A=${bm(m)}$, $\ B=${bm(b.map(v => [v]))}$.`,
      T`<b>Metoda Cramera.</b> Wyznacznik główny (Sarrus): $$${sarrusLine(m).tex}$$ $W\neq0$, więc jest dokładnie jedno rozwiązanie.`,
      ...Ws.map((w, j) => T`$W_${j + 1}$ — w $${j + 1}$. kolumnie wpisujemy $B$: $$${w.tex}$$`),
      T`$x_1=\dfrac{W_1}{W}=\dfrac{${Ws[0].d}}{${W}}=${qt(x[0])}$, $\ x_2=\dfrac{W_2}{W}=\dfrac{${Ws[1].d}}{${W}}=${qt(x[1])}$, $\ x_3=\dfrac{W_3}{W}=\dfrac{${Ws[2].d}}{${W}}=${qt(x[2])}$.`,
      T`<b>Metoda macierzy odwrotnej:</b> $X=A^{-1}B$, gdzie $A^{-1}=\frac{1}{\det A}\left(A^D\right)^T$. Liczymy 9 dopełnień — zakrywamy wiersz i kolumnę danego wyrazu, liczymy wyznacznik $2\times2$, znak „w szachownicę”: $$\begin{aligned}${minors}\end{aligned}$$`,
      T`$A^D=${bm(cof)}$, po transpozycji (wiersze ↔ kolumny) i podzieleniu przez $\det A=${W}$: $\ A^{-1}=${invT(adj)}$.`,
      T`$$\begin{aligned}X=A^{-1}B&=${pre}${bm(prod.map(r => [r]))}\\&=${pre}${bm(adj.map(r => [V.dot(r, b)]))}=${bm(x.map(v => [qt(v)]))}\end{aligned}$$ To samo co Cramerem ✓.`,
    ];
    const noT = M.T(adj); // brak transpozycji
    const noS = adj.map((r, i) => r.map((v, j) => ((i + j) % 2 ? -v : v)));
    return mkMulti({ gk: 'cram', q: T`Rozwiąż układ równań metodą Cramera i metodą macierzy odwrotnej: $${K.sysTex(m, b, X3)}$`,
      parts: [{ label: 'W=\\det A', tex: String(W), wrong: [[String(-W), 'Przekątne „w dół w lewo” odejmujemy.'], [String(W + 2), 'Błąd rachunkowy w Sarrusie.'], [String(sum3(K.sarrusTex(m).vp)), 'To tylko przekątne z plusem — trzeba jeszcze odjąć pozostałe.']] },
        { label: 'A^{-1}', tex: invT(adj), wrong: [[invT(noT), 'Po policzeniu dopełnień trzeba transponować macierz.'], [invT(noS), 'Zgubione znaki $(-1)^{i+j}$ („szachownica”).'], [(W > 0 ? '-' : '') + T`\frac{1}{${Math.abs(W)}}` + bm(adj), 'Dzielimy przez $\\det A$ z jego znakiem.'], [bm(adj), 'Na końcu trzeba jeszcze podzielić przez $\\det A$.']] },
        { label: '(x_1,x_2,x_3)', tex: xT, wrong: [[T`(${x.map(v => qt([-v[0], v[1]])).join(',\\ ')})`, 'Zły znak $W$.'], [T`(${[x[1], x[0], x[2]].map(qt).join(',\\ ')})`, '$x_1$ i $x_2$ zamienione miejscami.'], [T`(${Ws.map(w => String(w.d)).join(',\\ ')})`, 'Trzeba jeszcze podzielić przez $W$.']] }],
      steps });
  }

  /* ========== 4. Układ jednorodny z parametrem α — eliminacja Gaussa ========== */
  // m: wpisy [a, d] = a·α + d; α tylko w 3. kolumnie (mnożniki w eliminacji są wtedy zwykłymi liczbami)
  const linA = (p, q) => linTex([p], ['\\alpha'], q);
  const eA = e => linA(e[0], e[1]);
  const rowOp = (r, k, p) => r.map((e, j) => [e[0] - k * p[j][0], e[1] - k * p[j][1]]); // r − k·p
  const opT = (k, i, j) => T`w_${i}${k > 0 ? '-' : '+'}${Math.abs(k) === 1 ? '' : Math.abs(k)}w_${j}`;
  const augA = m => T`\left[\begin{array}{rrr|r}${m.map(r => [...r.map(eA), '0'].join('&')).join('\\\\')}\end{array}\right]`;
  // eliminacja; zwraca null, gdy mnożniki nie są całkowite albo brak „schodka”
  function elimA(m) {
    let r = m.map(x => x.map(e => e.slice())); const ops = [];
    if (!r[0][0][1] || r[0][0][0]) return null;
    const st1 = [];
    for (const i of [1, 2]) { const k = r[i][0][1] / r[0][0][1]; if (!Number.isInteger(k)) return null; if (k) { r[i] = rowOp(r[i], k, r[0]); st1.push(opT(k, i + 1, 1)); } }
    ops.push({ lab: st1.join(',\\ '), m: r.map(x => x.map(e => e.slice())) });
    if (!r[1][1][1]) { if (!r[2][1][1]) return null; [r[1], r[2]] = [r[2], r[1]]; ops.push({ lab: T`w_2\leftrightarrow w_3`, m: r.map(x => x.map(e => e.slice())) }); }
    const k = r[2][1][1] / r[1][1][1]; if (!Number.isInteger(k)) return null;
    if (k) { r[2] = rowOp(r[2], k, r[1]); ops.push({ lab: opT(k, 3, 2), m: r.map(x => x.map(e => e.slice())) }); }
    if (r[1][1][0] || r[2][1][0] || r[2][0][0] || r[1][0][0]) return null;
    return { ops, last: r[2][2] };
  }
  function homItem(m) {
    const E = elimA(m), [p0, q0] = E.last, a0 = p0 ? Q(-q0, p0) : null;
    const sys = T`\begin{cases}${m.map(r => linTex(r.map(e => (e[0] ? 1 : e[1])), r.map((e, j) => (e[0] ? '\\alpha ' : '') + X3[j])) + '=0').join('\\\\')}\end{cases}`;
    const one = p0 ? T`\alpha\neq${qt(a0)}` : T`\alpha\in\mathbb R`, inf = p0 ? T`\alpha=${qt(a0)}` : T`\text{dla żadnego }\alpha`;
    const lastT = eA(E.last);
    const steps = [
      T`Układ jest <b>jednorodny</b> (po prawej same zera), więc $(0,0,0)$ zawsze jest rozwiązaniem. Wyznacznika nie liczymy — robimy eliminację Gaussa (zera pod przekątną) i patrzymy na ostatni wiersz:<br>• wiersz samych zer $[0\ 0\ 0\,|\,0]$ — nieskończenie wiele rozwiązań,<br>• zera i liczba $\neq0$ za kreską $[0\ 0\ 0\,|\,c]$ — brak rozwiązań (tu niemożliwe, bo za kreską są same zera),<br>• zwykły wiersz (z liczbą $\neq0$ przed kreską) — dokładnie jedno rozwiązanie.`,
      E.ops[0].lab ? T`$$${augA(m)}$$ $$\xrightarrow{${E.ops[0].lab}}${augA(E.ops[0].m)}$$` : T`$$${augA(m)}$$`,
      ...E.ops.slice(1).map(o => T`$$\xrightarrow{${o.lab}}${augA(o.m)}$$`),
      p0 ? T`Ostatni wiersz: $(${lastT})\,x_3=0$. Jest to wiersz samych zer tylko wtedy, gdy $${lastT}=0$, czyli $\alpha=${qt(a0)}$.`
        : T`Ostatni wiersz: $${q0}\,x_3=0$ — $\alpha$ się skróciło, a przed kreską zostało $${q0}\neq0$. To zwykły wiersz dla <b>każdego</b> $\alpha$.`,
      p0 ? T`Odpowiedź: dla $\alpha\neq${qt(a0)}$ — dokładnie jedno rozwiązanie $(0,0,0)$; dla $\alpha=${qt(a0)}$ — wiersz zer, nieskończenie wiele rozwiązań.`
        : T`Odpowiedź: dla każdego $\alpha\in\mathbb R$ układ ma dokładnie jedno rozwiązanie $(0,0,0)$.`,
    ];
    const neg = p0 ? qt([-a0[0], a0[1]]) : '';
    return mkMulti({ gk: 'hom', q: T`Podaj liczbę rozwiązań układu w zależności od parametru $\alpha$: $${sys}$`,
      parts: [{ label: '\\text{jedno rozwiązanie dla}', tex: one, wrong: p0 ? [[T`\alpha=${qt(a0)}`, 'Dla tego $\\alpha$ ostatni wiersz jest wierszem zer — rozwiązań jest nieskończenie wiele.'], [T`\alpha\in\mathbb R`, 'Dla $\\alpha=' + qt(a0) + '$ ostatni wiersz się zeruje.'], [T`\alpha\neq${neg}`, 'Zły znak przy rozwiązywaniu równania z ostatniego wiersza.'], [T`\text{dla żadnego }\alpha`, 'Zwykły ostatni wiersz daje dokładnie jedno rozwiązanie.']]
          : [[T`\alpha\neq0`, 'Po eliminacji $\\alpha$ znika z ostatniego wiersza.'], [T`\text{dla żadnego }\alpha`, 'Ostatni wiersz to $' + q0 + 'x_3=0$ — zawsze jedno rozwiązanie.'], [T`\alpha=0`, 'Po eliminacji $\\alpha$ znika z ostatniego wiersza.']] },
        { label: '\\text{nieskończenie wiele dla}', tex: inf, wrong: p0 ? [[T`\text{dla żadnego }\alpha`, 'Dla $\\alpha=' + qt(a0) + '$ powstaje wiersz zer.'], [T`\alpha\neq${qt(a0)}`, 'Nieskończenie wiele — gdy powstaje wiersz zer.'], [T`\alpha=${neg}`, 'Zły znak.'], [T`\alpha\in\mathbb R`, 'Zwykły ostatni wiersz daje tylko jedno rozwiązanie.']]
          : [[T`\alpha=0`, 'Wiersz zer nigdy nie powstaje.'], [T`\alpha\in\mathbb R`, 'Ostatni wiersz nie jest wierszem zer — rozwiązanie jest jedno.'], [T`\alpha=${q0}`, 'Ostatni wiersz nie zależy od $\\alpha$.']] }],
      steps });
  }

  /* ========== 5. Układ 3×4 metodą Gaussa ========== */
  const X4 = ['x_1', 'x_2', 'x_3', 'x_4'];
  // wyrażenie liniowe [c, a_s, a_t] = c + a_s·s + a_t·t
  const lt = v => { let out = ''; const add = (c, u) => { if (!c) return; const a = Math.abs(c), t = (a === 1 && u ? '' : a) + u; out += out ? (c < 0 ? '-' : '+') + t : (c < 0 ? '-' : '') + t; }; add(v[0], ''); add(v[1], 's'); add(v[2], 't'); return out || '0'; };
  const lsub = (a, b) => a.map((x, i) => x - b[i]), lsc = (k, a) => a.map(x => k * x);
  const augT = (m, b) => T`\left[\begin{array}{rrrr|r}${m.map((r, i) => [...r, b[i]].join('&')).join('\\\\')}\end{array}\right]`;
  const TYP = { one: T`\text{nieskończenie wiele (1 parametr)}`, two: T`\text{nieskończenie wiele (2 parametry)}`, sprz: T`\text{brak rozwiązań (sprzeczny)}`, uniq: T`\text{dokładnie jedno rozwiązanie}` };
  function gaussItem(L, U, c) {
    const [l21, l31, l32] = L;
    const Am = [U[0], V4.add(V4.sc(l21, U[0]), U[1]), V4.add(V4.add(V4.sc(l31, U[0]), V4.sc(l32, U[1])), U[2])];
    const b = [c[0], l21 * c[0] + c[1], l31 * c[0] + l32 * c[1] + c[2]];
    const mid = [U[0], U[1], V4.add(V4.sc(l32, U[1]), U[2])], bmid = [c[0], c[1], l32 * c[1] + c[2]];
    const zeroRow = U[2].every(x => x === 0), kind = !zeroRow ? 'one' : c[2] ? 'sprz' : 'two';
    const op = (k, i) => (k ? T`w_${i}${k > 0 ? '-' : '+'}${Math.abs(k) === 1 ? '' : Math.abs(k)}w_` : '');
    const ops1 = [op(l21, 2) && op(l21, 2) + '1', op(l31, 3) && op(l31, 3) + '1'].filter(Boolean).join(',\\ ');
    const steps = [T`Bez wyznaczników (macierz $3\times4$ i tak go nie ma) — od razu eliminacja Gaussa. Zapisujemy macierz rozszerzoną $[A|B]$ (współczynniki, kreska, prawe strony) i robimy zera pod przekątną: $$${augT(Am, b)}$$${ops1 ? T` $$\xrightarrow{${ops1}}${augT(mid, bmid)}$$` : ''}`];
    if (l32) steps.push(T`Zero w 3. wierszu pod drugim „schodkiem”: $$\xrightarrow{${op(l32, 3)}2}${augT(U, c)}$$`);
    let x = null;
    const xt = f => T`\begin{cases}${f.map((v, i) => X4[i] + '=' + lt(v)).join('\\\\')}\end{cases}`;
    const [u12, u13, u14] = [U[0][1], U[0][2], U[0][3]], [s2, u23, u24] = [U[1][1], U[1][2], U[1][3]];
    const eqs = (a, bb) => (a === bb ? a : a + '=' + bb);
    const eqL = (nm, a, bb) => '\\Rightarrow ' + nm + '=' + a + (a === bb ? '' : '\\\\&\\qquad=' + bb);
    const sub = (cc, terms) => String(cc) + terms.filter(([u]) => u).map(([u, e]) => (u > 0 ? '-' : '+') + (Math.abs(u) === 1 ? '' : Math.abs(u) + (e.length === 1 ? '' : '\\cdot')) + (e.length === 1 ? e : '(' + e + ')')).join('');
    const solve = (s, inner) => (s === 1 ? inner : '-(' + inner + ')');
    if (kind === 'sprz') {
      steps.push(T`Ostatni wiersz: <b>same zera i liczba za kreską</b> — to równanie $0x_1+0x_2+0x_3+0x_4=${c[2]}$, czyli $0=${c[2]}$. Sprzeczność, więc <b>układ nie ma rozwiązań</b>.`);
    } else {
      let x3, x4;
      if (kind === 'one') {
        const [s3, u34] = [U[2][2], U[2][3]];
        x4 = [0, 0, 1]; x3 = lsc(s3, [c[2], 0, -u34]);
        steps.push(T`Ostatni wiersz jest <b>zwykły</b> (nie same zera), więc układ ma rozwiązania. Mamy $3$ „schodki” i $4$ niewiadome, więc $4-3=1$ niewiadoma zostaje wolna: $x_4=t$, $t\in\mathbb R$ — rozwiązań jest nieskończenie wiele.`,
          T`Liczymy od dołu. Wiersz 3: $$\begin{aligned}&${linTex([s3, u34], ['x_3', 't'])}=${c[2]}\\&${eqL('x_3', solve(s3, sub(c[2], [[u34, 't']])), lt(x3))}\end{aligned}$$`);
      } else {
        x3 = [0, 1, 0]; x4 = [0, 0, 1];
        steps.push(T`Ostatni wiersz to <b>same zera</b> (także za kreską): $0=0$ — to równanie nic nie wnosi, wykreślamy je. Zostają $2$ równania i $4$ niewiadome, więc $2$ niewiadome są wolne: $x_3=s$, $x_4=t$, $s,t\in\mathbb R$ — rozwiązań jest nieskończenie wiele.`);
      }
      const x2 = lsc(s2, lsub(lsub([c[1], 0, 0], lsc(u23, x3)), lsc(u24, x4)));
      const x1 = lsub(lsub(lsub([c[0], 0, 0], lsc(u12, x2)), lsc(u13, x3)), lsc(u14, x4));
      x = [x1, x2, x3, x4];
      const n3 = kind === 'one' ? 'x_3' : 's';
      steps.push(T`Wiersz 2: $$\begin{aligned}&${linTex([s2, u23, u24], ['x_2', n3, 't'])}=${c[1]}\\&${eqL('x_2', solve(s2, sub(c[1], [[u23, lt(x3)], [u24, 't']])), lt(x2))}\end{aligned}$$`,
        T`Wiersz 1: $$\begin{aligned}&${linTex([1, u12, u13, u14], ['x_1', 'x_2', n3, 't'])}=${c[0]}\\&${eqL('x_1', sub(c[0], [[u12, lt(x2)], [u13, lt(x3)], [u14, 't']]), lt(x1))}\end{aligned}$$`,
        T`Rozwiązanie: $${xt(x)}$, $\ ${kind === 'one' ? 't' : 's,t'}\in\mathbb R$. (Sprawdzenie: dla ${kind === 'one' ? '$t=0$' : '$s=t=0$'} punkt $(${x.map(v => v[0]).join(',')})$ spełnia wszystkie trzy równania.)`);
    }
    const typWrong = Object.keys(TYP).filter(k => k !== kind).map(k => [TYP[k], { one: 'Policz „schodki”: wolnych niewiadomych jest tyle, ile niewiadomych minus niezerowych wierszy.', two: 'Wiersz zer pojawia się tylko, gdy cały wiersz (także za kreską) jest zerowy.', sprz: 'Sprzeczność jest tylko przy wierszu „same zera i liczba $\\neq0$ za kreską”.', uniq: 'Przy 4 niewiadomych i 3 równaniach zawsze zostaje co najmniej jedna wolna niewiadoma.' }[k]]);
    const parts = [{ label: '\\text{rodzaj układu}', tex: TYP[kind], wrong: typWrong }];
    if (x) {
      const flip = (i, j) => x.map((v, k) => (k === i ? v.map((y, l) => (l === j ? -y : y)) : v));
      parts.push({ label: '\\text{rozwiązanie}', tex: xt(x), wrong: [[xt(flip(0, 2)), 'Sprawdź znak przy $t$ w $x_1$.'], [xt(x.map((v, k) => (k === 1 ? [v[0] + 1, v[1], v[2]] : v))), 'Błąd rachunkowy przy $x_2$.'], [xt(flip(1, 0)), 'Sprawdź znak w $x_2$.'], [xt(x.map((v, k) => (k === 0 ? [v[0] - 1, v[1], v[2]] : v))), 'Błąd rachunkowy przy $x_1$.']] });
    }
    return mkMulti({ gk: 'gs', q: T`Rozwiąż układ równań: $${T`\begin{cases}${Am.map((r, i) => linTex(r, X4) + '=' + b[i]).join('\\\\')}\end{cases}`}$`, parts, steps });
  }
  const V4 = { add: (a, b) => a.map((x, i) => x + b[i]), sc: (k, a) => a.map(x => k * x) };

  /* ========== 7. Parametr k: prosta równoległa do płaszczyzny ========== */
  const tT = (a, p) => (a ? (a === 1 ? '' : a === -1 ? '-' : a) + 't' + (p ? (p > 0 ? '+' : '-') + Math.abs(p) : '') : String(p));
  function klpItem(a, P, c, e, D) {
    // l: x = a t + P0, y = k t + P1, z = c t + P2;  π: kx + ky + e z + D = 0
    const B = a, Cc = c * e, Dl = B * B - 4 * Cc, s = sqrtInt(Dl);
    const ks = s === null ? [] : s === 0 ? [Q(-B, 2)] : [Q(-B - s, 2), Q(-B + s, 2)];
    const inPl = k => k[0] * (P[0] + P[1]) + e * P[2] * k[1] + D * k[1] === 0;
    const good = ks.filter(k => !inPl(k));
    const setT = arr => (!arr.length ? T`\text{brak takiego }k` : arr.length === 1 ? T`k=${qt(arr[0])}` : T`k\in\left\{${arr.map(qt).join(',\\ ')}\right\}`);
    const yT = T`kt${P[1] ? (P[1] > 0 ? '+' : '-') + Math.abs(P[1]) : ''}`;
    const plT = T`kx+ky${e > 0 ? '+' : '-'}${Math.abs(e) === 1 ? '' : Math.abs(e)}z${D ? (D > 0 ? '+' : '-') + Math.abs(D) : ''}=0`;
    const steps = [
      T`Z postaci parametrycznej odczytujemy wektor kierunkowy prostej (liczby przy $t$): $\vec v=[${a},\ k,\ ${c}]$, i punkt prostej (dla $t=0$): $P_0(${P.join(',')})$. Z równania płaszczyzny: $\vec n=[k,\ k,\ ${e}]$.`,
      T`Prosta $\parallel$ płaszczyzna $\iff\vec v\perp\vec n\iff\vec v\circ\vec n=0$ (kierunek prostej „leży wzdłuż” płaszczyzny):`,
      T`$${a}\cdot k+k\cdot k+${par(String(c))}\cdot${par(String(e))}=0$, czyli $${linTex([1, B], ['k^2', 'k'], Cc)}=0$.`,
      T`$\Delta=${par(String(B))}^2-4\cdot${par(String(Cc))}=${Dl}$${s === null ? (Dl < 0 ? ' — brak rozwiązań.' : '') : T`, $\sqrt\Delta=${s}$, $\ k=\dfrac{${-B}\pm${s}}{2}$, czyli $k=${ks.map(qt).join('\\ \\text{lub}\\ ')}$.`}`,
      ...ks.map(k => { const v = (qt(k) + '\\cdot ' + par(String(P[0]))) + '+' + qt(k) + '\\cdot ' + par(String(P[1])) + '+' + par(String(e)) + '\\cdot ' + par(String(P[2])) + (D ? (D > 0 ? '+' : '-') + Math.abs(D) : ''); const r = qadd(qadd(Q(k[0] * (P[0] + P[1]), k[1]), Q(e * P[2])), Q(D)); return T`Sprawdzamy, czy prosta nie leży w płaszczyźnie — wstawiamy $P_0$ dla $k=${qt(k)}$: $${v.replace(/\+-/g, '-')}=${qt(r)}${r[0] ? '\\neq0' : '=0'}$ — ${r[0] ? 'punkt nie leży w płaszczyźnie, prosta jest równoległa ✓' : 'punkt leży w płaszczyźnie, więc cała prosta w niej leży — odrzucamy'}.`; }),
      T`Odpowiedź: $${setT(good)}$.`,
    ];
    return mk({ gk: 'klp', q: T`Znajdź parametr $k$, dla którego prosta $l:\ x=${tT(a, P[0])},\ y=${yT},\ z=${tT(c, P[2])}$ jest równoległa do płaszczyzny $\pi:\ ${plT}$.`, tex: setT(good),
      wrong: [[setT(ks.map(k => [-k[0], k[1]])), 'Zły znak przy liczeniu pierwiastków: $k=\\frac{-b\\pm\\sqrt\\Delta}{2a}$.'], [good.length === 2 ? setT([good[0]]) : null, 'Oba rozwiązania spełniają warunek — sprawdź drugie.'], [B ? setT([Q(-Cc, B)]) : null, 'Iloczyn $k\\cdot k$ daje $k^2$ — to równanie kwadratowe, nie liniowe.'], [T`\text{brak takiego }k`, 'Równanie kwadratowe ma rozwiązania — $\\Delta>0$.']],
      steps });
  }

  /* ========== generatory ==========
     Zwykle (ok. 3/4 losowań) przykład o tej samej budowie co na kolokwium, tylko na innych liczbach;
     czasem inna struktura liczb, żeby nie uczyć się „na pamięć”. */
  const often = () => Math.random() < 0.75;
  const gen = {
    // kolokwium: z² − 4z + 4 − i = 0 (Δ = 4i)
    cq: () => retry(() => {
      if (often()) {
        const b = R.pick([-4, -4, 4, -2, 2, -6, 6]), mm = R.pick([1, 1, 1, 2]), sg = R.pick([1, 1, -1]);
        if (b === -4 && mm === 1 && sg === 1) return null;
        return cquadItem(b, [b * b / 4, -sg * mm * mm], [0, sg * 4 * mm * mm]);
      }
      const b = 2 * R.nz(-3, 3), w = [R.nz(-3, 3), R.nz(-3, 3)], w2 = Z.mul(w, w);
      return cquadItem(b, [b * b / 4 - w2[0], -w2[1]], [4 * w2[0], 4 * w2[1]]);
    }),
    // kolokwium: ⁴√(−8 + 8√3 i)
    cr: () => {
      const [n, m, th] = often() ? R.pick([[4, 2, [1, 3]], [4, 2, [1, 3]], [4, 2, [1, 4]], [4, 1, [1, 6]], [4, 1, [1, 3]]])
        : R.pick([[3, 2, [1, 6]], [3, 2, [1, 3]], [3, 2, [1, 2]], [3, 3, [1, 6]], [4, 1, [1, 4]]]);
      return crootItem(n, m, th);
    },
    // kolokwium: [[1,2,3],[2,1,2],[2,1,0]], B=[−1,0,4]
    cram: () => retry(() => {
      let m;
      if (often()) { const r = () => R.int(1, 3); m = [[1, r(), r()], [r(), r(), r()], [r(), r(), 0]]; if (m[2][0] === m[2][1] && R.int(0, 1)) return null; }
      else m = M.rnd(-3, 4);
      const W = M.det3(m); if (!W || Math.abs(W) > 12) return null;
      const x = [R.int(-2, 3), R.int(-2, 3), R.int(-3, 2)]; if (x.filter(v => v).length < 2) return null;
      const b = m.map(r => V.dot(r, x)); if (b.some(v => Math.abs(v) > 15)) return null;
      if (m.flat().join() === '1,2,3,2,1,2,2,1,0' && b.join() === '-1,0,4') return null;
      return cramerItem(m, b);
    }),
    // kolokwium: [[1,2,α],[2,1,2],[2,1,0]] — α w 3. kolumnie
    hom: () => retry(() => {
      const r = () => R.int(1, 3), N = v => [0, v];
      let m;
      if (often()) m = [[N(1), N(r()), [1, 0]], [N(r()), N(r()), N(r())], [N(r()), N(r()), N(R.pick([0, 0, 1, 2]))]];
      else { const i = R.int(1, 2); m = [[N(1), N(r()), N(R.int(-2, 3))], [N(R.int(-2, 3)), N(R.int(-2, 3)), N(R.int(-2, 3))], [N(R.int(-2, 3)), N(R.int(-2, 3)), N(R.int(-2, 3))]]; m[i][2] = [1, 0]; }
      const E = elimA(m); if (!E) return null;
      if (m.flat().map(e => e.join(':')).join() === '0:1,0:2,1:0,0:2,0:1,0:2,0:2,0:1,0:0') return null;
      if (Math.abs(E.last[0]) > 6 || Math.abs(E.last[1]) > 20 || (!E.last[0] && !E.last[1])) return null;
      if (!E.last[0] && Math.random() < 0.6) return null; // „α się skraca” — rzadziej
      return homItem(m);
    }),
    // kolokwium: 3 równania, 4 niewiadome, prawe strony −1, 0, 1
    gs: () => retry(() => {
      const kind = R.pick(['one', 'one', 'two', 'sprz']);
      const L = [R.nz(-2, 2), R.int(-2, 2), R.nz(-2, 2)];
      const U = [[1, R.int(-2, 2), R.int(-2, 2), R.int(-2, 2)], [0, R.sign(), R.int(-2, 2), R.int(-2, 2)], kind === 'one' ? [0, 0, R.sign(), R.nz(-2, 2)] : [0, 0, 0, 0]];
      let c;
      const fixed = often(); if (fixed && kind === 'two') L[1] = L[2] * L[0] - 1;
      if (fixed) c = [-1, L[0], 1 + L[1] - L[2] * L[0]]; // b = (−1, 0, 1)
      else c = [R.int(-3, 3), R.int(-3, 3), R.int(-3, 3)];
      if (kind === 'two' && c[2] !== 0) { if (often()) return null; c[2] = 0; }
      if (kind === 'sprz' && c[2] === 0) return null;
      const Am = [U[0], V4.add(V4.sc(L[0], U[0]), U[1]), V4.add(V4.add(V4.sc(L[1], U[0]), V4.sc(L[2], U[1])), U[2])], b = [c[0], L[0] * c[0] + c[1], L[1] * c[0] + L[2] * c[1] + c[2]];
      if (Am.some(r => r.some(v => Math.abs(v) > 7)) || b.some(v => Math.abs(v) > 12) || Am.some(r => r.every(v => !v)) || Am.some(r => r.filter(v => v).length < 2)) return null;
      return gaussItem(L, U, c);
    }),
    // kolokwium: x=4t+2, y=kt+1, z=5t; kx+ky−z+28=0
    klp: () => retry(() => {
      if (often()) {
        const k1 = R.pick([1, 1, 2, 3, -1, -2]), k2 = R.pick([-2, -3, -4, -5, -6, 2, 3, 4, 5]); if (k1 === k2 || k1 + k2 === 0 || k1 * k2 > 0) return null;
        const c = -k1 * k2; if (c > 9) return null;
        const P = [R.int(0, 4), R.int(0, 3), R.int(0, 2)], D = R.int(10, 30);
        if ([k1, k2].some(k => k * (P[0] + P[1]) - P[2] + D === 0)) return null;
        if (k1 + k2 === -4 && c === 5) return null;
        return klpItem(-(k1 + k2), P, c, -1, D);
      }
      const k1 = R.nz(-6, 6), k2 = R.nz(-6, 6); if (k1 === k2 || k1 + k2 === 0) return null;
      const pr = k1 * k2, e = R.pick([1, -1, 2, -2, 3, -3]); if (pr % e) return null; const c = pr / e; if (!c || Math.abs(c) > 9) return null;
      const P = [R.int(-4, 4), R.int(-4, 4), R.int(-4, 4)], D = R.int(-30, 30);
      if ([k1, k2].some(k => k * (P[0] + P[1]) + e * P[2] + D === 0)) return null;
      return klpItem(-(k1 + k2), P, c, e, D);
    }),
  };

  Object.assign(A.IDEAS, {
    '5.1': T`Delta jak w liceum: $\Delta=b^2-4ac$. Pierwiastek z $\Delta$ szukamy jako $w=x+yi$ z układu $x^2-y^2=\operatorname{Re}\Delta$, $2xy=\operatorname{Im}\Delta$, $x^2+y^2=|\Delta|$. Potem $z=\frac{-b\pm w}{2}$.`,
    '5.2': T`Zamieniamy liczbę pod pierwiastkiem na postać trygonometryczną ($|w|$ i kąt $\psi$), a potem wzór $z_k=\sqrt[n]{|w|}\left(\cos\frac{\psi+2k\pi}{n}+i\sin\frac{\psi+2k\pi}{n}\right)$ dla $k=0,\ldots,n-1$.`,
    '5.3': T`Cramer: $W$ i $W_1,W_2,W_3$ (kolumna zamieniona na wyrazy wolne), $x_i=\frac{W_i}{W}$. Macierz odwrotna: dopełnienia, transpozycja, dzielenie przez $\det A$, potem $X=A^{-1}B$.`,
    '5.4': T`Bez wyznacznika: eliminacja Gaussa (zera pod przekątną) i patrzymy na ostatni wiersz. Wiersz samych zer — nieskończenie wiele rozwiązań; zwykły wiersz — jedno rozwiązanie $(0,0,0)$. Sprawdzamy, dla jakiego $\alpha$ ostatni wiersz się zeruje.`,
    '5.5': T`Eliminacja Gaussa na macierzy rozszerzonej (bez wyznaczników): zera pod przekątną i patrzymy na ostatni wiersz — same zera i liczba za kreską: sprzeczny; same zera: wykreślamy, 2 parametry; zwykły: 1 parametr. Potem liczymy od dołu.`,
    '5.7': T`Wektor kierunkowy (liczby przy $t$) ma być prostopadły do normalnej płaszczyzny: $\vec v\circ\vec n=0$ — równanie kwadratowe z $k$. Na koniec sprawdzamy, czy prosta nie leży w płaszczyźnie.`,
  });

  // wzór „prosta ∥ płaszczyzna” — dodatkowy przykład z równaniem kwadratowym i sprawdzeniem punktu
  A.WZ.klinepar = { f: A.WZ.klinepar.f, d: [...A.WZ.klinepar.d,
    T`<b>Przykład z $k^2$:</b> $l:\ x=2t+1,\ y=kt,\ z=3t+2$, $\ \pi:\ kx+ky-z+5=0$. $\vec v=[2,k,3]$, $\vec n=[k,k,-1]$: $\ 2k+k^2-3=0$, $\Delta=4+12=16$, $k=\frac{-2\pm4}{2}$, czyli $k=1$ lub $k=-3$.`,
    T`Sprawdzamy punkt $P_0(1,0,2)$ (z $t=0$). $k=1$: $1+0-2+5=4\neq0$ ✓ — równoległa. $\ k=-3$: $-3+0-2+5=0$ — punkt leży w płaszczyźnie, więc cała prosta w niej leży; odrzucamy. Odpowiedź: $k=1$.`] };
  // jak odczytać rodzaj układu z ostatniego wiersza po eliminacji Gaussa
  A.WZ.gausstyp = { f: T`Rodzaj układu po eliminacji Gaussa — patrzymy na ostatni (najniższy) wiersz macierzy $[A|B]$`, d: [
    T`<b>Co to znaczy:</b> po zrobieniu zer pod przekątną każdy wiersz to jedno równanie. Nie trzeba liczyć żadnego wyznacznika — wszystko widać z wierszy.`,
    T`<b>Zwykły wiersz</b> (jest liczba $\neq0$ przed kreską): równanie coś wnosi. Gdy takich „schodków” jest tyle, ile niewiadomych — dokładnie jedno rozwiązanie; gdy mniej — nieskończenie wiele (wolnych niewiadomych jest: liczba niewiadomych minus liczba schodków).`,
    T`<b>Same zera</b> $[0\ 0\ 0\,|\,0]$: to $0=0$ — wiersz wykreślamy, jedna niewiadoma więcej staje się wolna (parametr).`,
    T`<b>Same zera i liczba za kreską</b> $[0\ 0\ 0\,|\,5]$: to $0=5$ — sprzeczność, <b>brak rozwiązań</b>.`,
    T`<b>Przykład:</b> $\left[\begin{array}{rrr|r}1&1&2&3\\0&1&-1&1\\0&0&\alpha-2&0\end{array}\right]$: dla $\alpha\neq2$ trzy schodki — jedno rozwiązanie; dla $\alpha=2$ ostatni wiersz to same zera — nieskończenie wiele.`,
    T`<b>Uwaga:</b> w układzie jednorodnym (same zera po prawej) za kreską zawsze są zera, więc sprzeczności nigdy nie ma — zawsze jest co najmniej rozwiązanie $(0,0,0)$.`] };
  const pick = id => A.ZQ.find(t => t.id === id);
  const t6 = pick('2.5'), t8 = pick('1.6'), t9 = pick('1.2');
  const tasks = [
    { id: '5.1', name: 'Równanie kwadratowe w liczbach zespolonych', wzIds: ['quad', 'sqrtc'], gen: gen.cq, items: [Object.assign(cquadItem(-4, [4, -1], [0, 4]), { label: '1' })] },
    { id: '5.2', name: 'Pierwiastek 4. stopnia z liczby zespolonej', wzIds: ['polar', 'roots'], gen: gen.cr, items: [Object.assign(crootItem(4, 2, [1, 6]), { label: '2' })] },
    { id: '5.3', name: 'Układ równań: Cramer i macierz odwrotna', wzIds: ['sarrus', 'cramer', 'inverse', 'invsys'], gen: gen.cram, items: [Object.assign(cramerItem([[1, 2, 3], [2, 1, 2], [2, 1, 0]], [-1, 0, 4]), { label: '3' })] },
    { id: '5.4', name: 'Liczba rozwiązań w zależności od α', wzIds: ['gausstyp', 'gauss'], gen: gen.hom, items: [Object.assign(homItem([[[0, 1], [0, 2], [1, 0]], [[0, 2], [0, 1], [0, 2]], [[0, 2], [0, 1], [0, 0]]]), { label: '4' })] },
    { id: '5.5', name: 'Układ 3 równań z 4 niewiadomymi', wzIds: ['gausstyp', 'gauss'], gen: gen.gs, items: [Object.assign(gaussItem([2, 1, -1], [[1, 2, -1, 1], [0, 1, 1, -2], [0, 0, 1, 1]], [-1, 2, 4]), { label: '5' })] },
    Object.assign({}, t6, { name: 'Płaszczyzna przez trzy punkty' }),
    { id: '5.7', name: 'Parametr k: prosta równoległa do płaszczyzny', wzIds: ['basics', 'klinepar', 'quadR'], gen: gen.klp, items: [Object.assign(klpItem(4, [2, 1, 0], 5, -1, 28), { label: '7' })] },
    Object.assign({}, t8, { name: 'Proste: wzajemne położenie' }),
    Object.assign({}, t9, { name: 'Proste: prosta prostopadła do dwóch prostych' }),
  ];
  tasks.forEach((t, i) => { t.no = String(i + 1); t.statement = ''; });
  A.addList({
    num: 1, id: 'kol3', subject: 'alg', title: 'Zadania', name: 'Zadania z kolokwium', hue: 'l1',
    blurb: 'Liczby zespolone, układy równań (Cramer, macierz odwrotna, Gauss, parametr), płaszczyzna i proste — zadania z kolokwium i dowolnie wiele podobnych.',
    tasks,
  });
})();
