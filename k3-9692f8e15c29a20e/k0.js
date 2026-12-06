/* Kolokwium 2 — narzędzia wspólne dla zadań z zeszytu (proste, płaszczyzny, parametr k), wzory i plany rozwiązań.
   Metody jak w zeszycie: proporcje A1/A2=B1/B2=C1/C2, punkt krawędzi dla x=0, t z każdej współrzędnej, przyrównanie postaci parametrycznych. */
(function (G) {
  'use strict';
  const A = G.AQ, K = A.K, { T, R, Q, qt, qadd, qsub, qmul, qdiv, par, V, W, vt } = K;

  /* ---------- ułamki w wektorach ---------- */
  const lcm = (a, b) => a / K.gcd(a, b) * b;
  const qv = v => v.map(x => (Array.isArray(x) ? Q(x[0], x[1]) : [x, 1]));
  const qvTex = (v, br = '[]') => br[0] + qv(v).map(qt).join(',\\ ') + br[1];
  // wektor o współrzędnych wymiernych → najmniejszy wektor całkowity o tym samym kierunku
  const intDir = v => { const w = qv(v); const L = w.reduce((m, x) => lcm(m, x[1]), 1); return V.prim(w.map(x => x[0] * L / x[1])); };
  const scaleOf = v => qv(v).reduce((m, x) => lcm(m, x[1]), 1);
  const crossQ = (a, b) => { a = qv(a); b = qv(b); const m = (x, y) => qmul(x, y); return [qsub(m(a[1], b[2]), m(a[2], b[1])), qsub(m(a[2], b[0]), m(a[0], b[2])), qsub(m(a[0], b[1]), m(a[1], b[0]))]; };
  const dotQ = (a, b) => qv(a).reduce((s, x, i) => qadd(s, qmul(x, qv(b)[i])), [0, 1]);

  /* ---------- postać kanoniczna z „trikiem” (2y−4 = (y−2)/(1/2)) ---------- */
  // wyraz (a·x − a·p)/c; kierunek = c/a; a>0
  function term(x, p, a, c) {
    const ap = a * p;
    let num = (a === 1 ? '' : a) + x + (ap ? (ap > 0 ? '-' + ap : '+' + (-ap)) : '');
    if (c === 1) return num;
    if (c === -1) return '-' + (ap ? '(' + num + ')' : num);
    return T`\frac{${num}}{${c}}`;
  }
  // terms: [{p,a,c}] dla x,y,z
  const canonTex = (ts, name) => (name ? name + ':\\ ' : '') + ['x', 'y', 'z'].map((x, i) => term(x, ts[i].p, ts[i].a, ts[i].c)).join('=');
  const canonDir = ts => ts.map(t => Q(t.c, t.a));
  const canonPt = ts => ts.map(t => t.p);
  // wyjaśnienie odczytu: tylko dla wyrazów z a>1 lub c=-1 bez nawiasów
  function canonRead(ts, name) {
    const out = [];
    ['x', 'y', 'z'].forEach((x, i) => {
      const t = ts[i]; if (t.a === 1 && t.c !== -1) return;
      const std = T`\frac{${x}${t.p ? (t.p > 0 ? '-' + t.p : '+' + (-t.p)) : ''}}{${qt(Q(t.c, t.a))}}`;
      out.push(T`$${term(x, t.p, t.a, t.c)}=${std}$`);
    });
    return out.length ? T`${name ? 'W $' + name + '$ z' : 'Z'}apisujemy wyrazy w postaci $\frac{x-x_0}{v_x}$: ${out.join(', ')} (licznik i mianownik dzielimy przez liczbę stojącą przy zmiennej).` : '';
  }
  const rndTerms = (trick = true) => retryLocal(() => {
    const ts = [0, 1, 2].map(() => ({ p: R.int(-4, 4), a: trick ? R.pick([1, 1, 1, 2, 3]) : 1, c: R.pick([1, 1, -1, 2, 3, -2, 4, 5, 6]) }));
    if (trick && !ts.some(t => t.a > 1)) ts[R.int(0, 2)].a = R.pick([2, 3]);
    ts.forEach(t => { if (t.a > 1 && t.c === -1) t.c = R.pick([1, 2, -2]); }); // „-(3x-12)” nie występuje w zeszycie — tylko „-y”
    if (ts.every(t => t.c === 1 && t.a === 1)) return null;
    return ts;
  });
  function retryLocal(fn) { for (let k = 0; k < 300; k++) { const r = fn(); if (r) return r; } throw new Error('brak'); }

  /* ---------- postać parametryczna jak w zeszycie: x=2t+3 ---------- */
  function casesTex(P, v, name, par2 = 't') {
    const r = ['x', 'y', 'z'].map((x, i) => {
      const d = qv([v[i]])[0], p = P[i];
      if (!d[0]) return x + '=' + qt(Array.isArray(p) ? p : [p, 1]);
      const dt = qt(d), co = dt === '1' ? '' : dt === '-1' ? '-' : dt;
      const pt = qt(Array.isArray(p) ? p : [p, 1]);
      return x + '=' + co + par2 + (pt === '0' ? '' : (pt[0] === '-' ? pt : '+' + pt));
    });
    return (name ? name + ':\\ ' : '') + T`\begin{cases}${r.join('\\\\')}\end{cases}`;
  }
  const lineAns = (P, v) => casesTex(P, v);

  /* ---------- płaszczyzna: zapis w treści ---------- */
  const plT = (pl, name) => K.planeTex(pl, name);

  /* ---------- wzory (dodatkowe; reszta z wzory.js) ---------- */
  const NL = T`<b>Na liczbach:</b> `, UW = T`<b>Uwaga:</b> `;
  Object.assign(A.WZ, {
    basics: W(T`Podstawy: punkt $P(x,y,z)$, wektor $\vec v=[v_x,v_y,v_z]$, $\ \overrightarrow{AB}=B-A$; wektory równoległe — współrzędne proporcjonalne, prostopadłe — iloczyn skalarny $=0$`,
      T`W przestrzeni dochodzi trzecia oś $z$ — wszystko liczymy tak jak na płaszczyźnie w liceum, tylko z trzema współrzędnymi.`,
      T`Wektor $\overrightarrow{AB}$: od współrzędnych końca odejmujemy współrzędne początku. Np. $A(1,2,0)$, $B(4,0,1)$: $\overrightarrow{AB}=[3,-2,1]$.`,
      T`<b>Wektor kierunkowy prostej</b> $\vec v$ — wskazuje, wzdłuż czego biegnie prosta. <b>Wektor normalny płaszczyzny</b> $\vec n=[A,B,C]$ — sterczy z płaszczyzny prostopadle; to współczynniki przy $x,y,z$ w równaniu $Ax+By+Cz+D=0$.`,
      T`Równoległe: $[2,4,-6]\parallel[1,2,-3]$, bo $[2,4,-6]=2\cdot[1,2,-3]$. Prostopadłe: $[1,2,3]\circ[3,0,-1]=3+0-3=0$.`,
      T`Prosta $\parallel$ płaszczyzna $\iff\vec v\perp\vec n$; $\ $ prosta $\perp$ płaszczyzna $\iff\vec v\parallel\vec n$ (łatwo pomylić — narysuj sobie!).`),
    quadR: W(T`Równanie kwadratowe $ak^2+bk+c=0$: $\ \Delta=b^2-4ac$; $\ \Delta>0$: $k=\dfrac{-b\pm\sqrt\Delta}{2a}$; $\ \Delta=0$: $k=\dfrac{-b}{2a}$; $\ \Delta<0$: brak rozwiązań`,
      T`To wzór z liceum. Najpierw porządkujemy równanie do postaci $ak^2+bk+c=0$ (wszystko na jedną stronę, wyrazy podobne razem).`,
      T`<b>Na liczbach:</b> $k^2-2k+1=0$: $\Delta=4-4=0$, $k=\frac{2}{2}=1$. $\ \ 10k^2+5k+67=0$: $\Delta=25-2680<0$ — brak rozwiązań.`),
    coplvec: W(T`Trzy wektory $\vec a,\vec b,\vec c$ leżą w jednej płaszczyźnie $\iff$ iloczyn mieszany $\vec a\circ(\vec b\times\vec c)=0$`,
      T`Iloczyn mieszany liczymy jako wyznacznik $3\times3$, w którego wierszach wpisujemy współrzędne trzech wektorów.`,
      T`Geometrycznie to objętość „pudełka” rozpiętego na wektorach — zero oznacza, że pudełko jest płaskie.`,
      T`<b>Na liczbach:</b> $[1,0,-1]$, $[2,-2,1]$, $[-4,1,5]$: wyznacznik $=-5\neq0$ — wektory nie leżą w jednej płaszczyźnie.`),
    canon: W(T`Prosta: postać kanoniczna $\dfrac{x-x_0}{v_x}=\dfrac{y-y_0}{v_y}=\dfrac{z-z_0}{v_z}$ i parametryczna $\begin{cases}x=v_xt+x_0\\y=v_yt+y_0\\z=v_zt+z_0\end{cases}$`,
      T`$(x_0,y_0,z_0)$ — punkt prostej (liczby odejmowane w licznikach), $\vec v=[v_x,v_y,v_z]$ — wektor kierunkowy (mianowniki).`,
      T`Z kanonicznej do parametrycznej: każdy ułamek przyrównujemy do $t$: $\frac{x-x_0}{v_x}=t\Rightarrow x=v_xt+x_0$.`,
      T`Gdy przy zmiennej stoi liczba, najpierw ją „przenosimy” do mianownika: $2y-4=\frac{y-2}{\frac12}$, $\ 3y=\frac{y}{\frac13}$, $\ -y=\frac{y}{-1}$.`,
      NL + T`$\frac{x-3}{3}=2y-4=\frac z6$: punkt $(3,2,0)$, $\vec v=\left[3,\frac12,6\right]$.`,
      T`Wektor kierunkowy można pomnożyć przez dowolną liczbę $\neq0$ — np. $\left[3,\frac12,6\right]\cdot2=[6,1,12]$ to ten sam kierunek.`),
    linepar2: W(T`Prosta równoległa do prostej $l_1$: ten sam wektor kierunkowy $\vec v=\vec v_{l_1}$, tylko inny punkt`,
      NL + T`przez $A(2,0,1)$ równolegle do $\frac{x-3}{3}=2y-4=\frac z6$: $\vec v=\left[3,\frac12,6\right]$, więc $\begin{cases}x=3t+2\\y=\frac12t\\z=6t+1\end{cases}$.`),
    perp2: W(T`Prosta prostopadła do dwóch prostych $l_1$, $l_2$: $\ \vec v=\vec v_1\times\vec v_2$`,
      T`Iloczyn wektorowy dwóch wektorów daje wektor prostopadły do obu.`,
      NL + T`$\vec v_1=[1,0,2]$, $\vec v_2=\left[\frac12,1,3\right]$: $\vec v=\begin{vmatrix}\vec i&\vec j&\vec k\\1&0&2\\\frac12&1&3\end{vmatrix}=[0\cdot3-2\cdot1,\ -(1\cdot3-2\cdot\frac12),\ 1\cdot1-0\cdot\frac12]=[-2,-2,1]$.`),
    edge: W(T`Prosta jako krawędź płaszczyzn $\pi_1$, $\pi_2$: kierunek $\vec v=\vec n_{\pi_1}\times\vec n_{\pi_2}$, punkt — podstawiamy np. $x=0$ i rozwiązujemy układ`,
      T`Prosta leży w obu płaszczyznach, więc jest prostopadła do obu wektorów normalnych — stąd iloczyn wektorowy.`,
      T`Punkt wspólny: jedną współrzędną wybieramy sami (zwykle $x=0$), dwie pozostałe liczymy z równań obu płaszczyzn.`,
      NL + T`$\pi_1:\ x+2z-4=0$, $\pi_2:\ x-y+6=0$: $\vec v=[1,0,2]\times[1,-1,0]=[2,2,-1]$. Dla $x=0$: $2z-4=0\Rightarrow z=2$, $-y+6=0\Rightarrow y=6$. Punkt $P(0,6,2)$, prosta $\frac x2=\frac{y-6}{2}=\frac{z-2}{-1}$.`),
    ptline: W(T`Czy punkt $R$ leży na prostej $\begin{cases}x=v_xt+x_0\\y=v_yt+y_0\\z=v_zt+z_0\end{cases}$? Wstawiamy $R$ i z każdego równania liczymy $t$`,
      T`Jeśli ze wszystkich trzech równań wychodzi <b>to samo</b> $t$ — punkt leży na prostej. Jeśli choć jedno daje inne $t$ — nie leży.`,
      NL + T`$\begin{cases}x=2t+3\\y=2t+4\\z=4t-2\end{cases}$, $R(1,2,-3)$: $1=2t+3\Rightarrow t=-1$; $2=2t+4\Rightarrow t=-1$; $-3=4t-2\Rightarrow t=-\frac14$ — różne, $R$ nie leży.`),
    twopts: W(T`Prosta przez punkty $P$ i $Q$: $\vec v=\overrightarrow{PQ}=Q-P$, punkt $P$`,
      NL + T`$P(3,4,-2)$, $Q(5,6,2)$: $\vec v=[2,2,4]$, $\ \begin{cases}x=2t+3\\y=2t+4\\z=4t-2\end{cases}$.`),
    position: W(T`Wzajemne położenie prostych: (1) czy $\vec v_1\parallel\vec v_2$? (2) przyrównujemy postaci parametryczne (różne parametry $t$, $s$!) i szukamy punktu wspólnego`,
      T`Równoległe wektory: proste równoległe (albo pokrywają się, jeśli mają wspólny punkt).`,
      T`Nierównoległe: z dwóch równań liczymy $t$ i $s$, wstawiamy do trzeciego. Zgadza się — przecinają się; nie zgadza — <b>skośne</b> (brak punktów wspólnych).`,
      NL + T`$l_1:\ x=t,\ y=\frac13t,\ z=t+1$; $\ l_2:\ x=3s+2,\ y=-s,\ z=2s+1$. Z $t=3s+2$ i $\frac13t=-s$: $s+\frac23=-s\Rightarrow s=-\frac13$. Trzecie: $t+1=2s+1$ daje $s=-2$ — sprzeczność, proste skośne.`,
      UW + T`dla drugiej prostej bierzemy inną literę parametru ($s$), bo punkt wspólny może mieć różne $t$ i $s$.`),
    parplperp: W(T`Prosta równoległa do płaszczyzny $\pi$ i prostopadła do prostej $l_1$: $\ \vec v=\vec n_\pi\times\vec v_{l_1}$`,
      T`Równoległa do $\pi$ — prostopadła do $\vec n_\pi$; prostopadła do $l_1$ — prostopadła do $\vec v_{l_1}$. Prostopadły do obu jest iloczyn wektorowy.`,
      T`Gdy $l_1$ jest dana jako dwie płaszczyzny, najpierw $\vec v_{l_1}=\vec n_1\times\vec n_2$.`,
      NL + T`$\vec v_{l_1}=[1,-1,-2]\times[0,1,-3]=[5,3,1]$, $\vec n_\pi=[1,1,-3]$: $\vec v=[1,1,-3]\times[5,3,1]=[10,-16,-2]$.`),
    planevecs: W(T`Płaszczyzna przez punkt $P$ równoległa do wektorów $\vec a$, $\vec b$: $\ \vec n=\vec a\times\vec b$`,
      T`Iloczyn wektorowy dwóch wektorów leżących w płaszczyźnie (równoległych do niej) daje wektor do niej prostopadły.`,
      NL + T`$\vec a=[-1,3,0]$, $\vec b=[3,1,-5]$, $P(0,1,0)$: $\vec n=[-15,-5,-10]$, $\ -15(x-0)-5(y-1)-10z=0$, czyli $3x+y+2z-1=0$.`),
    plperpl: W(T`Płaszczyzna przez $P$, prostopadła do $\pi_1$ i równoległa do prostej $l$: $\ \vec n_\pi=\vec n_{\pi_1}\times\vec v_l$`,
      T`$\pi\perp\pi_1$ — wektor $\vec n_{\pi_1}$ leży „w” płaszczyźnie $\pi$; $\pi\parallel l$ — wektor $\vec v_l$ też leży w $\pi$. Normalna $\pi$ jest prostopadła do obu.`,
      NL + T`$\vec n_{\pi_1}=[3,-1,-1]$, $l:\ x=3y=z+1$, $\vec v_l=\left[1,\frac13,1\right]$: $\vec n=\left[-\frac23,-4,2\right]$. $\ -\frac23(x-2)-4y+2(z-1)=0$, mnożymy przez $-\frac32$: $x+6y-3z+1=0$.`),
    kratio: W(T`Płaszczyzny równoległe $\iff\dfrac{A_1}{A_2}=\dfrac{B_1}{B_2}=\dfrac{C_1}{C_2}$ (albo $\vec n_{\pi_1}\parallel\vec n_{\pi_2}$)`,
      T`Z dwóch ułamków z $k$ robimy równanie („na krzyż”), rozwiązujemy, a potem <b>sprawdzamy trzeci ułamek</b> — rozwiązanie musi spełniać wszystkie równości.`,
      T`Mianowniki nie mogą być zerem — zapisz dziedzinę, np. $k\in\mathbb R\setminus\{-1,0\}$.`,
      NL + T`$\frac2k=\frac k2=\frac1{k-1}$: z $\frac2k=\frac k2$ jest $k^2=4$, $k=\pm2$. Dla $k=2$: $\frac22=1=\frac11$ ✓; dla $k=-2$: $-1\neq\frac1{-3}$ ✗. Wynik $k=2$.`),
    kperp2: W(T`Płaszczyzny prostopadłe $\iff\vec n_{\pi_1}\circ\vec n_{\pi_2}=0$`,
      T`Wymnażamy iloczyn skalarny, porządkujemy i rozwiązujemy równanie (często kwadratowe: $\Delta=b^2-4ac$).`,
      NL + T`$[1,k+1,6]\circ[k+1,4k,11+k^2]=k+1+4k(k+1)+6(11+k^2)=10k^2+5k+67$. $\Delta=25-40\cdot67<0$ — brak rozwiązań.`),
    pdist2: W(T`Odległość płaszczyzn równoległych: bierzemy dowolny punkt $P$ jednej z nich i liczymy $d=\dfrac{|Ax_0+By_0+Cz_0+D|}{\sqrt{A^2+B^2+C^2}}$ dla drugiej`,
      T`Punkt najłatwiej dostać, wstawiając $x=0$, $y=0$ i licząc $z$.`,
      NL + T`$\pi_1:\ 6x-3y+6z+5=0$, $\pi_2:\ 4x-2y+4z-3=0$. Na $\pi_2$: $x=y=0\Rightarrow z=\frac34$. $\ d=\frac{|6\cdot\frac34+5|}{\sqrt{36+9+36}}=\frac{\frac{19}2}{9}=\frac{19}{18}$.`),
    cmul: W(T`Mnożenie liczb zespolonych: $(a+bi)(c+di)$ — mnożymy „każdy przez każdy” i podstawiamy $i^2=-1$`,
      T`$(a+bi)(c+di)=ac+adi+bci+bdi^2=(ac-bd)+(ad+bc)i$.`,
      NL + T`$(3+7i)(-2+i)=-6+3i-14i+7i^2=-6-11i-7=-13-11i$.`,
      UW + T`przy sumowaniu pilnuj znaków części urojonej: $-11i-33i=-44i$.`),
    modulus: W(T`Moduł: $|z|=\sqrt{(\operatorname{Re}z)^2+(\operatorname{Im}z)^2}$; postać trygonometryczna $z=|z|(\cos\varphi+i\sin\varphi)$, $\cos\varphi=\frac{\operatorname{Re}z}{|z|}$, $\sin\varphi=\frac{\operatorname{Im}z}{|z|}$`,
      T`$z=a+bi$ to punkt $(a,b)$: $\operatorname{Re}z=a$ (część rzeczywista, oś $x$), $\operatorname{Im}z=b$ (część urojona, oś $y$). $|z|$ — odległość od zera.`,
      NL + T`$z=2+3i$: $|z|=\sqrt{4+9}=\sqrt{13}$, $\cos\varphi=\frac{2}{\sqrt{13}}$, $\sin\varphi=\frac{3}{\sqrt{13}}$.`),
  });

  // iloczyn wektorowy rozpisany jak w zeszycie: wyznacznik → trzy wyznaczniki 2×2 → liczby
  function crossExp(a, b, res) {
    a = qv(a); b = qv(b);
    const t = x => { const s = qt(x); return s[0] === '-' ? '(' + s + ')' : s; };
    const m2 = (p, q, r, s) => T`\begin{vmatrix}${qt(p)}&${qt(q)}\\${qt(r)}&${qt(s)}\end{vmatrix}`;
    const pr = (p, q, r, s) => T`${t(p)}\cdot${t(q)}-${t(r)}\cdot${t(s)}`;
    const c = [qsub(qmul(a[1], b[2]), qmul(a[2], b[1])), qsub(qmul(a[2], b[0]), qmul(a[0], b[2])), qsub(qmul(a[0], b[1]), qmul(a[1], b[0]))];
    // każda współrzędna w osobnym wierszu (na telefonie jeden pod drugim, na komputerze w jednej linijce)
    return T`\begin{aligned}&\begin{vmatrix}\vec i&\vec j&\vec k\\${a.map(qt).join('&')}\\${b.map(qt).join('&')}\end{vmatrix}=\left[${m2(a[1], a[2], b[1], b[2])},\ -${m2(a[0], a[2], b[0], b[2])},\ ${m2(a[0], a[1], b[0], b[1])}\right]\\&\vec i:\ ${pr(a[1], b[2], a[2], b[1])}=${qt(c[0])};\\&\vec j:\ -(${pr(a[0], b[2], a[2], b[0])})=${qt(c[1])};\\&\vec k:\ ${pr(a[0], b[1], a[1], b[0])}=${qt(c[2])}\end{aligned}` + (res ? T`$$ czyli $$${res}` : '');
  }
  // przez jaką liczbę mnożymy wektor v (wymierny), żeby dostać całkowity d
  function factorTex(v, d) { const w = qv(v); const i = w.findIndex(x => x[0]); return qt(qdiv([d[i], 1], w[i])); }
  // wektor wymierny → całkowity, bez wspólnego dzielnika, zwrot bez zmian; zwraca też opis kroku (pusty, gdy nic nie trzeba)
  function simplify(v, name) {
    const w = qv(v), L = w.reduce((m, x) => lcm(m, x[1]), 1), z = w.map(x => x[0] * L / x[1]), g = K.gcdA(z) || 1, d = z.map(x => x / g);
    const f = Q(L, g); if (f[0] === 1 && f[1] === 1) return { d, text: '' };
    const how = f[1] === 1 ? T`mnożymy go przez $${f[0]}$` : f[0] === 1 ? T`dzielimy go przez $${f[1]}$` : T`mnożymy go przez $${qt(f)}$`;
    const why = L > 1 ? 'żeby pozbyć się ułamków' : 'żeby skrócić liczby';
    return { d, text: T`Wektor wolno pomnożyć przez dowolną liczbę $\neq0$ — kierunek się nie zmienia. ${why[0].toUpperCase() + why.slice(1)}, ${how}: $${name ? name + '=' : ''}${qvTex(v)}\to${vt(d, '[]')}$.` };
  }
  A.KK = { simplify, crossExp, factorTex, lcm, qv, qvTex, intDir, scaleOf, crossQ, dotQ, term, canonTex, canonDir, canonPt, canonRead, rndTerms, casesTex, lineAns, plT };
  A.IDEAS = {}; // plany rozwiązań ustawiają pliki k1–k3
  // wszystkie zadania trafiają do jednej listy (składa ją k3.js)
  A.ZQ = []; A.addTasks = L => { A.ZQ.push(...L.tasks); };
})(typeof window !== 'undefined' ? window : globalThis);
