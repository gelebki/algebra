/* Kolokwium (Zestaw 0) — wspólne narzędzia: ułamki, pierwiastki, wektory, macierze, zapis prostych i płaszczyzn,
   budowa pytań ABCD z typowymi błędami oraz biblioteka wzorów (A.WZ). */
(function (G) {
  'use strict';
  const A = G.AQ, R = A.R, T = String.raw;

  /* ---------- liczby ---------- */
  const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
  const gcdA = arr => arr.reduce((g, x) => gcd(g, x), 0);
  // ułamki jako [p, q], q > 0, skrócone
  const Q = (p, q = 1) => { if (q < 0) { p = -p; q = -q; } const g = gcd(p, q) || 1; return [p / g, q / g]; };
  const qadd = (x, y) => Q(x[0] * y[1] + y[0] * x[1], x[1] * y[1]);
  const qsub = (x, y) => Q(x[0] * y[1] - y[0] * x[1], x[1] * y[1]);
  const qmul = (x, y) => Q(x[0] * y[0], x[1] * y[1]);
  const qdiv = (x, y) => Q(x[0] * y[1], x[1] * y[0]);
  const qi = x => (Array.isArray(x) ? x : [x, 1]);
  // TeX ułamka: -\frac{3}{4}
  const qt = x => { x = qi(x); x = Q(x[0], x[1]); return x[1] === 1 ? String(x[0]) : (x[0] < 0 ? '-' : '') + T`\frac{${Math.abs(x[0])}}{${x[1]}}`; };
  const par = s => (/^-/.test(s) ? '(' + s + ')' : s);
  const parL = s => (/^-|\\frac/.test(s) && /^-/.test(s) ? T`\left(${s}\right)` : s);
  // współczynnik przed literą: 1 → '', -1 → '-'
  const coef = c => (c === 1 ? '' : c === -1 ? '-' : String(c));

  /* ---------- pierwiastki ---------- */
  // n = k^2 * m, m bez kwadratów
  function sqf(n) { let k = 1, m = n; for (let d = 2; d * d <= m; d++) while (m % (d * d) === 0) { m /= d * d; k *= d; } return [k, m]; }
  const sqrtTex = n => { if (n === 0) return '0'; const [k, m] = sqf(n); return m === 1 ? String(k) : (k === 1 ? '' : k) + T`\sqrt{${m}}`; };
  // (p/q)·√m w najprostszej postaci
  function rsTex(p, q, m) {
    if (p === 0) return '0';
    const [k, mm] = sqf(m); p *= k; const f = Q(p, q); const s = f[0] < 0 ? '-' : '', a = Math.abs(f[0]), b = f[1];
    const rt = mm === 1 ? '' : T`\sqrt{${mm}}`;
    if (!rt) return qt(f);
    const num = (a === 1 ? '' : a) + rt;
    return b === 1 ? s + num : s + T`\frac{${num}}{${b}}`;
  }
  // num / √N, usuwamy niewymierność z mianownika
  function divSqrtTex(num, N) {
    if (num === 0) return '0';
    const [k, m] = sqf(N); // √N = k√m;  num/(k√m) = num√m/(k m)
    return rsTex(num, k * m, m);
  }
  const divSqrtVal = (num, N) => num / Math.sqrt(N);

  /* ---------- wektory ---------- */
  const V = {
    add: (a, b) => a.map((x, i) => x + b[i]),
    sub: (a, b) => a.map((x, i) => x - b[i]),
    sc: (k, a) => a.map(x => k * x),
    dot: (a, b) => a.reduce((s, x, i) => s + x * b[i], 0),
    cross: (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]],
    n2: a => a.reduce((s, x) => s + x * x, 0),
    triple: (a, b, c) => V.dot(V.cross(a, b), c),
    zero: a => a.every(x => x === 0),
    // wektor „pierwotny”: dzielimy przez NWD, pierwsza niezerowa współrzędna dodatnia
    prim: a => { const g = gcdA(a) || 1; let v = a.map(x => x / g); const f = v.find(x => x !== 0); if (f < 0) v = v.map(x => -x); return v.map(x => x || 0); },
    par: (a, b) => V.zero(V.cross(a, b)),
    rnd: (m = 4, nz = true) => { let v; do { v = [R.int(-m, m), R.int(-m, m), R.int(-m, m)]; } while (nz && V.zero(v)); return v; },
  };
  const vt = (v, br = '()') => br[0] + v.map(x => qt(x)).join(',\\ ') + br[1];
  const vtx = v => T`\left[${v.map(x => qt(x)).join(',\\ ')}\right]`; // wektor w nawiasie kwadratowym
  const ptx = (name, p) => name + vt(p);

  // wyraz liniowy: sumy c_i·x_i, np. [2,-1,0], ['x','y','z'] → 2x - y
  function linTex(cs, xs, c0) {
    let s = '';
    cs.forEach((c, i) => { if (!c) return; const a = Math.abs(c), t = (a === 1 ? '' : a) + xs[i]; s += s ? (c < 0 ? ' - ' : ' + ') + t : (c < 0 ? '-' : '') + t; });
    if (c0) s += s ? (c0 < 0 ? ' - ' : ' + ') + Math.abs(c0) : String(c0);
    return s || '0';
  }
  // płaszczyzna Ax+By+Cz+D=0, pl = [A,B,C,D]
  const planeNorm = pl => { const g = gcdA(pl) || 1; let p = pl.map(x => x / g); const f = p.slice(0, 3).find(x => x !== 0); if (f < 0) p = p.map(x => -x); return p.map(x => x || 0); };
  const planeTex = (pl, name = '') => (name ? name + ':\\ ' : '') + linTex(pl.slice(0, 3), ['x', 'y', 'z'], pl[3]) + ' = 0';
  const planeThrough = (P, n) => planeNorm([n[0], n[1], n[2], -V.dot(n, P)]);
  // prosta na płaszczyźnie Ax+By+C=0
  const line2Norm = l => { const g = gcdA(l) || 1; let p = l.map(x => x / g); const f = p.slice(0, 2).find(x => x !== 0); if (f < 0) p = p.map(x => -x); return p.map(x => x || 0); };
  const line2Tex = (l, name = '') => (name ? name + ':\\ ' : '') + linTex(l.slice(0, 2), ['x', 'y'], l[2]) + ' = 0';
  // prosta w przestrzeni: postać parametryczna (wektorowa) i kierunkowa
  const lineTex = (P, v, name = '') => (name ? name + ':\\ ' : '') + T`(x,y,z)=${vt(P)}+t${vt(v)}`;
  function lineCases(P, v, name = '') {
    const r = ['x', 'y', 'z'].map((x, i) => { const d = v[i], p = P[i]; if (!d) return x + '=' + p; const t = (Math.abs(d) === 1 ? (d < 0 ? '-' : '') : d) + 't'; return x + '=' + (p ? p + (d < 0 ? '' : '+') + t : t); });
    return (name ? name + ':\\ ' : '') + T`\begin{cases}${r.join('\\\\')}\end{cases}`;
  }
  function lineCanon(P, v, name = '') {
    const part = (x, p, d) => { const num = p === 0 ? x : x + (p > 0 ? '-' + p : '+' + (-p)); return T`\frac{${num}}{${d}}`; };
    return (name ? name + ':\\ ' : '') + ['x', 'y', 'z'].map((x, i) => part(x, P[i], v[i])).join('=');
  }

  /* ---------- macierze (wpisy: liczby lub ułamki [p,q]) ---------- */
  const M = {
    tex: (m, br = 'bmatrix') => T`\begin{${br}}${m.map(r => r.map(x => qt(x)).join('&')).join('\\\\')}\end{${br}}`,
    mul: (a, b) => a.map((r, i) => b[0].map((_, j) => r.reduce((s, x, k) => s + x * b[k][j], 0))),
    det2: m => m[0][0] * m[1][1] - m[0][1] * m[1][0],
    det3: m => m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]),
    minor: (m, i, j) => m.filter((_, r) => r !== i).map(r => r.filter((_, c) => c !== j)),
    cof: m => m.map((r, i) => r.map((_, j) => ((i + j) % 2 ? -1 : 1) * M.det2(M.minor(m, i, j)))),
    T: m => m[0].map((_, j) => m.map(r => r[j])),
    col: (m, j, b) => m.map((r, i) => r.map((x, k) => (k === j ? b[i] : x))),
    rnd: (lo = -3, hi = 5) => [0, 1, 2].map(() => [0, 1, 2].map(() => R.int(lo, hi))),
    // macierz z ułamkami: adj/det
    divQ: (m, d) => m.map(r => r.map(x => Q(x, d))),
  };
  // Sarrus: zapis rachunku
  function sarrusTex(m) {
    const p = (a, b, c) => [a, b, c].map(x => par(String(x))).join('\\cdot ');
    const plus = [p(m[0][0], m[1][1], m[2][2]), p(m[0][1], m[1][2], m[2][0]), p(m[0][2], m[1][0], m[2][1])];
    const minus = [p(m[0][2], m[1][1], m[2][0]), p(m[0][0], m[1][2], m[2][1]), p(m[0][1], m[1][0], m[2][2])];
    const vp = [m[0][0] * m[1][1] * m[2][2], m[0][1] * m[1][2] * m[2][0], m[0][2] * m[1][0] * m[2][1]];
    const vm = [m[0][2] * m[1][1] * m[2][0], m[0][0] * m[1][2] * m[2][1], m[0][1] * m[1][0] * m[2][2]];
    return { plus, minus, vp, vm, line: T`\det A=${plus.join('+')}-${minus.map(x => x).join('-')}` };
  }
  // układ równań 3x3 jako TeX
  const sysTex = (m, b, xs = ['x_1', 'x_2', 'x_3']) => T`\begin{cases}${m.map((r, i) => linTex(r, xs) + '=' + b[i]).join('\\\\')}\end{cases}`;

  /* ---------- pytania ABCD ---------- */
  const norm = s => String(s).replace(/\s|\\,|\\left|\\right|\\ /g, '');
  const txtField = () => ({ label: 'odpowiedź', kind: 'yesno', ans: true });
  // zapas, gdy błędne odpowiedzi się pokryły: bliskie wartości dla liczby całkowitej
  function fill(tex, mc, seen) {
    // liczba całkowita lub ułamek, opcjonalnie z przedrostkiem „k=”
    const t = norm(tex), m = t.match(/^((?:k|\\alpha)=)?(-?)(?:(\d+)|\\frac\{(\d+)\}\{(\d+)\})$/);
    const mv = tex.match(/^(.*?)([([])(-?\d+(?:,\\ -?\d+)+)([)\]])$/);
    if (mv) { // wektor/punkt o współrzędnych całkowitych: typowe pomyłki w jednej współrzędnej
      const xs = mv[3].split(',\\ ').map(Number), out = c => mv[1] + mv[2] + c.join(',\\ ') + mv[4];
      const cands = [[xs.map((x, i) => (i === xs.length - 1 ? -x : x)), 'Zły znak ostatniej współrzędnej.'], [xs.map((x, i) => (i === 1 ? x + 1 : x)), 'Pomyłka rachunkowa w drugiej współrzędnej.'], [xs.map((x, i) => (i === 0 ? x - 1 : x)), 'Pomyłka rachunkowa w pierwszej współrzędnej.']];
      for (const [c, why] of cands) { if (mc.length >= 3) break; const tx = out(c), k = norm(tx); if (seen.has(k) || sameAns(tex, tx) || mc.some(m => sameAns(m.tex, tx))) continue; seen.add(k); mc.push({ tex: tx, why }); }
      return;
    }
    if (!m) return;
    const pre = m[1] || '', s = m[2] ? -1 : 1, v = m[3] ? [s * +m[3], 1] : [s * +m[4], +m[5]];
    const cands = [[[-v[0], v[1]], 'Zły znak wyniku.'], [[v[0] + v[1], v[1]], 'Pomyłka rachunkowa.'], [[v[0] - v[1], v[1]], 'Pomyłka rachunkowa.'], [[2 * v[0], v[1]], 'Wynik policzony podwójnie.'], [[v[0] + 2 * v[1], v[1]], 'Pomyłka rachunkowa.']];
    for (const [x, why] of cands) {
      if (mc.length >= 3) break; const tx = pre + qt(x), k = norm(tx); if (seen.has(k) || sameAns(tex, tx) || mc.some(m => sameAns(m.tex, tx))) continue; seen.add(k); mc.push({ tex: tx, why });
    }
  }
  /* --- równoważność odpowiedzi: błędna opcja nie może być poprawną w innej postaci --- */
  function brc(s, i) { let d = 0; for (let k = i; k < s.length; k++) { if (s[k] === '{') d++; else if (s[k] === '}') { d--; if (!d) return k; } } throw new Error('nawias'); }
  function tex2expr(t) {
    const s = t.replace(/\\left|\\right/g, '').replace(/\\[ ,;!]|\\quad/g, ' ').replace(/\\[dt]frac/g, '\\frac');
    let out = '';
    for (let i = 0; i < s.length;) {
      if (s.startsWith('\\frac', i)) { const a0 = s.indexOf('{', i), a1 = brc(s, a0), b1 = brc(s, a1 + 1); out += '((' + tex2expr(s.slice(a0 + 1, a1)) + ')/(' + tex2expr(s.slice(a1 + 2, b1)) + '))'; i = b1 + 1; continue; }
      if (s.startsWith('\\sqrt[', i)) { const n1 = s.indexOf(']', i), a1 = brc(s, n1 + 1); out += '((' + tex2expr(s.slice(n1 + 2, a1)) + ')^(1/' + s.slice(i + 6, n1) + '))'; i = a1 + 1; continue; }
      if (s.startsWith('\\sqrt', i)) { const a0 = s.indexOf('{', i), a1 = brc(s, a0); out += 'sqrt(' + tex2expr(s.slice(a0 + 1, a1)) + ')'; i = a1 + 1; continue; }
      if (s.startsWith('\\cos', i) || s.startsWith('\\sin', i)) {
        const f = s.slice(i + 1, i + 4); i += 4; let arg;
        if (s.startsWith('\\frac', i)) { const a0 = s.indexOf('{', i), a1 = brc(s, a0), b1 = brc(s, a1 + 1); arg = tex2expr(s.slice(i, b1 + 1)); i = b1 + 1; }
        else { const m = s.slice(i).match(/^(\d*\\pi|\d+)/); arg = tex2expr(m[0]); i += m[0].length; }
        out += f + '(' + arg + ')'; continue;
      }
      if (s.startsWith('\\pi', i)) { out += 'pi'; i += 3; continue; }
      if (s.startsWith('\\cdot', i)) { out += '*'; i += 5; continue; }
      out += s[i] === '{' ? '(' : s[i] === '}' ? ')' : s[i]; i++;
    }
    return out;
  }
  const tval = t => A.evaluate(A.parse(tex2expr(t), []), {});
  const nums = s => s.split(/,\\ |,\s*/).map(x => tval(x).re);
  const cl = (a, b) => A.C.abs(A.C.sub(a, b)) < 1e-7 * Math.max(1, A.C.abs(a));
  const prop = (a, b) => { const i = a.findIndex(x => Math.abs(x) > 1e-12); if (i < 0) return b.every(x => Math.abs(x) < 1e-12); const r = b[i] / a[i]; return r !== 0 && a.every((x, k) => Math.abs(x * r - b[k]) < 1e-9); };
  function planeC(t) { const lhs = t.replace(/\s/g, '').replace(/=0$/, ''); const c = { x: 0, y: 0, z: 0, '': 0 }; for (const m of lhs.matchAll(/([+-]?)(\d*)([xyz]?)/g)) { if (!m[0] || (!m[2] && !m[3])) continue; c[m[3]] += (m[1] === '-' ? -1 : 1) * (m[2] ? +m[2] : 1); } return [c.x, c.y, c.z, c['']]; }
  function canon(t) {
    t = t.trim();
    if (/^\\text\{/.test(t)) return { k: 'text', v: t };
    if (/^z_[01]=/.test(t)) return { k: 'cset', v: t.split(',\\quad ').map(p => tval(p.replace(/^z_\d+=/, ''))) };
    if (/bmatrix/.test(t)) { const pre = t.slice(0, t.indexOf('\\begin')), f = pre ? tval(pre === '-' ? '-1' : pre).re : 1; return { k: 'mat', v: t.match(/\\begin\{bmatrix\}([\s\S]*)\\end\{bmatrix\}/)[1].split('\\\\').map(r => r.split('&').map(x => f * tval(x).re)) }; }
    if (/^(?:l_?\d?:\\ )?\\begin\{cases\}x=/.test(t)) { // prosta w postaci parametrycznej x=…, y=…, z=…
      const rows = t.match(/\\begin\{cases\}([\s\S]*?)\\end\{cases\}/)[1].split('\\\\').map(r => r.split('=')[1]);
      const at = tt => rows.map(e => A.evaluate(A.parse(tex2expr(e), ['t']), { t: tt }).re);
      const P0 = at(0), P1 = at(1);
      return { k: 'line', P: P0, v: P1.map((x, i) => x - P0[i]) };
    }
    if (/^\(x,y,z\)=/.test(t)) { const m = t.match(/=\(([^)]*)\)\+t\(([^)]*)\)/); return { k: 'line', P: nums(m[1]), v: nums(m[2]) }; }
    if (/^\(x_1,x_2,x_3\)=t/.test(t)) return { k: 'ker', v: nums(t.match(/t\(([^)]*)\)/)[1]) };
    if (/^\(x_1,x_2,x_3\)=/.test(t)) return { k: 'tup', v: nums(t.match(/=\(([^)]*)\)/)[1]) };
    if (/= 0$/.test(t) && /[xyz]/.test(t)) return { k: 'plane', v: planeC(t) };
    if (/^\\alpha\\neq/.test(t)) return { k: 'aneq', v: tval(t.replace('\\alpha\\neq', '')) };
    if (/^\\alpha=/.test(t)) return { k: 'aeq', v: tval(t.replace('\\alpha=', '')) };
    if (/^k=/.test(t)) return { k: 'num', v: tval(t.slice(2)) };
    if (/^[([]/.test(t)) return { k: 'tup', v: nums(t.slice(1, -1)) };
    return { k: 'num', v: tval(t) };
  }
  function equiv(a, b) {
    if (a.k !== b.k) return false;
    switch (a.k) {
      case 'text': return a.v === b.v;
      case 'cset': return a.v.length === b.v.length && a.v.every(x => b.v.some(y => cl(x, y))) && b.v.every(x => a.v.some(y => cl(x, y)));
      case 'mat': return a.v.every((r, i) => r.every((x, j) => Math.abs(x - b.v[i][j]) < 1e-9));
      case 'line': { const d = a.P.map((x, i) => b.P[i] - x); return prop(a.v, b.v) && (d.every(x => Math.abs(x) < 1e-12) || prop(a.v, d)); }
      case 'ker': case 'plane': return prop(a.v, b.v);
      case 'tup': return a.v.length === b.v.length && a.v.every((x, i) => Math.abs(x - b.v[i]) < 1e-9);
      default: return cl(a.v, b.v);
    }
  }
  // true, gdy t2 to ta sama odpowiedź co t1 (w innym zapisie); przy błędzie parsowania — porównanie tekstu
  const sameAns = (t1, t2) => { try { return equiv(canon(t1), canon(t2)); } catch (e) { return norm(t1) === norm(t2); } };
  function distract(tex, wrong) {
    const seen = new Set([norm(tex)]), mc = [];
    for (const [t, why] of wrong) { if (t == null) continue; const k = norm(t); if (!t || seen.has(k) || mc.length >= 3 || sameAns(tex, t) || mc.some(m => sameAns(m.tex, t))) continue; seen.add(k); mc.push({ tex: t, why }); }
    fill(tex, mc, seen);
    // zapas dla płaszczyzn/prostych (inny wyraz wolny) i zbiorów pierwiastków (sprzężone, przeciwne)
    if (mc.length < 3) {
      const extra = [];
      if (/= 0$/.test(tex) && /[xyz]/.test(tex)) { const p = planeC(tex), xs = /z/.test(tex) ? 3 : 2, cs = xs === 3 ? p : [p[0], p[1], p[3]], g = gcdA(cs.slice(0, xs)) || 1; const mk2 = d => { const q = cs.slice(); q[xs] += d; return xs === 3 ? planeTex(planeNorm(q)) : line2Tex(line2Norm(q)); }; extra.push([mk2(g), 'Błąd w wyrazie wolnym — sprawdź, czy podany punkt spełnia równanie.'], [mk2(-g), 'Błąd w wyrazie wolnym — sprawdź, czy podany punkt spełnia równanie.']); }
      if (/^z_[01]=/.test(tex)) { const pre = /^z_0=/.test(tex) ? 0 : 1; const zs = canon(tex).v, out = f => zs.map((z, j) => 'z_' + (j + pre) + '=' + A.niceC(f(z))).join(',\\quad '); extra.push([out(z => A.C.mul(z, A.C.C(0, 1))), 'Sprawdź kąty — pierwiastki są obrócone o $\\frac{\\pi}{2}$.'], [out(z => A.C.mul(z, A.C.C(2, 0))), 'Sprawdź moduł wyniku.']); }
      for (const [t, why] of extra) { if (mc.length >= 3) break; const k = norm(t); if (seen.has(k) || sameAns(tex, t) || mc.some(m => sameAns(m.tex, t))) continue; seen.add(k); mc.push({ tex: t, why }); }
    }
    return mc;
  }
  // jeden wynik
  function mk(o) {
    const it = { label: o.label, gk: o.gk, q: o.q, fields: [txtField()], mcCorrect: o.tex, mc: distract(o.tex, o.wrong || []), sol: o.steps, steps: o.steps };
    if (o.idea) it.idea = o.idea;
    return it;
  }
  // kilka wyników — odpytywane po kolei (część 1 z n …)
  function mkMulti(o) {
    const fields = o.parts.map(p => Object.assign(txtField(), { label: p.label, mcCorrect: p.tex, mc: distract(p.tex, p.wrong || []) }));
    const it = { label: o.label, gk: o.gk, q: o.q, pairs: true, fields, sol: o.steps, steps: o.steps };
    if (o.idea) it.idea = o.idea;
    return it;
  }
  const yesNo = (label, ok, whyNo) => ({ label, tex: ok ? T`\text{tak}` : T`\text{nie}`, wrong: [[ok ? T`\text{nie}` : T`\text{tak}`, whyNo || 'Sprawdź rachunek jeszcze raz.']] });

  /* ---------- wzory ---------- */
  const W = (f, ...d) => ({ f, d });
  A.WZ = A.WZ || {};
  A.wzoryFor = function (task, item, gk, cur) {
    const ids = typeof task.wzIds === 'function' ? task.wzIds(cur || item, gk) : (task.wzIds || []);
    return ids.map(id => (task.wzLib || A.WZ)[id]).filter(Boolean);
  };
  // pełna treść zadania: ogólne polecenie z kartki bywa bez danych, więc dopisujemy konkretne podpunkty
  const addList0 = A.addList;
  A.addList = function (L) {
    for (const t of L.tasks) {
      // plan rozwiązania („Pomysł”) — pokazywany nad przykładem na innych liczbach
      const idea = (A.IDEAS || {})[t.id];
      if (idea) {
        t.items.forEach(it => { if (!it.idea) it.idea = idea; });
        if (t.gen) { const g0 = t.gen; t.gen = (...a) => { const it = g0(...a); if (it && !it.idea) it.idea = idea; return it; }; }
      }
      if (t.full) continue;
      if (t.items.length === 1) t.statement = t.items[0].q;
      else t.statement = t.statement + '<br>' + t.items.map(it => '<b>' + it.label + ')</b> ' + it.q).join('<br>');
    }
    addList0(L);
  };
  // generator z ponawianiem (odrzuca „brzydkie” losowania)
  const retry = (fn, n = 200) => { for (let k = 0; k < n; k++) { const r = fn(); if (r) return r; } throw new Error('generator: brak przykładu'); };

  // A(x-x0)+B(y-y0)+C(z-z0)=0 bez zbędnych zer: x-0 → x, x-(-2) → x+2, współczynnik 1 → nic
  function pnTex(n, P, xs = ['x', 'y', 'z']) {
    let s = '';
    n.forEach((c, i) => {
      if (!c) return;
      const inner = P[i] === 0 ? xs[i] : '(' + xs[i] + (P[i] > 0 ? '-' + P[i] : '+' + (-P[i])) + ')';
      const a = Math.abs(c), t = (a === 1 ? '' : a) + inner;
      s += s ? (c < 0 ? '-' : '+') + t : (c < 0 ? '-' : '') + t;
    });
    return s + '=0';
  }
  A.K = { sameAns, pnTex, T, R, gcd, gcdA, Q, qadd, qsub, qmul, qdiv, qt, par, parL, coef, sqf, sqrtTex, rsTex, divSqrtTex, divSqrtVal, V, vt, vtx, ptx, linTex,
    planeNorm, planeTex, planeThrough, line2Norm, line2Tex, lineTex, lineCases, lineCanon, M, sarrusTex, sysTex, norm, mk, mkMulti, yesNo, W, retry };
})(typeof window !== 'undefined' ? window : globalThis);
