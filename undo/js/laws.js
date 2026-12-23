/* Undo: the worlds themselves. Pure functions, no drawing, no DOM.
   Everything the visitor discovers is computed here, not scripted. */
(function (root) {
  'use strict';

  function rng(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  const mod = (a, n) => ((a % n) + n) % n;

  /* ───────── 1. The dark ─────────
     A small world of brightness that closes on itself both ways (W by H),
     and an eye of 49 receptors whose wiring has been shuffled. */
  const W = 14, H = 9, E = 7;

  function makeWorld(seed) {
    const r = rng(seed), n = W * H, white = [], out = [];
    for (let i = 0; i < n; i++) white.push(r() + r() + r() - 1.5);
    const s = 0.95;
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
      let v = 0;
      for (let dy = -4; dy <= 4; dy++) for (let dx = -4; dx <= 4; dx++)
        v += white[mod(y + dy, H) * W + mod(x + dx, W)] * Math.exp(-(dx * dx + dy * dy) / (2 * s * s));
      out.push(v);
    }
    // rank-normalise, so every brightness from 0 to 1 is used once
    const order = out.map((v, i) => [v, i]).sort((a, b) => a[0] - b[0]);
    const w = new Array(n);
    order.forEach(([, i], k) => { w[i] = k / (n - 1); });
    return w;
  }
  function wiring(seed) {
    const r = rng(seed), p = Array.from({ length: E * E }, (_, i) => i);
    for (let i = p.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [p[i], p[j]] = [p[j], p[i]]; }
    return p;
  }
  function sense(world, x, y, perm) {
    return perm.map(q => {
      const dx = (q % E) - 3, dy = Math.floor(q / E) - 3;
      return world[mod(y + dy, H) * W + mod(x + dx, W)];
    });
  }
  const keyOf = v => v.map(a => Math.round(a * 200).toString(36)).join('.');

  /* Where does each light belong? Uses nothing but how the lights agree
     across all the moments that have been seen. */
  function arrange(samples) {
    const n = samples[0].length, m = samples.length;
    const z = [];
    for (let i = 0; i < n; i++) {
      let mu = 0; for (const s of samples) mu += s[i]; mu /= m;
      let sd = 0; for (const s of samples) sd += (s[i] - mu) ** 2; sd = Math.sqrt(sd) || 1;
      z.push(samples.map(s => (s[i] - mu) / sd));
    }
    const D = Array.from({ length: n }, () => new Array(n).fill(Infinity));
    for (let i = 0; i < n; i++) {
      const row = [];
      for (let j = 0; j < n; j++) if (j !== i) {
        let c = 0; for (let k = 0; k < m; k++) c += z[i][k] * z[j][k];
        row.push([c > 0.02 ? Math.sqrt(-Math.log(Math.min(c, 0.9999))) : Infinity, j]);
      }
      row.sort((a, b) => a[0] - b[0]);
      for (const [d, j] of row.slice(0, 4)) { D[i][j] = Math.min(D[i][j], d); D[j][i] = D[i][j]; }
      D[i][i] = 0;
    }
    for (let k = 0; k < n; k++) for (let i = 0; i < n; i++) for (let j = 0; j < n; j++)
      if (D[i][k] + D[k][j] < D[i][j]) D[i][j] = D[i][k] + D[k][j];
    // classical scaling: the two strongest directions of the centred matrix
    const B = D.map(r => r.map(d => -0.5 * d * d));
    const rm = B.map(r => r.reduce((a, b) => a + b, 0) / n), g = rm.reduce((a, b) => a + b, 0) / n;
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) B[i][j] += g - rm[i] - rm[j];
    const axes = [], r = rng(5);
    for (let a = 0; a < 2; a++) {
      let v = Array.from({ length: n }, () => r() - 0.5), lam = 0;
      for (let it = 0; it < 400; it++) {
        const u = B.map(row => row.reduce((s, b, j) => s + b * v[j], 0));
        for (const [ov] of axes) { const d = u.reduce((s, b, j) => s + b * ov[j], 0); for (let j = 0; j < n; j++) u[j] -= d * ov[j]; }
        lam = Math.hypot(...u); v = u.map(q => q / lam);
      }
      axes.push([v, Math.sqrt(lam)]);
    }
    let P = Array.from({ length: n }, (_, i) => [axes[0][0][i] * axes[0][1], axes[1][0][i] * axes[1][1]]);
    // relax: true path lengths overstate diagonals, so let near neighbours decide
    for (let it = 0; it < 300; it++) {
      const Q = P.map(p => [0, 0, 0]);
      for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (i !== j) {
        const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d = Math.hypot(dx, dy) || 1e-6;
        const w = 1 / D[i][j] ** 4;
        Q[i][0] += w * (P[j][0] + dx / d * D[i][j]); Q[i][1] += w * (P[j][1] + dy / d * D[i][j]); Q[i][2] += w;
      }
      P = Q.map(q => [q[0] / q[2], q[1] / q[2]]);
    }
    const mx = Math.max(...P.map(p => Math.hypot(p[0], p[1])));
    return P.map(p => [p[0] / mx, p[1] / mx]);
  }

  /* A map that lays itself out: joined moments pull, all moments push.
     A spare fourth dimension lets it untangle, and is then squeezed away. */
  class Web {
    constructor() { this.n = []; this.e = []; this.r = rng(11); this.heat = 1; }
    add(parent) {
      const p = parent == null ? [0, 0, 0, 0] : this.n[parent].p, r = this.r;
      this.n.push({ p: p.map(v => v + (r() - 0.5) * 0.9), v: [0, 0, 0, 0] });
      this.heat = 1; return this.n.length - 1;
    }
    link(a, b) { this.e.push([a, b]); this.heat = 1; }
    step(squeeze) {
      const N = this.n, F = N.map(() => [0, 0, 0, 0]);
      for (let i = 0; i < N.length; i++) for (let j = i + 1; j < N.length; j++) {
        const a = N[i].p, b = N[j].p; let d2 = 0.05; const d = [0, 0, 0, 0];
        for (let k = 0; k < 4; k++) { d[k] = a[k] - b[k]; d2 += d[k] * d[k]; }
        const f = 0.55 / (d2 * Math.sqrt(d2)) + 0.012 / d2;
        for (let k = 0; k < 4; k++) { F[i][k] += d[k] * f; F[j][k] -= d[k] * f; }
      }
      for (const [i, j] of this.e) {
        const a = N[i].p, b = N[j].p, d = [0, 0, 0, 0]; let l = 1e-6;
        for (let k = 0; k < 4; k++) { d[k] = b[k] - a[k]; l += d[k] * d[k]; }
        l = Math.sqrt(l); const f = 1.1 * (l - 0.9) / l;
        for (let k = 0; k < 4; k++) { F[i][k] += d[k] * f; F[j][k] -= d[k] * f; }
      }
      const c = [0, 0, 0, 0]; let e = 0;
      for (let i = 0; i < N.length; i++) {
        F[i][3] -= N[i].p[3] * squeeze;
        for (let k = 0; k < 4; k++) {
          const q = N[i]; q.v[k] = (q.v[k] + F[i][k] * 0.09) * 0.82;
          q.v[k] = Math.max(-0.4, Math.min(0.4, q.v[k])); q.p[k] += q.v[k]; c[k] += q.p[k]; e += q.v[k] ** 2;
        }
      }
      for (const q of N) for (let k = 0; k < 3; k++) q.p[k] -= c[k] / N.length;
      this.heat = e / N.length;
    }
  }

  /* ───────── 2. The thing ─────────
     Solid forms as distance functions; y is up, coordinates within about 1. */
  const len = Math.hypot;
  const ell = (x, y, z, a, b, c) => { const k = len(x / a, y / b, z / c), q = len(x / a / a, y / b / b, z / c / c); return q ? k * (k - 1) / q : -Math.min(a, b, c); };
  const box = (x, y, z, a, b, c) => { const X = Math.abs(x) - a, Y = Math.abs(y) - b, Z = Math.abs(z) - c; return len(Math.max(X, 0), Math.max(Y, 0), Math.max(Z, 0)) + Math.min(Math.max(X, Y, Z), 0); };
  const cap = (x, y, z, a, b, r) => {
    const px = x - a[0], py = y - a[1], pz = z - a[2], bx = b[0] - a[0], by = b[1] - a[1], bz = b[2] - a[2];
    const h = Math.max(0, Math.min(1, (px * bx + py * by + pz * bz) / (bx * bx + by * by + bz * bz)));
    return len(px - bx * h, py - by * h, pz - bz * h) - r;
  };
  const smin = (a, b, k) => { const h = Math.max(k - Math.abs(a - b), 0) / k; return Math.min(a, b) - h * h * k / 4; };
  const THINGS = {
    hare(x, y, z) {
      let d = ell(x + 0.10, y + 0.30, z, 0.47, 0.36, 0.29);
      d = smin(d, ell(x + 0.30, y + 0.36, z, 0.32, 0.36, 0.33), 0.12);
      d = smin(d, ell(x - 0.40, y - 0.12, z, 0.235, 0.18, 0.155), 0.14);
      d = smin(d, cap(x, y, z, [0.30, 0.22, 0.07], [0.06, 0.80, 0.15], 0.062), 0.05);
      d = smin(d, cap(x, y, z, [0.30, 0.22, -0.07], [0.12, 0.84, -0.15], 0.062), 0.05);
      d = smin(d, cap(x, y, z, [0.26, -0.35, 0.13], [0.34, -0.68, 0.13], 0.07), 0.06);
      d = smin(d, cap(x, y, z, [0.26, -0.35, -0.13], [0.34, -0.68, -0.13], 0.07), 0.06);
      d = smin(d, cap(x, y, z, [-0.36, -0.66, 0.2], [0.0, -0.68, 0.22], 0.075), 0.06);
      d = smin(d, cap(x, y, z, [-0.36, -0.66, -0.2], [0.0, -0.68, -0.22], 0.075), 0.06);
      return Math.min(d, len(x + 0.62, y + 0.32, z) - 0.12);
    },
    chair(x, y, z) {
      let d = box(x, y + 0.08, z, 0.40, 0.055, 0.40);
      for (const sx of [-1, 1]) for (const sz of [-1, 1]) d = Math.min(d, box(x - sx * 0.34, y + 0.46, z - sz * 0.34, 0.055, 0.36, 0.055));
      for (const sz of [-1, 1]) d = Math.min(d, box(x + 0.34, y - 0.40, z - sz * 0.34, 0.055, 0.44, 0.055));
      d = Math.min(d, box(x + 0.34, y - 0.70, z, 0.05, 0.12, 0.34));
      return Math.min(d, box(x + 0.34, y - 0.32, z, 0.045, 0.07, 0.34));
    },
    hand(x, y, z) {
      let d = box(x, y + 0.22, z, 0.22, 0.24, 0.05) - 0.07;
      const f = [[-0.24, 0.10, -0.33, 0.52], [-0.08, 0.12, -0.11, 0.76], [0.08, 0.12, 0.11, 0.72], [0.23, 0.06, 0.31, 0.44]];
      for (const [a, b, c, e] of f) d = smin(d, cap(x, y, z, [a, b, 0], [c, e, 0.03], 0.06), 0.03);
      d = smin(d, cap(x, y, z, [-0.2, -0.28, 0.02], [-0.56, 0.08, 0.14], 0.088), 0.08);
      return smin(d, cap(x, y, z, [0, -0.45, 0], [0, -0.85, 0], 0.155), 0.1);
    }
  };
  /* Look straight at the thing, turned by yaw, and find where this line of sight lands. */
  const PITCH = 0.24, cp = Math.cos(PITCH), sp = Math.sin(PITCH);
  function toEye(p, yaw) { // object → eye
    const c = Math.cos(yaw), s = Math.sin(yaw), x = p[0] * c + p[2] * s, z = -p[0] * s + p[2] * c;
    return [x, p[1] * cp - z * sp, p[1] * sp + z * cp];
  }
  function toThing(x, y, z, yaw) { // eye → object
    const Y = y * cp + z * sp, Z = -y * sp + z * cp, c = Math.cos(yaw), s = Math.sin(yaw);
    return [x * c - Z * s, Y, x * s + Z * c];
  }
  function look(sdf, x, y, yaw) {
    let z = 1.15;
    for (let i = 0; i < 48; i++) {
      const p = toThing(x, y, z, yaw), d = sdf(p[0], p[1], p[2]);
      if (d < 0.006) {
        const e = 0.004, q = toThing(x, y, z - 0, yaw);
        const n = [sdf(q[0] + e, q[1], q[2]) - sdf(q[0] - e, q[1], q[2]), sdf(q[0], q[1] + e, q[2]) - sdf(q[0], q[1] - e, q[2]), sdf(q[0], q[1], q[2] + e) - sdf(q[0], q[1], q[2] - e)];
        const l = len(...n) || 1; return { p, n: n.map(v => v / l) };
      }
      z -= Math.max(d * 0.9, 0.006); if (z < -1.15) return null;
    }
    return null;
  }

  /* ───────── 3. The way round ───────── */
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const unit = a => { const l = len(a[0], a[1], a[2]) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };
  function spin(v, k, a) { // rotate v about unit k
    const c = Math.cos(a), s = Math.sin(a), d = dot(k, v) * (1 - c), x = cross(k, v);
    return [v[0] * c + x[0] * s + k[0] * d, v[1] * c + x[1] * s + k[1] * d, v[2] * c + x[2] * s + k[2] * d];
  }
  /* The smallest turn that takes direction a to direction b, applied to v.
     Carrying an arrow this way is what "never turning it" means on a curved ground. */
  function carry(v, a, b) {
    const k = cross(a, b), s = len(...k), c = dot(a, b);
    return s < 1e-12 ? v.slice() : spin(v, k.map(q => q / s), Math.atan2(s, c));
  }
  const corner = (a, b, c) => 2 * Math.atan2(dot(a, cross(b, c)), 1 + dot(a, b) + dot(b, c) + dot(c, a));
  /* What a closed walk encloses: the pole on its inner side, the solid angle, the turn. */
  function enclosed(path) {
    let n = [0, 0, 0];
    for (let i = 0; i < path.length; i++) { const c = cross(path[i], path[(i + 1) % path.length]); n = n.map((v, k) => v + c[k]); }
    let pole = len(...n) < 1e-6 ? path[0] : unit(n);
    let area = 0;
    for (let i = 0; i < path.length; i++) area += corner(pole, path[i], path[(i + 1) % path.length]);
    // walked the other way round, the same region sits on the right-hand side
    if (area > 2 * Math.PI) { area -= 4 * Math.PI; pole = pole.map(v => -v); }
    return { pole, area };
  }
  function isInside(q, path, pole) { // winding number, seen on a flat chart drawn from the far side
    const u = unit(Math.abs(pole[1]) < 0.9 ? cross(pole, [0, 1, 0]) : cross(pole, [1, 0, 0])), v = cross(pole, u);
    const chart = p => { const k = 1 / Math.max(1e-6, 1 + dot(p, pole)); return [dot(p, u) * k, dot(p, v) * k]; };
    const [qx, qy] = chart(q); let w = 0, a = chart(path[path.length - 1]);
    for (const p of path) {
      const b = chart(p);
      if ((a[1] <= qy) !== (b[1] <= qy) && ((b[0] - a[0]) * (qy - a[1]) / (b[1] - a[1]) + a[0] > qx)) w += b[1] > a[1] ? 1 : -1;
      a = b;
    }
    return w !== 0;
  }

  /* ───────── 4. The arrow ─────────
     Soft discs on a whole-number grid. Each step adds whole numbers computed
     from positions alone, so each step can be taken back without any error. */
  const BOX = 2 ** 30;
  class Gas {
    constructor(points, d, aspect, seed) { // points in units of box width
      const n = this.n = points.length, r = rng(seed || 3);
      this.d = Math.round(d * BOX); this.w = BOX; this.h = Math.round(BOX * aspect);
      this.x = new Float64Array(n); this.y = new Float64Array(n); this.vx = new Float64Array(n); this.vy = new Float64Array(n);
      this.t = 0;
      const g = () => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(2 * Math.PI * r());
      for (let i = 0; i < n; i++) {
        this.x[i] = Math.round(points[i][0] * BOX); this.y[i] = Math.round(points[i][1] * BOX);
        this.vx[i] = Math.round(g() * 0.05 * this.d); this.vy[i] = Math.round(g() * 0.05 * this.d);
      }
      this.x0 = this.x.slice(); this.y0 = this.y.slice();
      this.cw = Math.ceil(this.w / this.d) + 2; this.ch = Math.ceil(this.h / this.d) + 2;
      this.head = new Int32Array(this.cw * this.ch); this.link = new Int32Array(n);
    }
    kick(sign) {
      const { x, y, vx, vy, d, n, cw, ch, head, link, w, h } = this, k = 0.08, m = d / 2;
      head.fill(-1);
      const at = new Int32Array(n);
      for (let i = 0; i < n; i++) {
        const cx = Math.max(0, Math.min(cw - 1, Math.floor(x[i] / d) + 1)), cy = Math.max(0, Math.min(ch - 1, Math.floor(y[i] / d) + 1));
        at[i] = cy * cw + cx; link[i] = head[at[i]]; head[at[i]] = i;
        if (x[i] < m) vx[i] += sign * Math.round(k * 2 * (m - x[i])); else if (x[i] > w - m) vx[i] -= sign * Math.round(k * 2 * (x[i] - w + m));
        if (y[i] < m) vy[i] += sign * Math.round(k * 2 * (m - y[i])); else if (y[i] > h - m) vy[i] -= sign * Math.round(k * 2 * (y[i] - h + m));
      }
      for (let i = 0; i < n; i++) {
        const cx = at[i] % cw, cy = (at[i] / cw) | 0;
        for (let b = Math.max(0, cy - 1); b <= Math.min(ch - 1, cy + 1); b++) for (let a = Math.max(0, cx - 1); a <= Math.min(cw - 1, cx + 1); a++)
          for (let j = head[b * cw + a]; j >= 0; j = link[j]) if (j > i) {
            const dx = x[i] - x[j], dy = y[i] - y[j], r2 = dx * dx + dy * dy;
            if (r2 < d * d && r2 > 0) {
              const r = Math.sqrt(r2), f = k * (d - r) / r, fx = sign * Math.round(f * dx), fy = sign * Math.round(f * dy);
              vx[i] += fx; vy[i] += fy; vx[j] -= fx; vy[j] -= fy;
            }
          }
      }
    }
    forward() { this.kick(1); for (let i = 0; i < this.n; i++) { this.x[i] += this.vx[i]; this.y[i] += this.vy[i]; } this.t++; }
    back() { for (let i = 0; i < this.n; i++) { this.x[i] -= this.vx[i]; this.y[i] -= this.vy[i]; } this.kick(-1); this.t--; }
    home() { let c = 0; for (let i = 0; i < this.n; i++) if (len(this.x[i] - this.x0[i], this.y[i] - this.y0[i]) < this.d * 0.5) c++; return c; }
    spread() { // how evenly the dots fill the box: 0 all in one cell, 1 perfectly even
      const a = 24, b = Math.max(4, Math.round(a * this.h / this.w)), c = new Int32Array(a * b);
      for (let i = 0; i < this.n; i++) c[Math.max(0, Math.min(b - 1, Math.floor(this.y[i] / this.h * b))) * a + Math.max(0, Math.min(a - 1, Math.floor(this.x[i] / this.w * a)))]++;
      let s = 0; for (const q of c) if (q) s -= q / this.n * Math.log(q / this.n);
      return s / Math.log(a * b);
    }
  }

  /* ───────── 5. The forgetting ─────────
     Nine cells in a ring, each on or off: 512 possible moments.
     A law says which moment follows which. */
  const CELLS = 9, MOMENTS = 1 << CELLS;
  function follow(rule, s) {
    let o = 0;
    for (let i = 0; i < CELLS; i++) {
      const l = (s >> ((i + 1) % CELLS)) & 1, c = (s >> i) & 1, r = (s >> ((i + CELLS - 1) % CELLS)) & 1;
      if ((rule >> (l * 4 + c * 2 + r)) & 1) o |= 1 << i;
    }
    return o;
  }
  function river(rule) {
    const next = new Int32Array(MOMENTS), pasts = Array.from({ length: MOMENTS }, () => []);
    for (let s = 0; s < MOMENTS; s++) { next[s] = follow(rule, s); pasts[next[s]].push(s); }
    let alive = new Set(Array.from(next.keys())); const survivors = [MOMENTS];
    for (;;) { const nx = new Set([...alive].map(s => next[s])); if (nx.size === alive.size) break; alive = nx; survivors.push(nx.size); }
    const loop = alive, seen = new Set(), groups = [];
    for (const s of loop) if (!seen.has(s)) {
      const ring = []; for (let q = s; !seen.has(q); q = next[q]) { seen.add(q); ring.push(q); }
      groups.push(ring);
    }
    const kids = s => pasts[s].filter(q => !loop.has(q)), leaf = new Map();
    const leaves = s => { const v = kids(s).reduce((a, q) => a + leaves(q), 0) || 1; leaf.set(s, v); return v; };
    const discs = groups.map(ring => {
      const tot = ring.reduce((a, s) => a + leaves(s), 0), pos = [], count = [];
      const tally = (s, k) => { count[k] = (count[k] || 0) + 1; kids(s).forEach(q => tally(q, k + 1)); };
      ring.forEach(s => tally(s, 0));
      const R = [ring.length === 1 ? 0 : Math.max(0.6, ring.length * 0.9 / (2 * Math.PI))];
      for (let k = 1; k < count.length; k++) R[k] = Math.max(R[k - 1] + 1.15, count[k] * 0.62 / (2 * Math.PI));
      let a = 0;
      const place = (s, k, a0, a1) => {
        const m = (a0 + a1) / 2; pos.push([s, R[k] * Math.cos(m), R[k] * Math.sin(m)]);
        let q0 = a0; for (const q of kids(s)) { const w = (a1 - a0) * leaf.get(q) / kids(s).reduce((x, y) => x + leaf.get(y), 0); place(q, k + 1, q0, q0 + w); q0 += w; }
      };
      for (const s of ring) { const w = 2 * Math.PI * leaf.get(s) / tot; place(s, 0, a, a + w); a += w; }
      return { pos, r: R[R.length - 1] + 0.75 };
    }).sort((a, b) => b.r - a.r);
    const put = [];
    for (const c of discs) {
      let best = null;
      if (!put.length) best = [0, 0];
      else for (let rad = 0; !best; rad += 0.35) for (let k = 0, m = Math.max(1, Math.ceil(rad * 6)); k < m; k++) {
        const t = k / m * 2 * Math.PI + rad, x = rad * Math.cos(t), y = rad * Math.sin(t);
        if (put.every(p => len(p.x - x, p.y - y) >= p.r + c.r)) { best = [x, y]; break; }
      }
      c.x = best[0]; c.y = best[1]; put.push(c);
    }
    let x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9;
    for (const c of put) { x0 = Math.min(x0, c.x - c.r); x1 = Math.max(x1, c.x + c.r); y0 = Math.min(y0, c.y - c.r); y1 = Math.max(y1, c.y + c.r); }
    const k = 2 / Math.max(x1 - x0, y1 - y0), P = new Array(MOMENTS);
    for (const c of put) for (const [s, x, y] of c.pos) P[s] = [(c.x + x - (x0 + x1) / 2) * k, (c.y + y - (y0 + y1) / 2) * k];
    return { rule, next, pasts, P, unit: k, loop, loops: groups.length, survivors, orphans: pasts.filter(p => !p.length).length };
  }

  const Laws = { rng, mod, W, H, E, makeWorld, wiring, sense, keyOf, arrange, Web, THINGS, toEye, look, dot, cross, unit, spin, carry, enclosed, isInside, Gas, BOX, CELLS, MOMENTS, follow, river };
  if (typeof module !== 'undefined' && module.exports) module.exports = Laws; else root.Laws = Laws;
})(typeof self !== 'undefined' ? self : this);
