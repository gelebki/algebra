# The 3 + 4 bridge for Q(x) = (x³ − x)/6: what transplants from Wooley, and where it stops

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only.
- **[paper]**: a published result, read from the source.
- **[proof]**: a short argument given in this report, not formalized.
- **[comp]**: an exact computation, not formalized.

Sources were read in full where cited:
- Wooley, *Sums of three cubes, II* (Acta Arith. 2015; Purdue copy and arXiv 1502.01944).
- Wooley, *On exponential sums over smooth numbers*, J. reine angew. Math. 488 (1997).

Nothing here proves eventual or all-n seven.

## 1. A₃ is better than 7/9 [Lean] (`lean/Proofs/ThreeSums.lean`)

- **`J3_sq_le`:** `J₃² ≤ J₄·J₂`, with `J_s` the `2s`-variable collision count of `Q` on `[1, X]`. Proof: write
  `J₃ = Σ_t A(t)·B(t)`, where `A(t)` counts 4-tuples with `Q z₁ + Q z₂ − Q z₃ − Q z₄ = t` and `B(t)` counts
  pairs with `Q d − Q b = t`. Then apply Cauchy–Schwarz, using `Σ A² = J₄` and `Σ B² ≤ J₂`.
- **`three_sums`:** `X¹² ≤ |S₃|²·J₄·J₂`, where `S₃` is the set of distinct `Q a + Q b + Q c`.
- **`three_sums_hua`:** with the repo's `J2_le` and `J4_le_T`, `X⁵ ≤ 66(1 + 2D)T²·|S₃|²`. So
  `|S₃| ≫ X^{5/2−ε}`, and **`A₃(N) ≫ N^{5/6−ε}`**, `N ≍ 3X³`.
- **Status:** this is the classical Hua sixth moment (`δ = 1/2`) and not new. It confirms the challenge: the
  `7/9` of `TwoShift.lean` was not a ceiling.
- **Check [comp]:** for `X = 10, 25, 40`, both inequalities hold exactly.

**Calibration.** The bridge `A₃(n/2) > E₄(n)` needs `1 − δ/3 > α_E₄`.
- `δ = 1/2` gives `0.8333`.
- Against the cube record `37/42 = 0.8810`, one needs `δ < 0.357`.

## 2. Transplanting Wooley's δ₆: two rigorous obstructions

**Where homogeneity enters.** Theorem 1.2 (`δ₆ = 0.24871567`) is built on the auxiliary sum `F̃_{d,e}`
(eq. (3.1)). It sums `e(αu⁻³(x³ − y³))` over pairs with `(x, u) = (y, u) = 1` and `x ≡ y (mod u³)`.
Lemma 3.1 then substitutes `z = x + y`, `h = (x − y)u⁻³` and uses
`u⁻³((z + hu³)³ − (z − hu³)³) = 2h(3z² + h²u⁶)` (eq. (3.9) ff.).

The pair `(x, y)` comes from Vaughan's fundamental lemma (*A new iterative method*, Acta Math. 1989): a smooth
variable is factored as `uw`, and **`(uw)³ = u³w³`** makes the collision congruence `x³ ≡ y³ (mod u³)`.
This is the first step that uses `x³` homogeneously.

**Obstruction A (the twist) [proof + comp].**
- For `f(x) = x³ − x = 6Q(x)`, one has `f(uw) = u³w³ − uw`. The same extraction gives
  `f(x) − f(y) ≡ c (mod u³)` with `c = u(w₁ − w₂)`.
- The branch `x ≡ y (mod u³)` that defines `F̃` exists only when `u³ | c`, i.e. `w₁ ≡ w₂ (mod u²)`, which is a
  proportion `≍ u⁻²` of pairs. With `u ≍ M = P^θ`, restricting to it costs `M²`.
- Off that branch, the solutions lie on the plane cubic `E_c : x³ − x − y³ + y = c`. **For `c ≠ 0` and
  `27c² ≠ 16`, `E_c` is smooth of genus 1 and contains no line** (over any field of characteristic `≠ 3`):
  - Every line component of a cubic passes through a point at infinity, `[1 : ζ : 0]` with `ζ³ = 1`.
  - Substituting `x = ζy + b` forces `3ζ²b = 0`, so `b = 0`, and then `(1 − ζ)y − c ≡ 0`, which forces
    `ζ = 1` and `c = 0`.
  - Singular points need `3x² = 3y² = 1`. With `x = y` this forces `c = 0`; with `x = −y` it forces
    `27c² = 16`. The points at infinity are smooth because `∂F/∂x = 3 ≠ 0` there.
- So no linear substitution `h = (x − y)/u³` captures twisted collisions.
- **[comp] `twist.py`:**
  - with `c ≢ 0 (mod p)`, and with `c = p` modulo `p²`, there are **zero** diagonal solutions;
  - the totals are about `p` and `p²` (for example 6, 7, 12, 7 mod `p = 5, 7, 11, 13`).

**Obstruction B (the untwisted case still splits) [comp].**
- Even with `c = 0`, `f(x) ≡ f(y)` factors as `(x − y)(x² + xy + y² − 1)`.
- For cubes, `x² + xy + y² ≡ 0` splits into the lines `x = ζy`. For `f`, the conic `x² + xy + y² = 1` is
  nondegenerate and contains no line (same substitution test).
- **Diagonal share of solutions:** `0.45, 0.54, 0.52, 0.57` mod `p = 5, 7, 11, 13`, and `0.45, 0.54, 0.27, 0.28`
  mod `p²`.
- Your identity `[f(z₁) − f(z₂)]/u³ = [(z₁ − z₂)/u³](z₁² + z₁z₂ + z₂² − 1)` is correct, but it covers only the
  diagonal branch. At least half of the untwisted collisions sit on the conic branch, where the summand is a
  rational function of a conic parameter rather than a difference polynomial.

**Obstruction C (keeping the linear frequency separate is capped at `δ = 1`) [paper + proof].**
- Wooley (1997) handles polynomial arguments exactly this way. Lemma 10.1 gives `V_w(P, R) ≪ P^κ S_w^{(k)}(P, R)`
  with `κ = Σ_{i≥2} kᵢ`, where `S_w^{(k)}` counts solutions of the system `(x³, x)`. For `x³ − x`, `κ = 1`.
- But `S₃^{(3,1)} ≥ #{permutations} ≍ P³` (the diagonal; the paper's own lower bound (1.7)). So any sixth-moment
  bound obtained this way is `≥ P · P³ = P⁴`, i.e. **`δ ≥ 1`**.
- The paper's Theorem 1 gives exactly `λ₃ = 3`. Uniformity in the twist cannot beat Hua's `δ = 1/2` by this route.

**Best δ justified here:** `δ = 1/2` (Hua, classical sums, [Lean] as above). No smooth-number improvement for
`Q` was established.

**First quantified failing step.** The bridge needs `δ < 0.357`. Wooley's mechanism has two failing points:
- on twisted classes, no diagonal branch exists (Obstruction A);
- the decoupled-system route gives `δ ≥ 1` (Obstruction C).

A new estimate for sums over points of `E_c` modulo `u³` (Hasse–Weil type, uniform in `c`) would be needed. It
is not available here and was not attempted.

## 3. The four-term exceptional set

- **Cubes [paper].** `E₄ ≪ X^{37/42 − τ}` with `τ = (1/4 − δ₆)/72`. Brüdern's method needs a smooth sixth moment
  with `δ₆ ≤ 1/4` as its key input (Theorem 1.3 and its discussion). For `Q` no such input exists (§2).
- **Repo [Lean].** `FourWinFinal`/`FourErrFinal` give, on `[t³⁰, (4/3)t³⁰)`, main term `≥ t⁶/640` and mean-square
  error `≤ M·t^{25104/600} = t^{41.84}`. Bessel then bounds the zeros by about `t^{29.84} = X^{0.9947}`.
  - This holds only given a uniform singular-series lower bound.
  - `tail4_small` (`Mordell8`) supplies the singular-series tail only with an `ε`, with no rate.
  - The local densities are positive, but no uniform explicit lower bound is formalized.
  - So the repo's rigorous output is still `E₄ = o(X)`.
- **What would improve it:** a minor-arc or mean-value saving in the four-variable box. The `o(X)` comes from the
  non-quantitative tail truncation, not from the power-saving error.

## 4. Closing the gap

- The bridge needs, for all large `n`, `A₃(n/2) > E₄(n)`.
- **Proved:** `A₃(X) ≫ X^{0.8333}`.
- **Best `E₄` available:** `X^{0.9947}` (conditional on the singular-series step) or `o(X)` (rigorous).
- **First failing inequality:** `0.9947 < 0.8333` is false. Even the cube record `37/42 = 0.881` exceeds `5/6`.
- No cutoff exists, no eventual seven, and no comparison with `seven_upto_B` arises.

## Deliverables

- **[Lean]** `ThreeSums.lean`: `fiber_mul`, `fiber_sq`, `J2_pairs`, `J3_eq`, `J3_sq_le`, `three_sums`,
  `three_sums_hua`.
- **[proof + comp]** Obstructions A, B and C: the genus-1 twisted curve with no linear branch; the conic branch
  holding at least half of untwisted collisions; and the systems route capped at `δ ≥ 1`.
- **[comp]** `research/sevens/wooley/twist.py`.
