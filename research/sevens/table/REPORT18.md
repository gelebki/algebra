# Repairing REPORT17's hole with the extended (1,2,2) shot

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[proof]**: an argument given here, not formalized.
- **[comp]**: exact computation.
- **[paper]**: published, not re-checked here.

The cell is not closed. Two thirds of it is repaired by a proved lemma: unconditionally in Lean, given a
three-square representation of `M` (which Legendre's theorem [paper] supplies). The last third fails only because
the proof method is blocked; the statement itself holds in every exhaustive test. No full-band rerun was done,
because the whole cell is not closed.

## 1. The shot and exact endpoint bounds [comp + proof] (`repair.py`, `repair.txt`)

Shot `i = 1`, `j = 1`, row (1,2,2), with `H = h/2`. In the hole `r₀ < h`, so the actual lifted index is
`r = r₀ + h`, and

  `M = (n − Q(r))/H − (17H² − 5)/3`.

- **Size, exact.** Over the whole hole neighbourhood (`|ν − 17/16| ≤ 1/409 600`, `|t − 1/128| ≤ 1/1 440 000`,
  `h ≥ 2¹²`), `M/H² = 8ν − (4/3)(2t + 1)³ − 17/3 + (2t + 6)/(3H²)` lies in `[1.436493, 1.436545]`, using exact
  rational endpoints. Hence `H² < M < 3H²/2`.
- **`M ≡ 2 (mod 4)` [proof].** `R ≡ 2R₀ − 3⁻¹(3r₀² − 1) ≡ 3 (mod 4)` for `R₀ ≡ 6 (mod 8)` and any even `r₀`, so
  `M ≡ R + 3⁻¹·5 ≡ 2`. All 256 residue pairs were also checked exhaustively mod 64.
- **`M mod 3`** is an exact function of `(n mod 3, r mod 9, H² mod 9)`:

  `M ≡ H⁻¹(n − Q(r)) − (17H² − 5)/3 (mod 3)`.

  This was verified on 567 family members.
- **Regression.** `n = 584 115 426 624`, `H = 4096`, `r = 8320`: `M = 24 100 750 = 10² + 2·210² + 2·3465²`, with
  `M/H² = 1.43652`. Here `M ≡ 1 (mod 3)`, which is the remaining class (§3). It is a witness, not a proof.

## 2. The bounded representation lemma [Lean] (`lean/Proofs/BoundedRep.lean`)

**`bounded_rep122`:** if `M = a² + b² + c²`, `M ≡ 2 (mod 4)`, `M ≢ 1 (mod 3)` and `2M ≤ 3H²` (`H ≥ 0`), then

  `M = x² + 2y² + 2z²` with `|x| ≤ H` and `|y|, |z| ≤ 2H`.

The proof follows your argument exactly:
1. `two_odd_of_mod4`: exactly one coordinate is even; call it `X`, and the odd ones `U, V`.
2. `small_case`: if `|X| ≤ H`, take `x = X`, `y, z = (U ± V)/2`. Then `2y² + 2z² = U² + V² ≤ M ≤ 3H²/2`, so
   `|y|, |z| ≤ H ≤ 2H`.
3. `signs3`: choose signs with `3 ∣ X ± U ± V`. This is decided on `ZMod 3` by `decide`: it is impossible exactly
   when `M ≡ 1 (mod 3)`, where exactly one coordinate is a unit mod 3.
4. `reflect_case`: subtract `2S/3` from every coordinate. This preserves the sum of squares; `S` is even, so `U, V`
   stay odd. Then `3X′ = X − 2(U + V)`, and

   `(2|U + V|)² ≤ 8(M − X²) ≤ 12H² − 8X² ≤ (3H − |X|)²`

   by `3(|X| − H)(3|X| + H) ≥ 0`. With `3H − |X| ≥ 0`, this gives `|X′| ≤ H`.

The even-parity hypothesis on `X′` turns out to be unnecessary: only `U′, V′` odd is used.

**`seven_of_template_box`, `seven_of_122_extended`:** the template reduction with explicit box bounds, and its
use for row (1,2,2) with `2M ≤ 3H²`, `M ≡ 2 (mod 4)` and `M ≢ 1 (mod 3)`. The three-square representation of `M`
is a hypothesis. Legendre's theorem [paper] supplies it for every `M ≡ 2 (mod 4)`. The repository's
kernel-checked three-square theorem covers only `8m + 3`, which never satisfies `M ≡ 2 (mod 4)`.

**Repaired portion (exact).** Every target of REPORT17's hole neighbourhood with
`H⁻¹(n − Q(r₀ + h)) − (17H² − 5)/3 ≢ 1 (mod 3)`, at every scale `h = 2ᵏ`, `k ≥ 12`. This is a condition on
`(n mod 3, r₀ mod 9, k mod 3)`.

## 3. The remaining class `M ≡ 1 (mod 3)`

**It is not a number-theoretic hole [comp]** (`class1.c`, `class1_H3000.txt`). For every `H ≤ 3000` and every
`M ≡ 2 (mod 4)` with `H² < M ≤ 3H²/2` (1.13·10⁹ values, including all `M ≡ 1 (mod 3)`), a representation with
`|x| ≤ H` exists. There are 0 failures.

**The first precise obstruction: 3-adic anisotropy [proof].**
- Let `A = B/3` be rational orthogonal with `B` integral and `BBᵀ = 9I`. Then `B̄B̄ᵀ = 0` over `𝔽₃`, so the rows
  of `B̄` span a totally isotropic subspace, of dimension ≤ 1. Hence `B̄ = c·w̄ᵀ` with `w̄` isotropic, and `Av` is
  integral iff `w̄·v̄ = 0`.
- For `M ≡ 1 (mod 3)`, `v̄⊥` is a binary space of discriminant 1 over `𝔽₃`, which is anisotropic because `−1` is a
  non-square mod 3. So **no orthogonal map with denominator 3 sends any representation of `M` to an integral
  vector**, the `(1,1,1)` reflection included.
- The same holds in the coordinates of `x² + 2y² + 2z²`: its denominator-3 reflections `(1, ±1, 0)` need
  `x² ≡ y²` or `x² ≡ z² (mod 3)`, which fail for both patterns that occur.
- [comp] (`words3.py`, `words3_H20_60.txt`): words of length ≤ 6 in the four `(1, ±1, ±1)` reflections, allowing
  rational intermediates, repair **none** of the 2062 bad representations for `20 ≤ H ≤ 60`. That is consistent
  with the Bruhat–Tits picture: `v` lies only in the unimodular lattice at its vertex, so only signed permutations
  keep it integral. This last statement is a sketch, not a proof.
- Consequence: any reflection-type repair must use denominators coprime to 3, e.g. `5` via `w = (1, 2, 0)`. Their
  applicability depends on `v mod p` (for instance `p ∣ X² + U²`), and no fixed finite set of such primes is shown
  to suffice.

**The other size-valid shot [comp].** Same scale and lift, row (1,1,2): `M₁₁₂ = M₁₂₂ + (7H² − 1)/3 ≈ 3.770H²`, box
`|x|, |y| ≤ H`, `|z| ≤ 2H` (`sub112.c`, `sub112.txt`). It is box-representable for all 180 tested members of the
remaining subcell (`k = 12, 13, 14`, 60 each). But:
- its natural proof works on `2M₁₁₂ = A² + B² + C²` and needs the **even** coordinate to be large
  (`C² ≥ 2M − 2H²`). That size lemma is not proved here;
- its own 3-adic block occurs when `2M₁₁₂ ≡ 1 (mod 3)`. Since `M₁₁₂ ≡ M₁₂₂ + (7H² − 1)/3` and
  `H² = 4^{k−1} ≡ 1, 4, 7 (mod 9)`, inside the remaining subcell this happens **exactly when `k ≡ 0 (mod 3)`**
  (all 60 members at `k = 12`).

**Precise remaining obstruction.** The subcell `{M₁₂₂ ≡ 1 (mod 3)}` of the hole, and within it `k ≡ 0 (mod 3)`
for the second shot as well. Here every representation of both relevant numbers has a 3-adically anisotropic
orthogonal complement, so no reflection with denominator 3 can start. A uniform repair needs either:
- a size lemma for representations proved by other means (equidistribution of lattice points on spheres; not
  elementary, and in general ineffective through Siegel); or
- a third shot whose norm number is not `≡ 1 (mod 3)` on this class.

## 4. Status

- **Proved [Lean]:** `bounded_rep122` (given a three-square representation), `seven_of_template_box` and
  `seven_of_122_extended`. They repair two thirds of the hole (`M ≢ 1 (mod 3)`), at every scale.
- **Not closed:** the `M ≡ 1 (mod 3)` third. It is not a genuine number-theoretic hole, but it is blocked for every
  denominator-3 method by `𝔽₃` anisotropy.
- No full-band rerun, since the cell is not closed. No tail theorem.

## Files

- `research/sevens/table/`:
  - `repair.py` (`repair.txt`);
  - `class1.c` (`class1_H3000.txt`);
  - `words3.py` (`words3_H20_60.txt`);
  - `sub112.c` (`sub112.txt`).
- `lean/Proofs/BoundedRep.lean`, imported in `Proofs.lean`.
