# Round: the three-centre six-term construction and the selectable seventh term — PARTIAL

The all-n theorem is **not** proved.

## A. What the kernel accepts

All entries compile under `import Proofs`. Each depends only on [propext, Classical.choice, Quot.sound]; no sorry, no new axioms.

| Theorem (file `lean/Proofs/Uniform/SixWitness.lean`) | Kind |
|---|---|
| `six_of_witness`: r = 6Q(h) + h(2b² + 2u² + 2d² + y²) + 4bud with \|u − d\| ≤ h − b, \|u + d\| ≤ h + b, y ≤ h ⇒ `SumOfAtMost 3 6 r` | general construction (unconditional) |
| `six_regression`: `SumOfAtMost 3 6 1003948605524` (h = 8192, b = 121, d = 171, u = 631, y = 7386) | finite instance |
| `centred_u_exists`: odd b, d and 4 \| r ⇒ ∃ u with \|u\| ≤ 2^a and 8·2^a \| r − 4bud | construction step |
| `centred_Y_bounds`: band, 0 ≤ b, d ≤ H/2, \|u\| ≤ H, defining equation of Y ⇒ 3h²/4 < Y < 7h²/8 | construction step |
| `six_of_divisor`: r = 6Q(h) + hM, M ≤ h², M ≠ 4^e(8l+7) ⇒ `SumOfAtMost 3 6 r` | **forced witness on an infinite subclass** |
| `seven_of_good_selection`: (∀ n > B, ∃ k, tet k ≤ n ∧ `GoodResidual`(n − tet k)) ⇒ ∀ n, seven | **conditional reduction** |
| `seven_of_sixBand` (earlier round): `SixBand` ⇒ ∀ n, seven | conditional reduction |

**Notes.**
- `GoodResidual r` means: a Watson divisor (odd M \| r, M³ < 8r, 4r < M³), or a six-term witness as in `six_of_witness`.
- **Offset bounds.** \|u ± d\| ≤ H + H/2 is far inside h − b. y < h follows from Y < 7h²/8. All six indices are nonnegative.
- **Validation.** Direct compilation of the entry point `Proofs.lean` and of the new module: exit 0, no errors.
- **Lake.** `lake build` still aborts. The cause is the import-path duplication of the module-system warning in stored logs (REPORT6); it is unrelated to these files. A clean Lake build was not completed.

## B. The construction and experiments

**Identity.** `sixcore.py` verifies r = 6Q(h) + h(2b² + 2u² + 2d² + y²) + 4bud exactly. The proof is the pair identity Q(c+x) + Q(c−x) = 2Q(c) + cx² at c = h ± b and at h, together with 2Q(h−b) + 2Q(h+b) = 4Q(h) + 2hb².

**Regression (a = 10).**
- r = 1003948605524 reproduces with indices 8531, 7611, 15578, 806, 9115, 7511.
- The full centred search (all odd b, d ≤ h/16) gives 21,708 distinct Y and exactly one square up to b ↔ d symmetry.
- r = 1003948606228 has **0 squares** over the full centred search (21,811 distinct Y). With lifts u + j·h/4 inside the true offset bounds it has 32.

**Explicit obstruction for the centred choice.**
- If h \| r, the centred u is 0 and Y ≡ r/h − 3 (mod 8): verified in 3003 checks, derivation in the obstruction analysis below.
- So the centred construction is impossible whenever r/h mod 8 ∉ {3, 4, 7}.
- An odd lift j changes Y by −bd·j (mod 8), so the parameter that must change is the lift.

**Restricting to power-of-two h with odd b, d leaves zeros.**
- At a = 11, the class r/h ≡ 11 (mod 16) and some r with 2-adic valuation 18, 20 or 28 have 0 witnesses even with all lifts.
- At a = 9, all 6 zero residuals found are repaired by another h ≡ 0 (mod 4) nearby (h ± 4, ±8, +12, +16), and also by allowing even b or d with their true divisibility conditions.

**Scaling** (lifted witness counts, 12 samples per family; medians and minima):

| a | random | h \| r | 4p |
|---|---|---|---|
| 8 | 6 (min 2) | 8 (2) | 8 (2) |
| 9 | 18 (4) | 11 (2) | 25 (8) |
| 10 | 22 (2) | 12 (0) | 22 (8) |
| 11 | 60 (36) | 60 (6) | 50 (22) |
| 12 | 116 (48) | 66 (6) | 206 (40) |

The counts grow roughly linearly in h.

**Unbiased selection study** (`overlap.py`: ALL admissible k per target, both tests on the same residuals).

| a | targets | residuals | Watson | six (centred) | six (lifted) | Watson ∧ six | targets with every k failing both |
|---|---|---|---|---|---|---|---|
| 12 | 30 | 45 | 0.089 | 0.978 | 1.000 | 0.089 | 0 |
| 14 | 8 | 56 | 0.125 | 1.000 | 1.000 | 0.125 | 0 |

The `watson_sel.py` statistic from REPORT6 ("k tried until success") is time-to-first-success. The per-k rates above are the unbiased ones.

## C. Why a square should occur, and what a proof needs

**Reformulation.** Put x₁ = u − d and x₃ = u + d. The certificate is equivalent to

  R_b := r − 6Q(h) − 2hb² = h·y² + (h−b)·x₁² + (h+b)·x₃²,  |y| ≤ h, |x₁| ≤ h − b, |x₃| ≤ h + b,

a representation by the diagonal ternary form ⟨h, h−b, h+b⟩. The congruence u ≡ (r/4)(bd)⁻¹ is this equation read mod h.

**Changing the lift.** With q = h/4, the lift u ↦ u + q gives exactly

  Y(u + q) − Y(u) = −bd − 2(2uq + q²) = −bd − hu − h²/8.

Since h ≡ 0 (mod 8) and h²/8 ≡ 0 (mod 8), this changes Y mod 8 by −bd, which is odd.

**Generalisation.** With arbitrary centres c₁, c₂, c₃, the construction is N_c = r − 2ΣQ(cᵢ) = Σ cᵢxᵢ² with |xᵢ| ≤ cᵢ. Both b and h are free; h can be any value in about [7.8H, 9.7H].

**Size regime.** R_b ≍ det = h(h² − b²) ≍ h³. A single form represents a number of size ≍ its determinant O(1) times on average, and fails for a positive proportion of N. A uniform proof must therefore come from the average over the family (b, and optionally h).

**The required estimate.**

  S(r) = Σ_{b ≤ h/16} r_{⟨h, h−b, h+b⟩, box}(R_b) > 0  for all r in the band.

- Parameter lengths: b ≤ h/16, y ≤ h, |xᵢ| ≤ h ± b.
- The main term is the sum of Siegel–Weil singular-series terms, about c·h/16.
- Required saving: an error term o(h) uniformly in r.
- **Strongest justified bound.** For each individual form, the cusp-form contribution to r_Q(N) at N ≍ D (weight 3/2, level ≍ h³) has no available power saving uniform in the level. Duke-type bounds need N ≫ D^{θ}, θ > 1. I know of no result that averages over this diagonal family. **No proof is available.**

**Forced subclass (proved).** If h \| r, take d = 0. Then M = r/h − h² + 1 must equal y² + 2u² + 2b², the class-number-one form ⟨1,2,2⟩. For 0 ≤ M ≤ h², every representation satisfies (|u| + b)² ≤ M ≤ h², so Legendre applies: `six_of_divisor`.

Combined with the seventh term, this subclass needs h \| n − Q(k) with h ∈ ((r/2)^{1/3}, r^{1/3}]. That is a divisor-in-interval problem for values of a cubic polynomial, the same difficulty as Watson. For a single 3-smooth h (where Q is surjective mod h), the k-window covers only about 0.3 of the root period.

## D. Seven-term fallback (cell 1853)

Corrected failure state (`fails1853.pkl`):
- **Geometry.** I = (25, 14, 23), g = cs = 2, f₀ ∈ [0.74182, 0.74194], f₊ ∈ [0.93054, 0.93066], τ ∈ [936.392, 936.395].
- **2-adic data.** Z₀ ≡ 1 (mod 2^11), Z₊ ≡ 19 (mod 32), n ≡ 0 (mod 2^11).
- **3-adic data.** n ≡ 1 (mod 27), a ≡ 5 (mod 54); root residues (ρ₀, ρ₊, ρ₋) = (10, 34, 20), sum ≡ cs·H (mod 81).
- **Status.** All 137 extended-menu candidates are 2-adically decided (89 ok, 48 dead), and none is 3-adically admissible for this triple. Raising the refinement caps (Z ≤ 14, ℓ ≤ 16) does not remove the failure.
- **Realizability: unresolved.** The model treats the digits of ω₀ and ω₊ as independent, but they are not: given λ₀, I₀ and Z₀ mod 2^8, the low digits of ω₊ are determined through the 2-adic square root. A direct construction needs a ≳ 48 and about 10⁸ root computations; not run.
- **Not decided.** Whether a compatibility relation excludes the state, or which centre covers a realization.

## E. Next steps

1. The decisive open quantified statement is the averaged ternary representation count S(r) > 0, or a variant with h also averaged. It needs an analytic input (averaging representation numbers over the family ⟨h, h−b, h+b⟩ at N ≍ D) that is not in Mathlib and, as far as I know, not in the literature in this form.
2. Elementary alternatives would need a subfamily with a class-number-one or Legendre-type criterion and λ = 1 size bounds whose divisibility is automatic. Both `six_of_divisor` and the seven-term A111 need h \| r.
3. Cell 1853: decide realizability by building the 2-adic dependence (ω₊ as a function of ω₀) into the model; it is exact and cheap to add as a constraint.
