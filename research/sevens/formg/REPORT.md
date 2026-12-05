# The form x²+y²+5z², two all-scale fixed-form rules, and a coverage test — PARTIAL

`∀ n : ℕ, Simplex.SumOfAtMost 3 7 n` is **not proved**. The strongest theorem with that conclusion is still
the conditional `seven_of_sixScales : SixScales → ∀ n, SumOfAtMost 3 7 n` (187ac72).

## 1. Kernel-checked this round (`lean/Proofs/Uniform/FormG.lean`, imported by `Proofs.lean`)

All of these depend only on [propext, Classical.choice, Quot.sound] (§5 has the verbatim output).
No sorry, admit, native_decide, new axioms or analytic hypotheses.

| Declaration | Statement |
|---|---|
| `G_iff (m : ℤ)` | `(∃ x y z, x²+y²+5z² = m) ↔ ∃ A B C, A²+B²+C² = 5m` (elementary both ways; no Legendre) |
| `G_rep (m : ℕ)` | `5m ≠ 4^e(8l+7)` ⇒ `∃ x y z : ℤ, x²+y²+5z² = m` (Legendre on `5m`, then `G_iff`) |
| `six_of_rep` | integral `(X,Y,Z)` with `4N_v = (20+v)X²+20Y²+wZ²` (`v+w=20`) and value `≤ w³q²` ⇒ `SumOfAtMost 3 6 ((4q)·s)` |
| `six_rule_v12 (q s)` | `215D² ≤ s+5 ≤ 223D²`, `(s+5−215D²) % 8 = 7` ⇒ `SumOfAtMost 3 6 (D·s)`, `D = 4q` |
| `six_rule_v16 (q s)` | `285D² ≤ s+5 ≤ 286D²`, `3 ∣ m`, `5m ≠ 4^e(8l+7)` (`m = s+5−285D²`) ⇒ `SumOfAtMost 3 6 (D·s)` |
| `six_rule_v16_mod24` | the same with `m % 24 = 6`, so no exception test is needed |
| `six_rule_v12_regression`, `six_rule_v16_regression` | `D = 32`, `s = 220186` and `s = 291841`; both have `n = D·s ≡ 2 (mod 5)` |

The proofs follow the stated routes.
- **v = 12:** all of x, y, z are odd mod 8; choose signs with `x ≡ y (mod 4)` (decided in `ZMod 8`); then
  `X = (x−y)/4`, `Z = (x+y)/2`.
- **v = 16:** decided in `ZMod 3`: `3 ∣ x` or `3 ∣ y`.

Each rule's cap is the automatic region (`fixedDirect_bounds`, `w = 8` and `w = 4`). The rules hold for every
`q`, so the all-scale statement is the theorem itself.

**Regression** (`rules_check.py`, D = 32):
- v = 12: 1024 values of s, of which 409 have `n = D·s ≡ 2, 3 (mod 5)`.
- v = 16: 283 values of s, of which 114 have `n ≡ 2, 3 (mod 5)`.

These match the predicted numbers. All 1307 six-index sets were rebuilt from an `x²+y²+5z²` representation by
the Lean transformations, and `ΣQ = D·s` was checked literally. Examples:
- v12, `s = 220186`: indices 257, 255, 161, 159, 67, 61.
- v16, `s = 291841`: indices 288, 288, 161, 159, 33, 31.

## 2. Frame search (step 3; `frames.py`, exact; not kernel-checked)

**Setup.**
- Frames `E` with `|E_ij| ≤ 3`, `|det E| ≤ 16`, three mutually B-orthogonal columns, for `B = G = diag(1,1,5)` and
  `B = I`; deduplicated by signs and permutations. This gave 31 `(c, λ, |det|)` types for G and 27 for I.
- **Rule criterion.** A residue `ρ` of `m' = λM (mod K)` is *forced* if every vector `V mod K` with
  `B(V) ≡ ρ` has a B-symmetric image in `E·ℤ³`. Membership is tested with the adjugate modulo `|det E|`.
  This is a simultaneous statement over all representation vectors, as required.

**Results.**
- 45 frame rules have a forced class.
- The two hand proofs are recovered: `(2,5,8)` forces `M ≡ 7 (mod 8)` (v = 12), and `(1,5,9)` forces
  `3 ∣ M` (v = 16).
- Among the primitive fixed forms of the C = 5 list, no other v gets a forced rule in this range. Forms
  with content divisible by 5 (v = 0, 5, 10, 15) remain excluded for `n ≡ 2, 3 (mod 5)` by
  `fixedDirect_mod5_obstruction`.

## 3. Coverage test (step 4)

**(a) Fixed C = 5 list: a decisive geometric gap.** For `n ≡ 2, 3 (mod 5)` the only elementary rules are v = 12
(window `s/D² ∈ [215, 223]`) and v = 16 (`[285, 286]`). The k-choice moves `s` over an interval of length 36
(in `s/D²`). The open interval `(223, 285)` has length 62 and has no elementary window. A residue tree cannot
repair this, so the fixed list cannot be completed with elementary rules alone.

**(b) Free centres, single modulus `g = 2^i` (`coverage.py`).**
- **Why one k serves every rule.** Centres `c_i g` give the constant `2ΣQ(c_i g) = g·Σ(c_i³g² − c_i)/3 ≡ 0 (mod g)`
  for every c. So one k with `Q(k) ≡ n (mod g)` serves every rule at once:
  `r ∈ (n − 36g³, n]`, `M_c = (r − R0(c))/g`.
- **Menu.** The 45 frame rules plus G and I themselves, scaled by `μ ≤ 6` with `μ ∣ M` (173 rules). Each window is
  `p = r/g³ ∈ [Σc³/3, Σc³/3 + c_min³]`.
- **Geometric union.** The only gaps below `p = 400` lie below 63.33; the largest is `(55, 63.33)`. Above that,
  the geometry is not the obstruction.
- **Joint residue coverage.** Computed over `τ = r/g mod L`, `L = 11520`, and all 18 g-types (`i mod 18`).
  Classes whose 2-adic valuation is too high to decide count as uncovered.
  - **No segment with p ≤ 400 reaches 100%.**
  - The best is `p ∈ [43, 43.33]` at 93.2% (5 active rules). Its uncovered classes are `M ≡ 3, 19, 31, 35, 51, 63 (mod 64)` across all 45 classes mod 45.
  - Coverage deciles over segments run from 0.13 to 0.75.
- **What closing it would need.** Full coverage on an interval of length at least 36, in fact `[x − 36, 8x]` for the ladder `g = 2^i`. Nothing close to that was found.

**(c) Selection: not run.** Two choices of k (step 5) were not tested. With these coverage levels, a proof would
need the failure classes of the two residuals to be incompatible. Covering a positive fraction of residuals does
not imply covering every n.

## 4. Remaining implication and the nature of the misses

- **Remaining:** `SixScales`, or a selection version: for every original n some admissible k lands in a
  certified (position, class).
- **Counterexamples to a rule:** none. All 1307 rule applications were checked exactly.
- **Where the misses are:** in the six-residual menu (§3a is geometric, §3b is residue coverage below 100%).
  The selection mechanism was not established.
- **Lake.** `lake build` still fails because of stored-log duplication. 11 files have bare `import Mathlib`;
  replacing those imports would rebuild the whole library, which was not practical this round.

## 5. Build commands and audit

```
cd lean
lake env lean -o .lake/build/lib/lean/Proofs/Uniform/FormG.olean -i .lake/build/lib/lean/Proofs/Uniform/FormG.ilean Proofs/Uniform/FormG.lean   # 0 errors
lake env lean Proofs.lean                                                                                                                     # exit 0
cd ../research/sevens/formg && python3 rules_check.py && python3 frames.py && python3 coverage.py 7 400
```
```
'Tetrahedral.G_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.G_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_v12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_v16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_v16_mod24' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_v12_regression' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_v16_regression' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.seven_of_sixScales' depends on axioms: [propext, Classical.choice, Quot.sound]
```
