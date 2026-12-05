# Fixed quadratic forms for the six-term band — PARTIAL (all-n theorem still open)

`∀ n : ℕ, Simplex.SumOfAtMost 3 7 n` is **not proved**. No declaration with that conclusion and no
hypothesis exists in the kernel; the strongest results are the reductions and lemmas below.

## A. Kernel-checked (Lean), axioms [propext, Classical.choice, Quot.sound] for every entry

Files: `lean/Proofs/Uniform/SixScales.lean`, `lean/Proofs/Uniform/FixedForms.lean` (imported by `Proofs.lean`).
No sorry / admit / native_decide / new axioms. `#print axioms` output is quoted verbatim in §E.

| Declaration | Statement (abridged; exact types in §E) | Kind |
|---|---|---|
| `exists_tet_six_mod` | for `D = 2^i3^j`, every `n` has `t < D` with `tet(6t) ≡ n (mod D)` | unconditional |
| `tet_six_sub` | `tet(6x) − tet(6y) = (x−y)(36(x²+xy+y²)−1)` | identity |
| `SixScale D` | every multiple `r` of `D` with `375D³ ≤ 2r`, `r ≤ 375D³` is a sum of ≤ 6 | definition |
| `seven_of_scale` | `SixScale (2^i3^j)` and `447D³ ≤ 2n ≤ 750D³` ⇒ seven | **reduction, one scale** |
| `SixScales` | `SixScale (c·2^a)` for `c ∈ {64,72,81,96,108}`, `a ≥ 21` | **open hypothesis** |
| `seven_of_sixScales` | `SixScales → ∀ n, SumOfAtMost 3 7 n` | **conditional reduction** |
| `six_of_direct` | `r = 6Q(h)+2hu²+(h+u)X²+hy²+(h−u)Z²`, `X≤h+u, y≤h, Z≤h−u` ⇒ six | unconditional construction |
| `FixedDirect q v s X y Z` / `six_of_fixedDirect` | `D=4q`, `4N_v = (20+v)X²+20y²+(20−v)Z²` in the box ⇒ `s·D` is six | unconditional wrapper |
| `six_of_fixedRestricted` | `N_v = 10b²+vbd+10d²+5y²` with the true offset bounds ⇒ six (via `six_of_witness`) | unconditional wrapper |
| `fixedDirect_bounds` | `v+w=20`, `w>0`, `A ≤ w³q²` (i.e. `16A ≤ (20−v)³D²`) ⇒ every representation lies in the box | automatic region |
| `fixedDirect_lift` | direct witness at `(D,s)` ⇒ at `(2D, 4s+15)` | dyadic lift |
| `six_of_v0` | `N_0 = 5M`, `M ≤ h²`, `M ≠ 4^e(8l+7)` ⇒ six (Legendre) | **proved all-scale subclass** |
| `tet_zmod5` | `tet k mod 5 ∈ {0,1,4}` | lemma |
| `fixedDirect_mod5_obstruction` | `n ≡ 2,3 (mod 5)`, `n = s·4q + tet k` (any `k`, any `q`) ⇒ `¬FixedDirect q v s …` for `v ∈ {0,5,10,15}` | **verified obstruction family** |
| `fixedDirect_regression`, `…_lift` | `12064·8` (indices 58,38,45,35,58,6) and its lift `48271·16` | finite instances |

**Reduction details.** `tet(6x) = 36x³ − x`, so the second factor of `tet_six_sub` is `≡ −1 (mod 2, 3)` and
`t ↦ tet(6t) mod D` is injective, hence bijective, on `Fin D` (`Finite.surjective_of_injective`). With
`k = 6t`, `tet k < 36D³`, so for `447D³ ≤ 2n ≤ 750D³` the residual lies in `[375D³/2, 375D³]`. The proof picks
`a` minimal with `2n < 447·128³·8^a`; `n > B` forces `a ≥ 21` (`447·2^80 = 540389841367739241093660672 ≤ B`),
and five case splits at `447·c³·8^a` for `c = 72, 81, 96, 108` place `2n` in the overlap of consecutive scales.
Overlap inequalities used (doubled integers, endpoints included): `750·c_i³ ≥ 447·c_{i+1}³` for
`(64,72,81,96,108,128)`; the tightest is `750·81³ = 398580750 ≥ 447·96³ = 395476992`. `n ≤ B` uses `seven_upto_B` unchanged.

## B. Reproduction (computation; not kernel-checked)

Commands (from `research/sevens/fixedforms/`):
```
c++ -O3 -std=c++17 seven_fixed_forms.cpp -o sff     # the supplied program, unchanged
./sff 16 5 ; ./sff --diagonal 8 5 ; ./sff --diagonal 324 5 ; ...
python3 ffanalyze.py 8 16 32 36 48                  # independent numpy implementation + miss reasons
python3 ffclasses.py                                # classes of the 20 primitive forms (PARI p-neighbours)
python3 autoregions.py                              # exact automatic regions
```

| D (3-adic exponent) | residuals | restricted misses | direct misses | min #v per s (direct) |
|---|---|---|---|---|
| 8 (0) | 12001 | 36 (first 12102) | 4: 17534, 22238, 23801, 23939 | 0 |
| 16 (0) | 48001 | 2: 86468, 90717 | 0 | 1 (s = 86468 only) |
| 32 (0) | 192001 | 0 | 0 | 2 |
| 36 (2) | 243001 | 0 | 0 | 2 |
| 48 (1) | 432001 | 0 | 0 | 2 |
| 108 (3) | 2187001 | 0 | 0 | — |
| 324 (4) | 19683001 | 0 (179 s) | 0 (104 s) | — |

The supplied program verifies the six `Q` values literally on a sample of every 8191st new residual; the
independent implementation reproduces the direct-version numbers at D = 8, 16, 32, 36, 48 exactly.
These are finite regressions; they say nothing about large `D`.

**Reasons per v at the four D = 8 direct misses** (`ffanalyze.py`): e.g. `s = 23801`: 16 v fail only
by the box (integral solutions exist outside it), 4 by a local obstruction at 5 (v = 0,5,10,15), 1 negative.
`s = 17534`: 9 local (5, 13, 7, 2), 3 no integral solution, 4 box, 5 negative. At small D the box dominates.

## C. Which obstacle survives

1. **Class numbers** (`ffclasses.py`; counts are rigorous *lower* bounds — distinct PARI isometry classes
   in the genus reached by odd p-neighbours, not mass-certified). Primitive forms:
   v=0 (1,1,1): 1 · v=10 (3,2,1): 1 · v=4 (6,5,4): 3 · v=5 (5,4,3): 3 · v=8 (7,5,3): 5 · v=12 (8,5,2): 2 ·
   v=15 (7,4,1): 2 · v=16 (9,5,1): 2 · v=18: 5 · v=2: 17 · v=6: 10 · v=14: 9 · v=19: 15 · odd v ∤ 5: 36–96.
   **Only v = 0 and v = 10 have class number one, and both have content divisible by 5.**
2. **Mod-5 obstruction (Lean).** For `n ≡ 2, 3 (mod 5)` — 40% of all n — no seventh index `k` makes the
   residual quotient divisible by 5, so v ∈ {0,5,10,15} are impossible for every k, every scale, and every
   lift `k_j = 6(t + jD')` of §4 of the request. The obstruction is at the original-n level and
   cannot be removed by changing `k`. For these `n` every usable form has class number ≥ 2.
3. **Box (angular) obstruction.** Exact automatic regions (`fixedDirect_bounds`) cover, as a fraction of the
   band `s/D² ∈ [187.5, 375]`: 35.7% using all v, 28.5% using v ≢ 0 (mod 5)
   (`[187.5, 235.98] ∪ [247.5, 250.875] ∪` slivers). On the rest, the coordinate bounds must be proved for a
   *specific* representation, which is a restricted-coordinate count, not a class/genus statement.
4. **Why class-number-one subfamilies cannot carry the band.** In the identity, a class-number-one
   form with fixed centres needs the residual divisible by the form's content times `D`. For `v = 0` that is
   `h = 5D`. Residue control modulo `M` with a seventh term costs `Q(k) ≍ 36M³` (bijective `t ↦ Q(6t)`) or at
   best `≍ M³/6`, against an automatic band width `≍ h³ = M³` for `(1,1,1)` and less for `(3,2,1)`. This is
   the same `O(1)` deficit that limits Watson's argument to eight. The `C = 5` family avoids the deficit
   only by using forms of class number ≥ 2.

**Remaining implication (precise).** Using the lemmas above, `∀ n` follows from: for every
`D = c·2^a` (c ∈ {64,72,81,96,108}, a ≥ 21) and every `s ∈ [375D²/2, 375D²]`, some `v ≤ 20` has
`4N_v = (20+v)X²+20y²+(20−v)Z²` with `X ≤ h+u, y ≤ h, Z ≤ h−u`. For `s ≢ 0 (mod 5)` this requires
representations by ternary forms of class number ≥ 2 in a box, uniformly in `D`. Duke–Schulze-Pillot-type
theorems give representation of sufficiently large, locally represented, non-spinor-exceptional N only
ineffectively (Siegel), as recorded in the ten-form audit. I have no effective substitute, so no theta-series
argument is proposed here. The dyadic lift covers only `s' ≡ 15 (mod 4)` from `(D/2, (s'−15)/4)`. I found
no successor rules for the other classes, so descent does not give induction.

**Fallback (§4 of the request): not run.** Item 2 above is independent of k, so lifts with L = 2 or more
cannot remove the mod-5 obstruction. They could only add more chances for class-number-≥2 forms.

## D. Status, separately

| Item | Status |
|---|---|
| `∀ n, SumOfAtMost 3 7 n` | **not proved** |
| `seven_of_sixScales : SixScales → ∀ n, …` | proved (conditional) |
| `SixScales` (uniform six-term band) | open |
| Proved all-scale subclass | `six_of_v0` (5 ∣ N_0, Legendre, `M ≤ h²`) |
| Verified obstruction family | `fixedDirect_mod5_obstruction` |
| `seven_upto_B`, 1326-cell archive | unchanged |
| Direct compilation | `lake env lean Proofs.lean` exit 0, 0 errors; new modules compiled to `.olean` directly |
| Clean Lake build | **not achieved**: `lake build Proofs.Uniform.SixScales` was killed for lack of memory while replaying the Assembly modules' stored logs (the import-path log duplication of REPORT6) |

## E. `#print axioms` (verbatim)

```
'Tetrahedral.seven_of_sixScales' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.seven_of_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_of_fixedDirect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_of_fixedRestricted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.fixedDirect_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.fixedDirect_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_of_v0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.fixedDirect_mod5_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.fixedDirect_regression_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```
These are elementary reductions and computations. I make no claim of novelty for them.
