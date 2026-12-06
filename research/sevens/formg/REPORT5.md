# Coverage of original integers per dyadic band — scoreboard

The target `∀ n : ℕ, Simplex.SumOfAtMost 3 7 n` is **not proved**.

## Scoreboard

| Item | Value | Threshold | Status |
|---|---|---|---|
| **Lean-proved whole-band fraction** | **69/280 ≈ 24.64%** of all `350g³` integers in `[50g³, 400g³)` | `g = 2^(j+2) ≥ 8` | `band_density2`, kernel-checked |
| previous Lean record | 67/2240 ≈ 2.99% | `g ≥ 8` | `band_density` |
| weakest Lean-proved strip | 0% on `[50, 64)g³`, `[213.4, 216)g³`, `[394.7, 400)g³` | — | denominator: all n in the strip |
| Lean-proved strips | `[64g³ − 4g, 213.33g³)`: `2944D³ / ≈9557D³ ≈ 30.8%`; `[216g³ − 6g, 394.69g³)`: `2576D³ / ≈11435D³ ≈ 22.5%` | `g ≥ 8` | from the two families; denominator: all n in the strip |
| intervals proved at 100% | none | — | — |
| **best external replay** | **1104030003/1468006400 ≈ 75.21%** (4 \| n via odd indices, other classes via even indices) | `i ≥ 18` | exact integer certificate; Python, not Lean |
| external, even indices only | 52275877/73400320 ≈ 71.22% (grid p/8, θ/32, with (1,4,4) cap 3H²) | `i ≥ 17` | Python |
| external, even indices only | 6355953/9175040 ≈ 69.27% (p/4, θ/16, with (1,4,4)); 62995473/91750400 ≈ 68.66% without | `i ≥ 16` | Python, two independent replays agree |
| sampled hit rates (not guarantees) | 76.3% (600 n, menu of the 68.66% bound) | — | sampling only |
| your paper baseline | 22/105 ≈ 20.95% | — | not re-derived here |
| largest remaining obstruction by weight | strip `p ≈ 171–174`, about 47% covered (fine grid, external) | — | certificate limitation; no realized miss |

**Relation to `seven_upto_B`.** `seven_upto_B` covers every `n ≤ B ≈ 6.0·10²⁶` (100%). The bands `[50g³, 400g³)` for
`g = 8, 16, 32, …` tile `[25600, ∞)`. The 24.64% bound is per band and holds for every band, including those above
`B` (`g ≥ 2^28`). No gap exists in the statement, but the percentage is a lower bound per band, not 100%.

**Strip resolution.** The Lean strips above are the exact n-ranges of the two families. The external figures are
whole-band averages over boxes of width 1/4 (or 1/8) in `p`; a whole-band percentage does not hold on every smaller
interval.

## 1. Lean results this round

| Theorem | Statement |
|---|---|
| `band_density2` | `∀ j ≥ 1, 5520·(2^j)³ ≤ #{n ∈ [3200·(2^j)³, 25600·(2^j)³) : SumOfAtMost 3 7 n}` |
| `fam2_card` | `#{tet(2x) + 6tet(H) + Hm : x < 2^e, m ∈ [32a, 32b), m mod 32 ∈ C₃₂} = 2^e·23(b−a)` when `2^e ∣ H` |
| `band_density` | `∀ j ≥ 1, 670·(2^j)³ ≤ #{…}` (previous record) |
| `exists_tet_odd_mod` | `4 ∣ n` ⇒ `∃ u < 2^i, tet(4u+s) ≡ n (mod 2^(i+2))` for `s = 1, 3` (odd selectors) |
| `rep_144_zero` | `4 ∣ m`, `m ≠ 4^e(8l+7)` ⇒ `m = x² + 4y² + 4z²` with `3x² ≤ m` |
| `rep_144_one` | `m ≡ 1 (mod 4)`, `m ≠ 4^e(8l+7)` ⇒ `m = x² + 4y² + 4z²` |
| `six_rule_144` | centres `(H, 4H, 4H)`, `4 ∣ m ≤ 3H²` ⇒ six (the tripled cap applies only to the `4 ∣ m` branch) |

**Proof of `band_density2`.**
- *Distinctness.* If `2^e ∣ H` then `n ≡ tet(2x) (mod 2^e)`, and `x ↦ tet(2x)` permutes residues mod `2^e`. So all
  `x < 2^e` give distinct n, not only `x < D`.
- *Six terms.* `m` runs over 23 of every 32 classes (non-exceptional); `six_of_divisor` with `m ≤ H²` gives six terms
  and `tet(2x)` is the seventh.
- *Families.* Family A: `H = 4g`, all `x < 4g`. Family B: `H = 6g`, all `x < 2g`. They occupy disjoint n-ranges inside
  the band.

**Checked in Lean versus by the external checker.** All five Lean entries above are kernel-checked. The external
certificates (75.21%, 71.22%, 69.27%, 68.66%) are not: they use the frame-to-representation implications for 23 frames,
of which only I, G, (4,5,5), (2,2,5) and (1,4,4) have Lean proofs; the others are exact finite computations
(`frames.py`). The counting step, the window margin and the mask arithmetic are exact in Python, not in Lean.

## 2. External certificate: compression and checks

- **Compression.** Rows depend only on `t² mod 256`, since `U_j ≡ j(4t² − 3⁻¹) (mod 1024)`: 44 rows with exact
  multiplicities.
- **Deterministic check.** For **all 4415** distinct active-triple sets the compressed counts equal the popcounts of
  the original 1024 × 1024 masks (`verify_all_sets.py`: 0 mismatches). Both headline fractions are reproduced exactly.
- **Finite-g checks.**
  - Even model at `i = 16`: 1000 actual (t, S), 0 disagreements.
  - Odd model at `i = 18`: 400 actual n, 0 disagreements.
- **Correction bound.** `(n − Q(k) − R₀)/H³` equals the limit expression plus `[δz/(3ρ³) + Σcᵢ/(3ρ²)]/g²`
  (even indices; `δz/(6ρ³)` for odd), which is at most 1424/(3g²) < 475/g² for the current menu (`Σcᵢ ≤ 25`,
  `ρ ≥ 1/4`, `z ≤ 64`). That is below the `10⁻⁶` margin for `i ≥ 16`. For odd indices (`z ≤ 130`) the bound is about
  480/g².
- **Odd branches on 4 ∣ n** (sound per-bin maximum over disjoint original-n p-bins; branch counts are never added):
  - even 69.79%; plus 93.52%; minus 93.52%;
  - the plus branch wins all 1400 bins, giving `68643959/73400320` of the `4 ∣ n` integers.

## 3. The 100% interval attempt

- **Frozen candidate.** For every `i ≥ 17` and every `n ≡ 1 (mod 4)` with `127.5·g³ ≤ n < 128·g³`, n is a sum of at most
  seven tetrahedral numbers. Its worst θ-bin is 87.6% certified externally. **Not proved.**
- **Per-class bin test** (`fullbins.log`): no p-bin is fully certified in any class. The best minima are 87.6%
  (`n ≡ 1, 3 mod 4`, `p ∈ [127.5, 128)`), 86.7% (`n ≡ 0 mod 4`, `p ≈ 53`) and 85.3% (`n ≡ 2 mod 4`, `p ≈ 346`).

**The 40 surviving states** (`closure.py`, `closure_run.py`). Closing a state requires every child box of a recursive
split (depth 3) and every lift of `(t, S)` to `mod 1024·2^E` (E = 2, zero residue included) to be covered. Stage 2
also lifts mod 15 and the i-type, and admits every frame with `b ∈ {0, 1}`.

| Result | Count |
|---|---|
| fully closed (all by stage 1: geometry + 2 precision bits) | **15** |
| partially closed (some children closed) | 9 |
| open | 16 |

Stage 2 closed no additional state: every one of its lifts must be covered, and the extra triples do not cover all
lifts.

**Realization** (`realize_open.py`). 150 actual integers drawn from the 25 non-closed states all have full-menu
witnesses. No realized obstruction is known, so the remaining failures are failures of the certificate: boundaries,
precision and menu.

**Diagnosis** (`interval_diag.py`, 40 realized samples): 10 window straddles, 11 fixed-precision rejections of valid
targets, and 19 rescues from outside the menu (most often `(4,5,5)` at `d = 0`, which needs the residue mod 5, and
b = 1 scales with `(4,4,5)` and `(5,8,8)`).

**Most promising repairs, in order.**
1. Deeper precision only on the high-valuation classes.
2. Splitting the boxes at the exact window boundaries.
3. Adding the mod-5 state for `(4,5,5)`, with exact floor counts rather than uniform weights.

## 4. Build and audit

```
cd lean
lake env lean -o .lake/build/lib/lean/Proofs/Uniform/BandCount2.olean -i .lake/build/lib/lean/Proofs/Uniform/BandCount2.ilean Proofs/Uniform/BandCount2.lean   # 0 errors
lake env lean Proofs.lean   # exit 0
```
```
'Tetrahedral.band_density2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.band_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.fam2_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.exists_tet_odd_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.rep_144_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.rep_144_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_144' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The clean Lake build is still blocked by the stored-log duplication.

External replay (in `research/sevens/formg`):
```
python3 density3.py 4 16 VERIFY
python3 density3.py 4 16 EXT144
python3 density3.py 8 32 EXT144
python3 verify_all_sets.py
python3 density_odd.py
python3 odd_check.py
python3 fullbins.py
python3 closure_run.py 2 3
python3 realize_open.py
```
