# Overnight scoreboard: Lean-proved coverage of original n per dyadic band

The target `∀ n : ℕ, Simplex.SumOfAtMost 3 7 n` is **not proved**.

## Scoreboard

| # | Item | Value |
|---|---|---|
| 1 | **Strongest compiled whole-band fraction** | `band_density5`: `7616·D³ / 22400·D³ = 34%` of all `350g³` integers in `[50g³, 400g³)`, for every `j ≥ 4` (`D = 2^j`, `g = 4D ≥ 64`). For `8 ≤ g < 64`, `band_density4` gives `(6400 + ⌊1280D³/3⌋)/22400D³ ≥ 32/105 − 1/(67200D³)`. |
| 2 | Weakest Lean-certified strip | 0% on `[50, 51.03)g³` (below the first gap block), `[55.33, 55.56)g³`, `[63.82, 64)g³` and `[213.6, 216)g³` (between the zones); denominator: all n in the strip |
| 3 | Completely covered intervals / classes | none |
| 4 | External figures awaiting Lean | 75.21% (odd indices on `4 ∣ n`, i ≥ 18); 69.27% (even indices, i ≥ 16); **61.76% using only rules that already have Lean proofs** |
| 5 | Largest dependency of the gap | the **union-counting checker** (34% → about 61.8% using only proved rules); the remaining representation lemmas account for about 7.5 points (61.76% → 69.27%) |

**Relation to `seven_upto_B`.** `seven_upto_B` gives 100% for `n ≤ B ≈ 6·10²⁶`. The band theorems hold for every band
with `g ≥ 64` (34%) and `8 ≤ g < 64` (32/105). The bands tile `[25600, ∞)`, so every `n > B` lies in a band
certified at ≥ 34%.

## Stage 1: 2/7 (`band_density3`, BandCount3.lean)

- `excB` decides the shape `4^e(8l+7)`.
- `cntE_four`: `cnt(4L) = cnt(L) + ⌊L/2⌋`.
- `cntE_pow4`: `6·cnt(4^(r+1)) + 4 = 4^(r+1)`.
- `cntE_seven`: `6·cnt(7·4^(r+1)) + 10 = 7·4^(r+1)`.
- Families A and B with every non-exceptional `m` give `6400D³`.

## Stage 2: 32/105 (`band_density4`, BandCount4.lean)

Family C uses `H = 6g`, `x = t + 2g`, with `tet(2(t+e₀)) ≢ tet(2t) (mod 3)`.
- `tet_shift_mod`: `n mod e₀` determines `t`.
- `disjoint_BC`: a collision with family B would need the same `t`, and reduction mod 3 rules it out.
- `condC_card`: at least `⌊e₀/3⌋` admissible `t`, by the `ZMod 9` table (`zmod9_block`) together with
  `2^k mod 9 ∈ {1,2,4,5,7,8}`.

## Stage 3: 34% (`band_density5`, BandGen.lean + BandCount5.lean)

**Generic toolkit** (`BandGen.lean`):
- `good_Ico`: `6·#good ≥ 5kQ − 8k` on aligned intervals, with `Q = 4^(r+1)`.
- Block families `blk` and `blkC`, each with a count, a seven-term proof and an output range.
- `blk_disj_win`: residue disjointness inside a window.
- `blk_lift_disj`: lifts `x ∈ [E, 2E)` are disjoint from the base block, via `tet_superadd`.
- `blk_blkC_disj`: B-type versus C-type blocks, by the mod-3 argument.
- `blkC_disj`: C-type blocks with disjoint t-ranges.

**Nine blocks in three zones.**

| Zone | Blocks |
|---|---|
| Gap `[50, 64)g³` | `H = 12D` with `x < 4D`, `m ∈ [123D², 144D²)`; `H = 14D` with `x < 2D`, `m ∈ [58D², 95D²)` |
| A with lifts | A; `x ∈ [16D, 17D)`, `m < 198D²`; `x ∈ [17D, 18D)`, `m < 121D²` |
| `H = 24D` | B-blocks `x ∈ [0, 4D)`, `m < 487D²` and `x ∈ [4D, 8D)`, `m < 462D²`; C-blocks `t ∈ [0, 4D)`, `m < 394D²` and `t ∈ [4D, 8D)`, `m < 263D²` |

The exact lower bound is `7704.2D³ − 365D² − 12326.7D ≥ 7616D³` for `D ≥ 16`.

## Stage 4: bridge measurements (external, exact integer popcounts)

**Certificate share by rule set** (p/4, θ/16 grid, even indices; `density_lean.py`, `density_rank.py`,
`density_lean2.py`):

| Rule set | Share |
|---|---|
| rules with Lean proofs at the start (I, G, (1,4,4) incl. cap 3H², (2,2,5) and (2,5,8) on `m ≡ 7 mod 8`) | 7426259/22937600 ≈ 32.38% |
| + (4,4,5), (1,1,2), (1,2,2) (all now proved) | **5666427/9175040 ≈ 61.76%** |
| all 23 forms | 6355953/9175040 ≈ 69.27% |

**Unique contribution of each additional frame, measured alone on top of the 32.38% menu.**
- (1,1,2): 49.68%
- (4,4,5): 43.46%
- (1,2,2): 37.47%
- (1,2,4): 36.14%
- (1,1,4): 35.38%
- (5,8,8): 34.38%
- (1,2,8), (1,1,10), (1,4,5), (1,8,8), (1,4,10): 32.4%–32.6%
- (1,4,20), (1,1,20): no gain

**New Lean representation rules** (all `[propext, Classical.choice, Quot.sound]`):

| Theorem | Statement |
|---|---|
| `rep_445` | `4 ∣ m`, `5m ≠ 4^e(8l+7)` ⇒ `m = 4X²+4Y²+5Z²` |
| `six_rule_445` | centres `(4H, 4H, 5H)`, cap `64H²` |
| `rep_112` | `2m ≠ 4^e(8l+7)` ⇒ `m = X²+Y²+2Z²` |
| `six_rule_112` | centres `(H, H, 2H)`, cap `H²` |
| `rep_122` | `m ≠ 4^e(8l+7)` ⇒ `m = X²+2Y²+2Z²` |
| `six_rule_122` | centres `(H, 2H, 2H)`, cap `H²` |

**Next concrete task.** Build a Lean checker for one strip of the compressed certificate, restricted to the proved
rules. It needs four parts:
- exact finite-g windows, as in `blk_range`;
- per-row S-masks for the 44 `t² mod 256` rows, as Nat bitmasks with multiplicities;
- `Nat.lor` unions and a popcount;
- a soundness theorem connecting a set mask bit to `blk`/`blkC` membership.

Then run it chunk by chunk over disjoint strips, crediting on each strip the larger of the checker bound and the
analytic family bound.

## Stage 5 (unchanged this round)

The candidate interval stays `127.5g³ ≤ n < 128g³`, `n ≡ 1 (mod 4)`. Of its 40 states, 15 are closed, 9 partially
closed and 16 open; no realized obstruction is known. The planned order of repairs is unchanged.

## Build and audit

```
cd lean
lake env lean -o .lake/build/lib/lean/Proofs/Uniform/<M>.olean -i .lake/build/lib/lean/Proofs/Uniform/<M>.ilean Proofs/Uniform/<M>.lean
#   for M = BandCount3, BandCount4, BandGen, BandCount5, Centres, Smooth: 0 errors each
lake env lean Proofs.lean   # exit 0
```
```
'Tetrahedral.band_density5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.band_density4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.band_density3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.good_Ico' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.rep_445' / 'six_rule_445' / 'rep_112' / 'six_rule_112' / 'rep_122' / 'six_rule_122': [propext, Classical.choice, Quot.sound]
```
The clean Lake build is still blocked by the stored-log duplication.
