# Ternary (4,4,5) theorem, interval bound, stubborn cases, SixScale class lemma

## Kernel-proved (Lean; axioms propext, Classical.choice, Quot.sound; entry point Proofs.lean loads)
- `Ternary445.rep445_of_mod12`: `1 < m`, `m ≡ 1 (mod 12)` ⇒ `∃ x y z : ℤ, 4x²+4y²+5z² = m`.
  Nonsquares: three squares for `5m`; `good_of_div5` (odd coordinate ≡ 0 mod 5); `zmod15_base` (kernel enumeration
  of `ZMod 15`: normalised vectors are one-step `R`-successes or trapped `b ≡ 2a, c ≡ 0 mod 15`); `lift445`
  (`5·3^(d+1) ∣ b−2a, c` for all `d`); `core_odd`, `coords_of_norep` (no representation ⇒ every coordinate square of
  every three-square vector of `5m` is `0, m` or `4m`).  Squares: quaternion `q` of prime norm `p ∣ s`
  (`Nat.sum_four_squares`), explicit rotation numerators `rot1..3`, `|Mv|² = p²|v|²` (`rot_norm`); the six vectors
  `(±1,2,0),(2,±1,0),(0,2,±1)` force the diagonal of `M` ≡ 0 mod p, hence `p ∣ qᵢ`, contradiction.
  `not_rep445_one`: `m = 1` is the exception.
- `six_rule_445_mod12`: centres `4H,4H,5H`, `3r+13H = 253H³+3Hm`, `1 < m ≤ 64H²`, `m ≡ 1 (mod 12)`.
- `seven_regression_445_mod12`: `169542723026031481318328689469593542317` with indices `k, 4H±x, 4H±y, 5H±z`
  (`H = 2^40, k = 3903782058650, x = 3286714416628, y = 66320117082, z = 39`).
- `IntervalBound.frozen_interval_bound12` (`l ≥ 16`, `D = 2^l`):
  `⌊16D²/12288⌋·⌊(D/16)/12288⌋·1157031936 ≤ #{n ∈ [8160D³, 8192D³) : n ≡ 1 (mod 4), seven}`;
  limit `62773/65536 ≈ 95.784%` (was 95.045% with 445_five; base 93.92%).  `box_sound12` reads `m mod 3` from
  `Z mod 9` (`t, S mod 3`, `D mod 9`), `m ≡ 1 mod 4` and `m ≢ 1 mod 256` (so `m > 1`) from the 2-adic state.
  Kernel: 270 s + 286 s (96 cell lemmas per strip).
- `SixScaleClass.six_class111`: every even `D` (all five SixScales families), `6 ∣ s`, `s/6 mod 8 ∈ {0,1,2,4,5}`,
  `216D² ≤ s+6 ≤ 432D²` ⇒ `D·s` six-term (A111 at `H = 6D`); `sixScale_class111` in SixScale form.
- `Stubborn.stubborn_*` (22 theorems): each stubborn integer is a sum of seven tetrahedral numbers.

## Exact computations (Python, exact integers)
- Replay of saved failures with `m ≡ 1 mod 12` (all dd, all j): 51/136 (i=40), 65/157 (i=52) — as predicted.
- Survivors of the hypothetical rule "every `m ≡ 1 mod 4`, `m > 2189`" at (4,4,5) slots (all dd): 9 (i=40), 13 (i=52)
  (13, not 14: scanning all dd instead of only `H = g` recovers one more).
- Stage 4 on those 22 (stage4.py, stage4.json): 10 centre triples, dd 0..4, necessary envelope `m ≤ (Σc³)H²`:
  every n has 5–13 slots with an explicit bounded representation (witness); 311 slots are locally impossible
  (255 mod 64, 33 mod 9, 23 mod 25); the rest undecided by the bounded search.  Branch A: no n defeats the envelope.
  The witnesses lie beyond the automatic caps of the provable rules (e.g. (1,4,4) at `H = g` with `m/H² ≈ 84`,
  `m ≡ 4 mod 8`; (1,2,2) at dd=3 with `m/H² ≈ 1.3–1.9`, `m ≡ 2 mod 8`; (2,3,6), (4,5,5), (2,5,8) with one coordinate 0).
  The binding constraint is the size of the smallest coordinate, which Legendre does not control; no shared
  Legendre-provable sufficient condition was found.
- SixScale target at `D = c·2^21`: pointwise coverage by the proved menu with `H = κD` (`κ ∈ 2^u3^v`): 27–33%;
  with every divisor `H` of `3r` in the windows: 89% (`c=64`), 92% (`c=81`).

## What blocks all n
- Dyadic route: every band at every scale needs a proved rule per original n; proved: 63.72% whole band (`band_W4`),
  95.784% of the frozen interval's `n ≡ 1 mod 4`.
- SixScales route: `seven_of_sixScales` needs `SixScale (c·2^a)` for `c ∈ {64,72,81,96,108}`, all `a ≥ 21`, i.e.
  six terms for every `r = D·s`, `187.5D² ≤ s ≤ 375D²`.  Proved uniformly: `6 ∣ s`, `s/6 mod 8 ∈ {0,1,2,4,5}`,
  `216D² − 6 ≤ s` (≈ 8.8% of the target set).  Remaining: all `s ∈ [187.5D², 216D² − 6)`; on `[216D², 375D²]`
  every `s ≢ 0 (mod 6)` and `s ≡ 0 (mod 6)` with `s/6 mod 8 ∈ {3,6,7}`.
