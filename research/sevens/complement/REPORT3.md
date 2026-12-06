# Bounded (1,2,2) descent, SixScale classes at H = 6D and H = 3D, prime-quotient obstruction

## Kernel-proved (axioms propext, Classical.choice, Quot.sound; combined `Proofs.lean` loads)
- `Rep122Bound.rep122_bound`: `m ≡ 2 (mod 24)` ⇒ `m = x²+2y²+2z²` with `2x² ≤ m`.  Descent on `|x|` (invariant:
  three-square vector `(x,p,q)` of `m`, `x` even, `p,q` odd; measure `|x|`): if `2x² > m`, a signed sum
  `s ∈ {|p|−|q|, |q|−|p|, −|p|−|q|}` has `s ≡ x (mod 3)` (`zmod3_step`, uses `m ≡ 2 mod 3`) and `−2x < s < x`;
  the denominator-3 rotation gives even coordinate `(x+2s)/3`, `|·| < |x|` (`step122`).
- `six_rule_122_mod24`: centres `H,2H,2H`, `3r+5H = 17H³+3Hm`, `m ≤ 2H²`, `m ≡ 2 (mod 24)`.
- `SixScaleClass.six_class111_exact`: even `D`, `6 ∣ s`, `216D² ≤ s+6 ≤ 432D²`, `s/6+1−36D²` not `4^e(8l+7)`.
  Limit share of the SixScale target 53/450 (exact counts D = 64,128,256,1024 converge; lower bound
  `5W/6 + 1 − (log₄W+1)/8`, `W = 26.5D²+1`, endpoint error < 4).
- `SixScaleClass122.six_class122`: `s ≡ 1 (mod 3)`, `153D² ≤ s+5`, `m = (s+5)/3 − 51D²`:
  (`m ≡ 0,3 mod 4`, not exceptional, `s+5 ≤ 234D²`) or (`m ≡ 2 mod 24`, `s+5 ≤ 207D²`).  Limit share 29/1000;
  combined with class111: 1321/9000 ≈ 14.68% of every SixScale target (exact counts at D = 64,128,256).
- `SevenClass122.seven_class122` (original n): `D = 2^i3^j`, `i ≥ 1`, `189D³ ≤ n`, `n + 5D ≤ 207D³`; with the unique
  `t < D`, `tet(6t) ≡ n (mod D)`, `s = (n − tet(6t))/D`: `s ≡ 1 (mod 3)` and `m = (s+5)/3 − 51D²` with `m ≡ 2 (mod 24)` or
  (`m ≡ 0,3 mod 4`, not exceptional) ⇒ seven.  Exact fraction of n in the interval: 0.1250–0.1253 for D = 8..32
  (limit 1/8).
- `PrimeQuotient.no_equal_centres_prime`: `s` prime, `375D²/2 < s < 375D²`: no `H` with
  `D·s = H³ − H + H(x²+y²+z²)`, `|x|,|y|,|z| ≤ H`.  `mixed_scale_dvd`: mixed centres force `H ∣ 3r`.
- `GapRegression.gap_regression_258`: `r = 635694948928213897850126336` six-term via centres `(2D,5D,8D)`, `D = 2^27`.

## Exact computations
- (1,2,2) slots among the 22 stubborn n: 48 (rescue all 22 by themselves); m mod 8 ∈ {2,3,4}; ratios 1.27–9.99.
- `u122.py`: m ≡ 2 (mod 8), m ≤ 10⁶: 125000 eligible N = m/2; u = 0 for 53935, u > 0 for 71065; no failure of
  `16u² ≤ N` (i.e. `2x² ≤ m`); worst ratio 0.831 at N = 77.
- Replay of `m ≡ 2 (mod 24)`, cap `2H²`: rescues 1/9 and 1/13 stubborn n, 1/136 and 1/157 old failures
  (`m ≡ 2 mod 8` with the same cap would give 4, 5).
- `rot_stuck.py`: vectors with `2x² > m` and no decreasing integral rotation, m < 20000, m ≡ 2 mod 8:
  norm 3: 3401 (m ≡ 0,1 mod 3); norms 3+5: 1680; norms 3+5+7: 665.  No finite rotation set ≤ 7 gives a descent for
  `m ≢ 2 (mod 3)`.
- `primeq.py`: at prime quotients the feasible scales are `H ∣ 3D`.  Provable windows (c = 64): (1,2,2) at `H = 3D`:
  `s/D² ∈ [187.5, 234]`; (2,5,8) at `H = D`: `[215, 223]` (m ≡ 7 mod 8); (4,4,5)/(2,3,6)/(4,5,5) at `H = 3D/2`:
  `[282.4, 375]`.  **Gap `(234, 282.4)`: no proved rule at any `H ∣ 3D`.**
- `gap.py` (6 primes in the gap, D = 2^27): every one has a bounded (2,5,8) witness at `H = D` with
  `m/H² ∈ [26, 55]`, `m` even; (1,2,2) at `H = 3D` sometimes, `m/H² ≈ 4`; (4,4,5),(2,3,6) at `H = D` mostly undecided;
  (1,1,5),(4,5,5) locally impossible (mod 64 / mod 25).

## Remaining before `seven_of_sixScales`
`SixScale(c·2^a)` for `c ∈ {64,72,81,96,108}`, all `a ≥ 21`: every `r = D·s`, `187.5D² ≤ s ≤ 375D²`.  Proved:
`s ≡ 0 (6)`, `s/6+1−36D²` non-exceptional, `s ≥ 216D²−6`; `s ≡ 1 (3)`, `s ≤ 234D²−5` with the class conditions above.
Remaining: `s ≡ 2 (mod 3)` everywhere; `s ≡ 1 (mod 3)` on `(234D², 375D²]` and its excluded m-classes below;
`s ≡ 0 (mod 6)` with exceptional `m'`, and on `[187.5D², 216D²)`; `s ≡ 3 (mod 6)` everywhere.
At prime `s` the whole band `(234D², 282.4D²)` has no proved rule at any admissible scale.

## Next move (reproducible obstruction)
`gap_regression_258`: the rescuing form is `2X² + 5Y² + 8Z²` at `H = D` with even `m ≈ 48H²`; the binding coordinate
is `X` (`|X| ≤ 2H`, i.e. `2X² ≤ 8H²` against `m ≈ 48H²`).  A bounded-coordinate theorem for (2,5,8) on even classes
(analogue of `rep122_bound`) is the rule the gap needs.

## Reproduce
```
cd lean && export PATH=$HOME/.elan/bin:$PATH
lake env lean -o .lake/build/lib/lean/Proofs/Uniform/<Module>.olean -i .lake/build/lib/lean/Proofs/Uniform/<Module>.ilean Proofs/Uniform/<Module>.lean
lake env lean -o .lake/build/lib/lean/Proofs.olean -i .lake/build/lib/lean/Proofs.ilean Proofs.lean
cd research/sevens/complement && python3 u122.py 1000000 && python3 replay122.py && python3 rot_stuck.py 20000 && python3 primeq.py && python3 gap.py 6
```
