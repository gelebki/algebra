# Complementary cover on the frozen interval (n ≡ 1 mod 4, 127.5g³ ≤ n < 128g³)

## Lean (all compile; axioms propext, Classical.choice, Quot.sound)
- `Rule445Odd.six_rule_445_five`: (4,4,5) centres, `3r+13H = 253H³+3Hm`, `m ≤ 64H²`, `m ≡ 5 (mod 20)`.
- `Rule445Odd.six_rule_445_nine`: same, `m ≡ 9 (mod 36)`.
- `Rule445Odd.not_rep_445_two`: `m ≡ 2 (mod 4)` is never `4X²+4Y²+5Z²` (also `3 mod 4`, since the form is `0,1 mod 4`).
- `Pair445.six_445_pair`: same slot, `m₄₅₅ = m₄₄₅ − (61H²−1)/3`; for `H` even, `3 ∤ H`, `H² ≡ 1 (mod 5)`
  (`H = 2^i`, `i` even), `m₄₄₅ ≡ 1 (mod 4)`: `m₄₄₅ ≡ 0 (mod 5)` ⇒ six terms; `m₄₄₅ ≡ 1,4 (mod 5)`,
  `61H² ≤ 3m₄₄₅+1`, `m₄₅₅ ≠ 4^e(8l+7)` ⇒ six terms (the mod-4 and mod-5 conditions of (4,5,5) are automatic).

## Pilot (pilot.py; exact windows, exact Legendre; 12,000 samples, seed 70291)
Reference `frozen_transfer_pilot.py` is not in the repository; sampling convention reconstructed
(uniform n in the interval, rounded down to 1 mod 4).  Other conventions give 377–400 baseline misses
(sampling spread ≈ ±20); the reference 428 is not reproduced exactly.

| | i = 40 | i = 52 |
|---|---|---|
| baseline misses (9 checker rules, H = D·2^dd, dd ≤ 4) | 394 | 396 |
| 445_five / exclusive | 81 / 18 | 76 / 28 |
| 445_nine / exclusive | 47 / 17 | 46 / 14 |
| R455 / exclusive | 130 / 41 | 144 / 65 |
| B111, L112, L122a, F236 | 12, 8, 34, 9 | 10, 1, 41, 18 |
| any quadratic repair | 209 | 225 |
| Watson M = 3^b / exclusive vs quadratic | 104 / 49 | 23 / 14 |
| closed by all (pointwise) | 258 (65.5%) | 239 (60.4%) |
| net gain of the two new rules | 39 | 46 |
| remaining failures | 136 | 157 |

## Watson scale dependence (watson_scale.py, watson_class.py)
Expected hits per n: `E = Σ_b Δk_b / 3^b` with `Δk_b` the number of `k` with `Q(k) ∈ (n − M³/4, n − M³/8)`.
`E` oscillates with `μ = 3^b / n^(1/3)`: i=40 `E = 0.247` (μ = 1.377) vs measured 0.264; i=52 `E = 0.048` (μ = 0.735)
vs measured 0.058; range over i = 36..59: 0.04 – 0.86.  All Watson failures at both scales have a non-empty
`k`-window shorter than the root period `3^(b+1)` (root location); none has all windows empty.
Pure powers of three cannot give an all-scale argument.

## Structure of the remaining failures (obstruct.py, implic.py)
Each failure has 3–5 (4,4,5) slots, all at `H = g` (dd = 2), `j ≡ j₀ (mod 4)`; `m₄₄₅ mod 4` drops by 1 per slot.
- If `4X²+4Y²+5Z²` represented every `m ≡ 1 (mod 4)` beyond 2189 (true up to 4·10⁵; 20 exceptions ≤ 2189),
  127/136 (i=40) and 143/157 (i=52) remaining failures would close — not provable by Legendre substitution.
- Premise "`m₄₄₅ ≡ 1 (mod 4)` and (4,5,5) window holds" ⇒ (445_five or 445_nine or 455) is **false**:
  i=40: 62 premise slots, failing ones have `m₄₄₅ ≡ m₄₅₅ ≡ 2 or 3 (mod 5)` (55) or `m₄₅₅` exceptional (7).
- Realized joint obstruction: `counterexample.txt` (n = 169542723026031481318328689469593542317, i = 40):
  all 14 proved rules (dd 0..4, every j) and Watson fail; its (4,4,5) slots are `2 mod 4`, `1 mod 4` with
  `m ≡ 2 (mod 5)`, `1 (mod 9)` (and `m₄₅₅ ≡ 2 mod 5`), and `0 mod 4` with `5m` exceptional.

## Gain estimates of 445_five in a checker (checker/five_sim.py, worst case over D mod 5)
- interval strips 310–311 (t ≡ 1 mod 4): 93.92% → 95.05% (+1.13).
- band sample (every 50th strip): 62.97% → 65.29% (+2.32).
- pointwise (bandgain.py, i=40): 69.15% → 72.22% (+3.07, both odd rules).

## Checked interval subcertificate (Lean)
- `BoxSound5.box_sound5`: (4,4,5) window + `μ ≡ 1 (mod 4)` (mod 4096) + `Z5(j,dd,t mod 5,S mod 5,D mod 5) = 0` ⇒ seven
  (via `six_rule_445_five`).
- `StripCount5.strip_count5`: counting with joint period 20480, floor lower bound, any decidable predicate.
- `MaskCheck5.chunk_bound5'`: per-cell checker (rows `a ≡ 1 mod 4`, `t mod 5`, `S mod 5`, each `D mod 5`).
- `IntervalBound.frozen_interval_bound` (l ≥ 16):
  `⌊16D²/20480⌋·⌊(D/16)/20480⌋·3189190656 ≤ #{n ∈ [8160D³, 8192D³) : n ≡ 1 (mod 4), seven}`,
  i.e. asymptotically 3189190656/3355443200 = 24915552/26214400 ≈ 95.045% of the frozen interval.
  Same certificate without 445_five: 93.917%; net checked gain +1.13 points.
  Kernel: 6.6 + 7.1 min (64 cell lemmas per strip), peak 5 GB per strip.
