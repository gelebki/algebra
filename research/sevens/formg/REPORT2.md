# Selection at the original-n level: corrected certificates, the dyadic selector, and the experiment — PARTIAL

`∀ n : ℕ, Simplex.SumOfAtMost 3 7 n` is **not proved**. The strongest theorem with that conclusion is still
`seven_of_sixScales : SixScales → ∀ n, …`.

**Answer to this round's question.** With seventh index and dyadic scale chosen together, the existing menu
(45 frame rules plus G and I, scaled by μ) certified **every sampled original n** once scales g/16 … 4g and
μ ≤ 32 were allowed: 0 misses in 1200 samples of the hardest class, in both class mode and exact mode. With a
narrower scale set it **fails on real n > B** (explicit examples below). The positive outcome is sampling only:
no worst-case (uniform) certificate was produced, so no interval is proved.

## 1. Corrected certificate (`rulecert.py`; used by `coverage.py` and `selection.py`)

**The bug, reproduced.** The old code passed `K2//mu` (= 21 for μ = 3, K = 192) as a power-of-two precision.
It accepted the identity rule with μ = 3, centres (3,3,3), M = 69, whose target 23 ≡ 7 (mod 8) is exceptional.

**Replacement.**
- For `M = μm` with `m ≡ m₀ (mod K_r)` and Legendre target `N = f·m` (`f = 5λ` for G, `λ` for I), the
  2-adic modulus is `2^a` with `a = v₂(f·K_r)`, representative `f·m₀`.
- The class is certified iff every integer ≡ `f·m₀ (mod 2^a)` avoids `4^e(8l+7)`:
  - zero residue: undecided;
  - fixed odd valuation: safe;
  - fixed even valuation `v`: needs `a − v ≥ 3`, then decided by `(N₀ ≫ v) mod 8`.
- Different multipliers f per rule are handled, odd and mixed included.

**Checks.**
- Brute force against every lift (a ≤ 8, 4096 lifts each).
- Explicit tests for zero residue, insufficient precision, odd valuation and the (3,3,3), M = 69 regression,
  which is now rejected.
- Every certified class of all 264 rules was sample-checked against exact targets.
- `exact_apply` uses the exact finite-g window `0 ≤ M ≤ c_min³g²` with the exact constant `2ΣQ(c_i g)`, and
  asserts non-exceptionality of the actual target.

**Corrected per-residual baseline** (`coverage.py 7 400`, period in i recomputed from the new moduli):
264 rules (μ ≤ 6), L = 172800, period of i = 270.
- Geometric gaps unchanged; the largest is (55, 63.33).
- **No segment with p ≤ 400 has 100% certified coverage.** The best is p ∈ [43, 43.33] at 94.8% (93.2% before
  the fix with fewer rules; the fix removes false positives, and the rule set now includes every μ ≤ 6 for
  every frame).
- Decile cut points of coverage across segments: 0.18, 0.28, 0.34, 0.39, 0.43, 0.47, 0.57, 0.63, 0.74.
- At the best segment the uncovered classes are M ≡ 3, 19, 31, 35, 63 (mod 64) in 30 classes mod 45.

## 2. Kernel-checked dyadic selector (`lean/Proofs/Uniform/DyadicSelect.lean`)

| Declaration | Statement |
|---|---|
| `tet_two_sub` | `3(tet(2x) − tet(2y)) = (x−y)(4(x²+xy+y²) − 1)` |
| `tet_two_mod_inj` | `tet(2x) ≡ tet(2y) (mod 2^i)` ⇒ `x ≡ y (mod 2^i)` |
| `exists_tet_two_mod` | `∃ t < 2^i, tet(2t) ≡ n (mod 2^i)` |
| `tet_two_lt` | `t < g` ⇒ `3·tet(2t) < 4g³` |
| `tet_two_shift` | `3(tet(2(t+jg)) − tet(2t)) = jg(12t² + 12jgt + 4j²g² − 1)` |
| `quotient_shift` | `n = tet(2t) + g·s₀ = tet(2(t+jg)) + g·s_j` ⇒ `3(s₀−s_j) = 12jt² + 12j²gt + 4j³g² − j` and `s_j ≡ s₀ − j (mod 2)` |
| `four_dvd_tet_odd` | `4 ∣ tet(2m+1)` |
| `even_roots_of_not_four_dvd` | `i ≥ 2`, `4 ∤ n`, `tet k ≡ n ≡ tet(2t) (mod 2^i)` ⇒ `k = 2x`, `x ≡ t (mod 2^i)` |

All of these depend only on [propext, Classical.choice, Quot.sound]. The parity statement holds for every g; it
does not need g even.

## 3. The experiment (`selection.py`, exact integers; `replay.py`)

**Setup.**
- Scale: `g = 2^40`, `n` uniform in `[50g³, 400g³)` (so `n > B`).
- Candidates: every k with `tet k ≡ n (mod g')` and `tet k ≤ n`, via the validated `roots2`. For `4 ∤ n` only even
  roots are used, which is complete by `even_roots_of_not_four_dvd`; for `4 ∣ n` all roots are used.
- Rule test: `exact_apply` (class mode), or the same with the exact Legendre target (exact mode).

| Run | class of n | samples | miss at g alone | miss over the scale set |
|---|---|---|---|---|
| class, μ ≤ 12, {g/2, g, 2g} | 4∤n, n≡2,3 (5) | 446 | 61 (13.7%) | 12 (2.7%) |
| | 4∤n, other | 675 | 54 (8.0%) | 5 (0.7%) |
| | 4 ∣ n (all roots) | 379 | 0 | 0 |
| exact, μ ≤ 12, {g/2, g, 2g} | 4∤n, n≡2,3 (5) | 446 | 53 | 11 (2.5%) |
| | 4∤n, other | 675 | 39 | 2 (0.3%) |
| exact, μ ≤ 12, {g/4 … 4g} | 4∤n, n≡2,3 (5) | 446 | 53 | 4 (0.9%) |
| | 4∤n, other | 675 | 39 | 0 |
| class, μ ≤ 32, {g/16 … 4g} | 4∤n, n≡2,3 (5) | 1200 | 163 (13.6%) | **0** |
| exact, μ ≤ 32, {g/16 … 4g} | 4∤n, n≡2,3 (5) | 1200 | 136 (11.3%) | **0** |

**Replay of real misses.** Each candidate–rule pair falls in one of six classes:
- WINDOW: no window contains the position;
- DIV: μ ∤ M;
- NOTFORCED: the class is not forced;
- EXC: forced, but the target is exceptional (a genuine arithmetic obstruction for that rule);
- UNDEC: forced and non-exceptional, but the class cannot decide the valuation;
- OK.

Results:
- **n = 92738280109788010371590498152883387903** fails in class mode at every scale tested and succeeds only as
  UNDEC (the (1,1,1)·μ rules at the same k with high 2-adic valuation). The miss is therefore a weakness of
  class certification; there is no arithmetic obstruction.
- **n = 281241419392683385256310160034837396658, 156509596679350052333167065094002435997,
  284439983226418469666085854055759551043, 295054166505869364075542730837588100982** miss at g/4 … 4g with μ ≤ 12.
  - At g and above the reasons are WINDOW and DIV, plus EXC/NOTFORCED. At 2g and 4g only WINDOW occurs.
  - With μ ≤ 64 every one has OK certificates at g/4 … g/64.

**Conclusion.** The tested failures are failures of the menu at a fixed scale set. None survives once smaller
scales with larger μ are allowed. Single-scale misses (11–14% in the hardest class) are real and realized, so
the joint choice of scale is essential.

## 4. What a uniform certificate still needs (not done)

A worst-case test must quantify over the state that determines all candidates at all chosen scales:
- `p = n/g³` (real);
- `θ = t/g` (real; it fixes the digits `⌊t/g_d⌋` at smaller scales);
- `t mod T` and `s₀ mod L` (finite);
- the g-type (`i` mod the period of `4^i` modulo the odd part).

Abstract failures in that model are realizable, because these coordinates are independent for large g. Two
costs block it with the μ needed above:
- **Modulus blow-up:** L is the lcm of `μK_r` for μ ≤ 32, which contains every prime ≤ 31.
- **Valuation recursion:** high-valuation classes (UNDEC) need infinite refinement in class mode.

Making it workable would need restricting μ to 3-smooth values and a valuation automaton for the UNDEC
classes. That is the next step; no Lean certificate of an interval exists yet.

## 5. Build and audit

```
cd lean
lake env lean -o .lake/build/lib/lean/Proofs/Uniform/DyadicSelect.olean -i .lake/build/lib/lean/Proofs/Uniform/DyadicSelect.ilean Proofs/Uniform/DyadicSelect.lean   # 0 errors
lake env lean Proofs.lean   # exit 0
cd ../research/sevens/formg
python3 rulecert.py
python3 coverage.py 7 400
python3 selection.py 1500 40 2 12 class 0,-1,1
HARD=1 python3 selection.py 1200 40 7 32 class 0,-1,1,-2,2,-3,-4
python3 replay.py sel_fails_40_2.pkl 65 -6 3
```
```
'Tetrahedral.exists_tet_two_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.tet_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.quotient_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.even_roots_of_not_four_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_v12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.seven_of_sixScales' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The clean Lake build is still not achieved (stored-log duplication, unchanged).
