# Uniform interval attempt over 3-smooth scales: realized obstructions, the b-ladder, and a guaranteed density — PARTIAL

`∀ n : ℕ, Simplex.SumOfAtMost 3 7 n` is **not proved**. No uniform interval theorem about original n was reached
this round, and no new Lean declarations were added. The kernel-checked state is unchanged from 0d66894.

## Progress metric: guaranteed share of each band [50g³, 400g³)

| Quantity | Value | Status |
|---|---|---|
| Your paper baseline | ≥ 22/105 ≈ 20.95% | paper; not re-derived here; not Lean |
| **Computed limit lower bound** (`density.py -2 2 4 16`) | **62995473/91750400 ≈ 68.66%** | exact rational over boxes; the equidistribution step is a paper argument; not Lean |
| Sampled hit rate, same menu (`density_check.py`, 600 n at g = 2^40) | 76.3% | sampling only, kept separate |
| Uncovered share in the guarantee | ≤ 31.34% | weakest strips: p ≈ 171.75–173.5 (about 45% covered) |

**What the 68.66% bound is.**
- *Menu:* dyadic scales `H = 2^(i+d)`, `d ∈ [−2,2]`, the 22 raw frames whose forced modulus is a power of two (I, G,
  `K = 64`), even seventh indices `k = 2(t + jD)` with `D = 2^(i−2)`, and fixed Legendre precision mod 64.
- *Box test:* for n uniform in a band, the state is `(p, θ = t/D)` plus `(t mod 2^10, S mod 2^10)`. For large i, all
  conditions are explicit mod 2^10: `U_j ≡ j(12t²−1)/3` and `R₀/D ≡ −h·Σcᵢ/3`. A box of the `(p, θ)` grid
  (p step 1/4, θ step 1/16) credits a residue pair only if some triple's window holds on the whole box, with an
  `ε = 10⁻⁶` margin.
- *Overlaps:* the union over triples is counted once, so overlaps are not double-credited.
- *Why it is only a limit statement:* it holds for every sufficiently large g up to an O(1/g) equidistribution error.
  That step and the counting are not formalised.

## 1. s₀ varied with t fixed (`s0climb.py`)

- **Setup:** t fixed from the best score-5 n at P = 136; n kept inside `[136, 136 + 1/64]·g³`; s₀ varied over
  independent classes mod 2^A and 3^B (CRT), on the progression and off it.
- **Result:** no zero in about 5300 evaluations. The best scores were 4 (ordinary n) and 5 (progression). The
  surviving rules are I `(1,1,1)`, `(4,4,5)`, `(2,2,5)` and `(1,2,2)` at 3-smooth scales.

## 2. All-scale exclusion in the correct variable (`exclusion.py`)

- **Test:** for a concrete n, with `kmax = max{k : Q(k) ≤ n}` and `δ = n − Q(kmax)`, frame c at scale H is impossible
  if `R₀ > n` or `R₀ + c_min³H³ < δ`; otherwise every k with `Q(k) ∈ [n − R₀ − c_min³H³, n − R₀]` is tested.
- **Regressions:** `δ(n₁) = 48532286056752357495507237` and `δ(n₂) = 836875284337062726585433` both match.
- **Result:** 568 and 636 physical scales `H = μ·2^j` (μ ≤ 32, all j ≥ 0) survive the exclusion, and **no witness**
  exists at any of them. n₁ and n₂ are therefore misses of the whole μ ≤ 32 menu (REPORT3's scale argument was
  incomplete, and its conclusion still holds).

## 3. Fixed-list symbolic model and the b-ladder (`symbolic.py`, `realize.py`, `bladder.py`)

**Exact model for one fixed root** (even root t at precision `D = 2^(i+d_min)`, `n = Q(2t) + D·S`, p-cell
`[136, 136 + 1/64]`):
- Each triple (scale, frame, j) certifies the set `S ≡ U_j + R₀/D + h·m₀ (mod h·lcm(K, 64))` for allowed m₀, using
  the actual `R₀`, including `3 ∣ H`. Its window is required to hold on the whole S-interval.
- A depth-first search over S mod `5·3^B·2^A` either proves coverage for that root or returns an uncovered residue.
  That residue is then realized as an actual n inside the cell, with the same n used at every scale.

| list: b ≤ b_max, H ∈ [g/4, 4g] | scales | triples | symbolic adversary | realized n > B fails whole list | first rescue |
|---|---|---|---|---|---|
| b_max = 2 | 13 | 956 | S ≡ 5670 (mod 1105920) | **yes** | b = 3, `(4,5,5)` |
| b_max = 3 | 17 | 2412 | S ≡ 204570 (mod 6635520) | **yes** | b = 4, `(1,4,5)` |
| b_max = 4 | 21 | 11447 | S ≡ 18360 (mod 238878720) | **yes** | b = 5, `(4,5,5)` |
| b_max = 5 | 25 | 28282 | found | no (a partial-window triple certifies it) | — |
| b_max = 6 | 29 | 139938 | found | no (same reason) | — |
| b_max = 7 | 33 | 625067 | S ≡ 9628635645 (mod 206391214080) | **yes** | b = 8, `(1,2,4)` |

Example of a realized obstruction to the `b ≤ 2` list (with `n ≡ 1 (mod 4)`):
`n = 180785392020465628370138407204674988809`.

**The pattern** (computational evidence plus a paper argument; nothing here is proved):
- The divisibility condition of a scale with `3^b ∥ h` depends on S modulo `3^b`.
- The adversary for the `b ≤ b_max` list leaves the digit `b_max + 1` of S free, so the new scale succeeds or fails
  by chance on that digit, and the adversary can then fix it.
- The proposed sufficient lemma, that "adding 3^(b+1) closes every b-adversary", is therefore false: the next
  adversary is again found and realized at b_max = 7.
- A fixed finite list of 3-smooth relative scales is unlikely to give a uniform interval. The dyadic offsets share
  overlapping windows of S's 2-adic digits, which constrains the adversary somewhat, but the 3-adic digits used by
  different b are disjoint.

## 4. What blocks 100%

1. **Realized fixed-list obstructions.** The n listed in §3 (b ≤ 2, 3, 4, 7) and n₁, n₂ for μ ≤ 32. Each fails for
   one of these reasons:
   - divisibility by the odd part of H (dominant);
   - local non-representability;
   - a locally represented but unforced target (a missing representation theorem; joint frames force none).
2. **Missing representation theorems.** For the multi-class targets (4,5,9), (4,4,5), (5,8,8), (2,8,9) and (1,4,4)
   in their unforced classes.
3. **Weak strips of the guarantee.** p ≈ 171–174, about 45% covered.
4. **Scope of the computed bound.** It uses only power-of-two frames and dyadic scales. Adding the K = 40, 48, 72
   frames and 3-smooth scales needs the 3- and 5-adic residue state, which makes the state space too large for the
   current computation.

## 5. Build status

- No Lean changes this round. `lake env lean Proofs.lean` was last run at 0d66894 (exit 0).
- The axiom audits of REPORT3 are unchanged; every listed declaration depends only on
  [propext, Classical.choice, Quot.sound].
- The clean Lake build is still blocked by the stored-log duplication.

Reproduction (in `research/sevens/formg`):
```
python3 exclusion.py
python3 s0climb.py 180785876968689122750118184491013499657 prog 12 8 10 1 900
python3 symbolic.py 40 180785876968689122750118184491013499657 2 -2 2
python3 realize.py 40 25022802249 -5 5670 1105920 2 -2 2
python3 bladder.py 180785876968689122750118184491013499657 7
python3 density.py -2 2 4 16
python3 density_check.py
```
