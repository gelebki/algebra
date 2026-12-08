# Odd singleton lifts: the REPORT22 residual is closed

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[proof]**: an argument given here.
- **[comp]**: exact integer/rational computation (scripts in this directory).
- **[paper]**: published, not re-read here.

The Brady scan stays parked. The form menu is unchanged: the five base rows of `rows.py` with their `2ˢ`
scalings (`s ≤ 3`), plus REPORT22's row (3,4,4). The even-index rows and shots are kept as they were.

## 0. Outcome

- **Odd-lift lemma [Lean]** (`lean/Proofs/OddLift.lean`).
  - Existence and uniqueness of the two odd root classes.
  - The Vieta relation `r₊ + r₋ ≡ −r₀ (mod h)`.
  - The exhaustive residue cross-check gives 0 mismatches.
- **Both requested repairs are reproduced exactly.** Index bounds, size bounds and representation tests all pass
  (§2).
- **The first residual class is certified [comp + proof; criteria at paper level].** The class is `k ≡ 1 (mod 18)`,
  `r₀ ≡ 88 (mod 1728)`, `R₀ ≡ 150 (mod 288)`, inside the frozen interval. The certificate:
  - is a sufficient cover with no open cell;
  - uses only proved relations between the parameters, and treats everything else as independent;
  - was checked end-to-end against exact arithmetic on 8,000 actual targets, with 0 discrepancies.
- **Every one of the 480 REPORT22 residual classes is certified the same way.**
  - None has `4 ∤ n`: every residual class has `r₀ ≡ 0 (mod 8)`.
  - So there is no remaining reachable hole to exhibit.
- **The old REPORT17 hole is therefore closed**, at paper level (Legendre; Dickson–Jones regularity for
  (3,4,4)), for every `k ≥ 14`:
  - `k ≡ 0, 2 (mod 3)`: by REPORT22.
  - `k ≡ 1 (mod 3)`: by REPORT22's union on the non-residual classes, and by this report on the residual ones.
- **Full-band rerun (now permitted):** see §6. The band is **not** closed, so there is no tail threshold, and
  benchmarks #5 and #6 are still not done.

## 1. The odd-lift rule [Lean + proof + comp]

Let `Q(x) = (x³ − x)/6`, `g = 2^ℓ`, `ℓ ≥ 2`.

- **`four_dvd_Q_odd`:** `4 ∣ Q(2u + 1)`. So an odd solution of `Q(r) ≡ n (mod g)` forces `4 ∣ n`.
- **`three_mul_Q4_sub`:** `3(Q(4v + σ) − Q(4w + σ)) = 4(v − w)(8(v² + vw + w²) + 6σ(v + w) + 1)` for `σ = ±1`.
  - Hence `Q(4v ± 1)/4 = P_±(v) = (8v³ ± 6v² + v)/3`.
  - The difference quotient `(8(v² + vw + w²) ± 6(v + w) + 1)/3` is a 2-adic unit (the factor in brackets is odd,
    `odd_factor`).
- **`odd_lift`:** if `4 ∣ N`, then for each sign there is `0 ≤ v < 2ᵉ` with `2^{e+2} ∣ Q(4v + σ) − N`. The proof is
  bit lifting, with witness `c + 3j + 2` in the induction step.
- **`odd_lift_unique`:** the root class is unique mod `2ᵉ` in `v`.
- **Conclusion:** modulo `g`, there is exactly one class `r ≡ 1` and one class `r ≡ −1 (mod 4)`, iff `4 ∣ n`.
- **Scale consistency.** The root at scale `g` is the top-scale root reduced mod `g`, by uniqueness at every
  smaller dyadic scale. So `τ_g = frac(2ⁱτ_h)`, where `τ = r/h`.
- **Vieta [Lean]** (`odd_root_quadratic`, `odd_roots_vieta`).
  - For odd `r` and even `r₀`: `6(Q(r) − Q(r₀)) = (r − r₀)(r² + rr₀ + r₀² − 1)`, and `r − r₀` is odd. So
    `Q(r) ≡ Q(r₀) (mod 2ᵏ)` iff `2^{k+1} ∣ r² + rr₀ + r₀² − 1`.
  - Subtracting the two roots gives `(r₊ − r₋)(r₊ + r₋ + r₀) ≡ 0 (mod 2^{k+1})`, with `r₊ − r₋ ≡ 2 (mod 4)`. Hence
    `r₊ + r₋ ≡ −r₀ (mod 2ᵏ)`.
  - For the roots in `[0, h)`: `r₋ = E·h − r₀ − r₊`, with `E = 1` if `τ₊ < 1 − 2t` and `E = 2` otherwise
    (`t = r₀/(2h)`).
  - This was also verified on 515 actual targets earlier, and on all 18,500 targets of §5.
- **The +1 rule [proof].** For a lift `r → r + g`: `ΔM = (Q(r) − Q(r + g))/g = −(3r² + 3rg + g² − 1)/6`.
  - For odd `r` and `8 ∣ g`, the numerator is `≡ 2 (mod 8)` (since `r² ≡ 1`, `3rg ≡ 0 (mod 8)`,
    `g² ≡ 0 (mod 64)`).
  - So `num/6 ≡ 3 (mod 4)` and `ΔM ≡ 1 (mod 4)`.
  - It is the `mod 4` shadow of the residue formula below, which the checker uses.
- **[comp]** (`repairs.py`): the rule matches exhaustive residues for `g = 4, …, 4096` (0 mismatches), and the +1
  rule holds (0 failures).

**Residue formula [proof + comp]** (`validate_odd.py`: 33,600 checks, 0 mismatches). For sign `σ` at scale
`g = h/2ⁱ`, take the lift `r = r_σ + m′g`, with `m′ = m − ⌊2ⁱτ_σ⌋` and `m ≥ 0` the lift index above the scale-`g`
root. Let `μ_σ = (n − Q(r_σ))/h mod 2ᴱ` and `a_σ = r_σ mod 2^{E+1}`. Then

  `M ≡ 2ⁱμ_σ − 3⁻¹m′(3a_σ² − 1)/2 + 3⁻¹B (mod 2ᴱ)`.

This follows from `Q(x + y) − Q(x) = y(3x² + 3xy + y² − 1)/6` and `C/g = (Ag² − B)/3`. It is exact once
`2^{E+1} ∣ g`, i.e. `k ≥ E + 1 + i`.

## 2. The two repairs [comp] (`repairs.py`, `repairs.txt`, `witnesses.txt`)

| k | shot | r | M | tests |
| --- | --- | --- | --- | --- |
| 37 | `g = h`, (1,1,1) | 62106878461 | 890083674873974517611 | `≡ 3 (mod 8)`, three squares; `0 ≤ M ≤ g²` (`M/g² = 0.0471`); `r ≥ 0` |
| 55 | `g = h/4`, (3,4,4) | 21472704932332029 | 1141920051680119734860046696729248 | `≡ 0 (mod 4)`, `≡ 5 (mod 9)`; `0 < M ≤ 27g²` (`M/g² = 14.075`); `r ≥ 0` |

Both are among the shots the certificate itself selects for these targets (`witnesses.txt`). For `k = 37` the
certificate also finds 12 further working shots on both signs. Vieta check for `k = 37`:
`62106878461 + 73184590827 + 2147484184 = 2³⁷`.

## 3. Why the naive covers fail, and what is actually free

- **One sign alone does not close [comp]** (`oddcover.py`, `oddcover2.py`).
  - With sign `+` and 2-adic rows only, holes remain near `τ₊ ≈ 0.07–0.09` (and elsewhere).
  - In each hole, one `μ₊` class survives every shot.
- **Linking the signs by Vieta, still 2-adic only, does not close either [comp]** (`jointcover.py`). For example,
  `τ₊ ∈ [0.0732, 0.0742]` meets `−` holes at `τ₋ ≈ 0.909`.
- **These are not fake holes.** On actual targets (`probe2.py`: `k = 37`, 5,000 targets), 14 targets have no
  working odd or even shot from the 2-adic rows at any scale `i ≤ 8`. Every one of them is rescued only by a
  (3,4,4) odd lift. So (3,4,4), with its 3-adic condition, is essential.
- **The 3-adic data is one parameter [proof].** Fix `k mod 18` and the classes `r₀ mod 1728`, `R₀ mod 144`. Then:
  - `R₀ mod 9`, `r₀ mod 54` and `h = 2ᵏ mod 54` are fixed.
  - Every lifted index is `r = r_σ + m′g`, with `r_−` determined by `r_+` through Vieta.
  - So, for every odd (3,4,4) shot of either sign at every scale,
    `M mod 9 = (n − C − Q(r))·g⁻¹ mod 9` is a function of the single parameter `ρ₃ = r₊ mod 27` (and the cell).
    `Q(x) mod 9` depends only on `x mod 54`, and `r` is odd.
  - In particular, `M mod 9` is **not** a free parameter per shot.

## 4. The certificate (`cover3.py`, `cover_all.py`)

**Parameter space.** It is a superset of the actual targets:
- `τ₊ ∈ [0, 1)`, with `τ₋` determined from it by Vieta (`t` ranges over the frozen interval `1/128 ± 1/1,440,000`);
- `μ₊, μ₋ ∈ ℤ/2⁸`, **independent** and free;
- `ρ₃ ∈ ℤ/27`, free;
- the 2-adic root classes `(a₊, a₋) mod 2⁹`. These are computed from `r₀` refined mod `2¹⁵·27` (512 subclasses),
  using `n ≡ Q(r₀) (mod 2¹⁴)`.

No relation is assumed beyond the proved ones (scale consistency, Vieta, the exact residue formulas).

**Shots.** Both signs; scales `g = h/2ⁱ`, `i ≤ 4`; every lift `m ≥ 0` that is size-valid on the whole cell.
- Size validity uses exact rational endpoints:
  `M/g² ∈ [8ⁱν_lo − A/3 − ρ_hi³/6, 8ⁱν_hi − A/3 − ρ_lo³/6] ⊂ [0, m³ − 1/1000]`, with strict `> 0` for (3,4,4).
  The `O(1/g²)` terms are absorbed for `k ≥ 14`.
- The `m³g²` window makes the box automatic (`seven_of_template` [Lean]); `r ≥ 0` holds by construction.

**Pass conditions** (sufficient):
- 2-adic rows: `M mod 2⁸` lies in a class on which the row criterion holds for every member (`v₂ ≤ 5`).
- (3,4,4) (`i ≥ 2`): `M ≡ 0, 3 (mod 4)`, which for `i ≥ 2` does not depend on `μ`, **and** `M mod 9 ∉ {0, 6}`.
  `≡ 0` is counted as failure.

**Certificate logic.** A target escapes only if both signs fail. Per `τ₊` cell (dyadic recursion from level 4,
depth ≤ 6) the cover computes:
- the `μ₊` not covered by the `+` 2-adic rows;
- the `μ₋` not covered on each dyadic piece of the induced `τ₋` interval;
- and, for each `ρ₃`, whether some (3,4,4) shot passes on each side.

A cell is closed when no `(ρ₃, μ₊, μ₋)` escapes. Cells straddling `τ₊ = 1 − 2t` are split, and none remained.

**Results [comp]:**
- First residual class (`cover3.txt`): **all 16 root-class pairs certified, 0 open cells.**
- All REPORT22 residual classes (`cover_all.txt`): **480/480 certified** (7,680 distinct keys, 0 open cells).
  - 0 classes have `4 ∤ n`, so step "separate `4 ∤ n`" is vacuous here.
  - This was not assumed: `cover_all.py` counts it.

**Validity range.** The argument needs `k ≥ 14` (class data `n mod 2¹⁴`; `2⁹ ∣ g` for `i ≤ 4`; size slack). The
targets with `k ≤ 21` are `< 2.75·10¹⁹` and are covered by Lean's `seven_upto` in any case.

## 5. End-to-end check on actual targets [comp] (`verify3.py`, `verify_all.py`)

For each target, the script computes:
- the true parameters (`r±` by bit lifting, `μ±`, `ρ₃`, the cell);
- every shot the certificate's model calls passing, together with its exact quotient.

It then compares the model's `M mod 2⁸`, `M mod 9`, size validity and Vieta prediction with the exact values, and
re-checks each claimed pass with the exact criterion.

| targets | k | claims | false claims | targets with no claim | model mismatches |
| --- | --- | --- | --- | --- | --- |
| 8,000 | 37, 55, 73, 109 (first class) | 111,084 | 0 | 0 | 0 |
| 10,500 | 19–200 (all 480 classes) | 146,436 | 0 | 0 | 0 |

This is a consistency check of the certificate's ingredients, not a substitute for it.

## 6. Full-band rerun (`fullband.py`)

> **Erratum (REPORT24 §1).** `fullband.py` tried only `E = 1, 2` in `r₋ = E·h − r₀ − r₊`. Globally `E = 3` also
> occurs (`2t + τ₊ > 2`; about 25% of targets), and such cells were wrongly counted as covered on the odd side.
> After the fix, the first configuration below saves 4,360 residue pairs, not 17,571, and leaves 57.15% uncovered,
> not 56.5% (even only: 57.36%). The §4 certificate is unaffected: its frozen `t` interval gives `2t + τ₊ < 1.016`.

This rerun is the REPORT17 checker (`cover2.py` model): the band `ν ∈ [1, 8)`, `t ∈ [0, 1)`, residues
`(R₀, r₀) mod 2ᴺ`, exact rational cells, scales `i ≤ 3`, depth 6. For `4 ∣ n` classes it adds the odd side of §4,
with these choices:
- 2-adic rows only, so (3,4,4) is not used;
- `μ±` free;
- `τ₋` linked to `τ₊` by Vieta, with `t` now ranging over the whole cell.

| run | uncovered residue-weighted measure | of which `4 ∤ n` | of which `4 ∣ n` |
| --- | --- | --- | --- |
| even only (`cover2.py 1 5 3 6`, `evenonly_N5_I3_d6.txt`) | 57.4% | — | — |
| with odd lifts, `N = E = 5`, `τ`-depth 3 | 56.5% | 43.0% | 13.5% |
| with odd lifts, `N = E = 6`, `τ`-depth 4 | 53.5% | 40.7% | 12.8% |

How to read this:
- **The band is not certified.** At this resolution, half of the residue-weighted measure is left open.
- **This is a resolution statement, not a list of holes.**
  - The cells are wide (`Δν = 1/64`, `Δt = 1/64`), so few shots are size-valid on a whole cell.
  - The largest open cells sit at the `ν ≈ 1` edge, where geometry, not arithmetic, is the problem. REPORT17
    already saw this.
  - No open cell here has been checked for reachability, and none is claimed as one.
- **Most of what is open is `4 ∤ n`** (three quarters of residue pairs). Odd lifts cannot touch it.
- At this coarseness, odd lifts remove only 1–4 points of measure. Their value is in closing specific robust cells,
  as in §4, not in the coarse grid.
- **Next step, not done here:** REPORT17-style robust point search (`holefind.py`) with the whole current menu,
  i.e. even shots, (3,4,4) at all scales, and odd lifts with the §3 3-adic parameter. This would locate the next
  genuine interior hole, if any, starting with `4 ∤ n` targets. A deeper grid run is the other option.

## 7. Status and rescore

- **Closed:** the REPORT17 interior hole, on the whole frozen interval, for `k ≥ 14`. The ingredients are:
  - REPORT18: the (1,2,2) lemma [Lean, given three squares];
  - REPORT19 and REPORT22: shots;
  - this report: odd singleton lifts of the existing rows.
- **What it rests on:**
  - Legendre's three-square theorem [paper]; only the `8m + 3` case is in Lean.
  - Dickson–Jones regularity of `3x² + 4y² + 4z²` [paper]. Doyle et al. row 89 was not re-read, because the host was
    unreachable. The criterion was checked exactly to `10⁸`.
  - The exact computations above.
- **Not closed:** the full band (§6). So there is still no tail cutoff overlapping the finite endpoint
  (`4.96·10⁴⁵` via Lin et al. [paper]; `2.75·10¹⁹` in Lean). **Benchmarks #5 and #6 remain not done.** The
  five-term conjecture and the 241-exceptions claim are not used.

## Files

- `lean/Proofs/OddLift.lean` (imported in `lean/Proofs.lean`): `four_dvd_Q_odd`, `three_mul_Q4_sub`,
  `odd_factor`, `odd_lift`, `odd_lift_unique`, `odd_root_quadratic`, `odd_roots_vieta`.
- `research/sevens/table/oddlift/`:
  - `repairs.py`, `validate_odd.py`, `witnesses.py`: the lemma, the residue formula, and the repairs;
  - `exactcheck.py`: the exact checker on actual `n`;
  - `oddcover.py`, `oddcover2.py`, `jointcover.py`, `probe.py`, `probe2.py`: the failed covers and the diagnostics
    of §3;
  - `cover3.py`, `cover_all.py`: the certificate;
  - `verify3.py`, `verify_all.py`: the end-to-end checks;
  - `union.py`, `tree_all.py`: regenerate the 480 residual classes;
  - `fullband.py`: the rerun;
  - `.txt`: outputs.
