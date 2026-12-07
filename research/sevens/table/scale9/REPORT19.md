# Closing the `M₁₂₂ ≡ 1 (mod 3)` subcell by changing the scale: stop rule, odd scales, and the obstruction

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[proof]**: an argument given here, not formalized.
- **[comp]**: exact integer/rational computation.
- **[sample]**: diagnostic sampling, not a table row.

The bounded (1,2,2) lemma of REPORT18 is kept. **The subcell is not closed.** Since the old hole is not closed, no
full-band rerun was done, and there is no tail threshold.

## 1. Stop rule for fixed denominators [Lean] (`lean/Proofs/StopRule.lean`)

- **`isotropic_perp_square`** (any field): if `b·b = 0`, `b·v = 0`, `v·v = M` and `b ≠ 0`, then `−M` is a square.
  With `c = b × v`: `b × c = (b·v)b − (b·b)v = 0` gives `c = λb`, and `c × v = −Mb = λ²b` gives `λ² = −M`.
- **`stop_rule`:** let `B` be an integral 3×3 matrix with `Σₖ B_ik² = d²` for every row, `p ∣ d`, a row `i` not
  `≡ 0 (mod p)` and `d ∣ (Bv)_i` (row `i` of `B/d` integral on `v`). If `−M` is a nonsquare mod `p`, this is a
  contradiction. Reducedness supplies such a row, and `BBᵀ = d²I` gives the norm identity for every row.
- **Reachability [comp]** (`witnesses.py` (1)). At a fixed scale (`k = 30`) and fixed `r₀ = h/64`, moving `R₀` by
  8 moves `M₁₂₂` by 16, which is invertible mod every odd prime. Within the cell this reaches
  `n = 1 315 311 291 740 716 620 102 762 496`, with `M₁₂₂ = 414 048 224 725 871 422`, where `−M₁₂₂` is a nonsquare
  mod 3, 5, 7, 11 and 13. In general, CRT does the same for any fixed finite list: mod 3 it is automatic, since
  `M ≡ 1`; for every other odd prime, a class with `−M` a nonsquare exists.
- So no fixed menu of denominator primes works for this norm.

## 2. Changing the scale [comp + proof]

For a scale `g = d·2^{k−i}` and a row with `C = Σ 2Q(ag) = (g³A − gB)/3`, we have `C ≡ 0 (mod 2^{k−i})`. In the
cell `r₀ < 2^{k−i+1}`, so the dyadic lift forces `r = r₀ + 2^{k−i+1}s` with even `r`. The odd part is the exact
congruence `Q(r) ≡ n − C (mod d)`. With `ν_g = ν·8ⁱ/d³` and `ρ = r/g = (2^{i+1}t + 2s)/d`:

  `M/g² = ν_g − A/3 + B/(3g²) − (ρ³ − ρ/g²)/6`.

**Your proposed scales (exact size certificates, `sizes_d.py`):**

| d | size-valid shots, i = 2..5 | `Q mod d` reaches | verdict |
| --- | --- | --- | --- |
| 3 | 2 in total: `(1,1,1)` `s = 3` at `i = 2`; `(1,1,4)` `s = 14` at `i = 4`; none at `i = 3` | 3/3 | fails at **size** |
| 5 | 4, all at `i = 3` | 3/5 | fails at the **congruence** |
| 7 | 12, over `i = 3, 4, 5` | 5/7 | fails at the **congruence** |

**The scale with room: `g = 9h/16` (`d = 9`, `i = 4`), `ν_g = 4352/729 ≈ 5.9696`.**
- Nine size-valid shots (`sizes9.py`, exact rational bounds over the frozen cell): (1,2,2) at `s = 0..5`
  (`M/g² ∈ [0.057, 0.303]`), (1,1,2) at `s = 10, 11` (`0.738`, `0.118`), and (1,1,1) at `s = 13` (`0.834`).
- All lie inside `M ≤ g²`, so the box is automatic and the norm test is Legendre alone (`Q3(M)`, or `Q3(2M)` for
  (1,1,2)). No mod-3 condition remains.
- Closed form, verified on 2400 exact evaluations (`formula_check.py`):

  `6912·M = 12288R₀ − 729A·h² + 2304B − 768s·r₀² − 96s²·r₀h − 4s³h² + 256s`.

  Integrality is `27 ∣ RHS`. `M mod 64` depends only on `(R₀ mod 72, r₀ mod 1728, k mod 18)` once `k ≥ 12`.
- **Subcell in residues:** `M₁₂₂ ≡ 1 (mod 3) ⇔ 2R₀ ≡ r₀² + r₀h (mod 3)`.

**Exact class table (`table9.py`, `table9.txt`).** Each row works for its entire class, with endpoint corrections
included. Out of 2592 subcell classes per phase:

| phase | covered | uncovered at the congruence | uncovered at the norm (Legendre-bad class mod 64) |
| --- | --- | --- | --- |
| `k ≡ 0 (mod 3)` | 288 | 1824 | 480 |
| `k ≡ 1 (mod 3)` | 1536–1824 | 576–960 | 96–288 |
| `k ≡ 2 (mod 3)` | 1632 | 576–768 | 192–384 |

No class fails at the box, and no class is undetermined.

**First reachable uncovered class (`k ≡ 0`):** `k ≡ 0 (mod 18)`, `R₀ ≡ 6 (mod 72)`, `r₀ ≡ 0 (mod 1728)`. It fails at
the **congruence**. Exact witness (`witnesses.py` (2)): `k = 36`, `r₀ = 1 073 741 184`,

  `n = 344 800 963 262 078 397 209 347 885 454 784`,

which is in the cell and in the subcell. All nine shots are non-integral (residues of `n − C − Q(r)` mod `g`
printed), and every REPORT17 table shot (`i ≤ 3`) fails.

**Diagnostic union [sample]** (`menu_direct.py`): all size-valid shots for `d ∈ {3, 5, 7, 9}` and `i = 2..5`
(41 shots), checked directly:

| k | uncovered subcell targets (of 300) |
| --- | --- |
| 36 (`≡ 0 mod 3`) | 38 |
| 37 (`≡ 1`) | 0 (mostly `d = 3`, `i = 4`) |
| 38 (`≡ 2`) | 18 |

For the first uncovered `k = 36` target, `n = 344 800 963 262 081 499 153 756 086 359 158`, **every one of the 41
shots fails at the congruence** (`diag_first.txt`).

## 3. Why changing the scale this way cannot close the cell [proof]

**Window–period lemma.** Take a row with window `m³` at a scale with odd part `d`.
- The size-valid lifts `s` form an interval of length at most `(d/2)(6m³)^{1/3} ≈ 0.91·m·d`.
- Given `r₀` and `k`, each lift is integral for exactly one class of `n` modulo each `p ∣ d` (or modulo `9` for
  `3 ∣ d`).
- In the cell, `n mod p` is reachable in every class: replacing `R₀` by `R₀ + 8` moves `n` by `8h`, which is
  invertible mod `p`.
- So a scale whose shots are fewer than the number of classes they must serve leaves reachable targets with no
  integral shot. For `p ≥ 5`, `Q mod p` is not even surjective (3/5 for `p = 5`, 5/7 for `p = 7`).
- For a finite menu of odd scales, CRT combines these failures, which is the pattern observed above.

This is the congruence analogue of the stop rule. Changing the norm by an odd scale trades the 3-adic norm obstruction
for an odd-part integrality obstruction, and with gcd-1 rows (`m = 1`) the size window is always shorter than the
period.

**What could close it.**
- A construction where integrality at the odd part is automatic: the odd part dividing `C` and `Q(r)`
  simultaneously, e.g. `r ≡ 0 (mod 3d)` with `n − C ≡ 0`. That is a divisibility condition on `n` itself, i.e. the
  divisor barrier again.
- Or rows with `m ≥ 2` and proved criteria, whose windows are long enough to contain a full period. The only such
  rows are the `2ˢ`-scaled ones, and they bring 2-adic divisibility conditions (REPORT17 §4).

## 4. Status

- **Proved [Lean]:** `isotropic_perp_square`, `stop_rule`. Previously proved and kept: `bounded_rep122`,
  `seven_of_122_extended`, `seven_of_template`, `seven_of_template_box`.
- **Exact table:** the `d = 9` scale covers 288/2592 subcell classes at `k ≡ 0 (mod 3)` and 1248–1824/2592 at the
  other phases. The rest fail at the congruence or at Legendre's norm.
- **First reachable uncovered class:** `k ≡ 0 (mod 18)`, `R₀ ≡ 6 (mod 72)`, `r₀ ≡ 0 (mod 1728)`, failing at the
  congruence, with an exact witness.
- **Old hole not closed:** no full-band rerun and no tail threshold. The published finite range (about
  `4.9625·10⁴⁵`, via Lin et al.) and Lean's `seven_upto` (about `2.75·10¹⁹`) are unchanged.

## Files

- `research/sevens/table/scale9/`:
  - `formula_check.py`;
  - `sizes9.py`, `sizes_d.py`;
  - `classes9.py`, `table9.py`, `diag9.py`;
  - `witnesses.py`, `menu_direct.py`, `diag_first.py`;
  - their `.txt` outputs.
- `lean/Proofs/StopRule.lean`, imported in `Proofs.lean`.
