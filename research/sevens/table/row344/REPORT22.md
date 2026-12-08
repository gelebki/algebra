# The regular row (3,4,4) on the REPORT17/18/19 subcell

Labels:
- **[proof]**: an argument given here.
- **[comp]**: exact computation, scripts in this directory.
- **[paper]**: published, not re-read here.

The Brady exception scan (REPORT21) is paused. This is an alternate route around benchmark #5, not a proof of Brady's
fixed-form statement.

## 0. Outcome

- **`k ≡ 0, 2 (mod 3)`:** the remaining subcell is **closed** by the row (3,4,4) alone (mod-4 identity and mod-9
  test), for every residue class, at paper level.
- **`k ≡ 1 (mod 3)`:** **not closed.** Together with REPORT19's scale-3 and scale-9 shots, every phase still leaves
  definite reachable holes. The first is `k ≡ 1 (mod 18)`, `r₀ ≡ 88 (mod 1728)`, `R₀ ≡ 150 (mod 288)`, with exact
  witnesses at `k = 37` and `k = 55`.
- The old REPORT17 hole is therefore not closed, the full-band checker was not rerun, and benchmarks #5/#6 do not
  move.

## 1. The form `G = 3x² + 4y² + 4z²` and its criterion

**Criterion used:** a positive `M` is represented iff `M ≡ 0, 3 (mod 4)` and `M ≠ 9ˢ(9t + 6)`.
- **Necessity [proof].** `G ≡ 3x² (mod 4)`. If `3 ∣ G` then `3 ∣ y, z`, so `4y² + 4z² ≡ 0 (mod 9)` and
  `3x² ≡ M (mod 9)`. `M ≡ 6` would force `x² ≡ 2 (mod 3)`, which is impossible; `9 ∣ M` forces `3 ∣ x` and descent.
- **Sufficiency [paper].** This is regularity (Dickson–Jones), as listed in Doyle et al., Table 1 row 89. That
  source could not be fetched here (host not reachable), so it was not re-read.
- **Exact check [comp]** (`crit344.c`): for every `1 ≤ M ≤ 10⁸` the criterion matches representability exactly, with
  0 mismatches in either direction (`crit344_1e8.txt`). The representation is ordinary, and the box below is
  automatic.

## 2. The shots: exact form, sizes, regression [proof + comp] (`row344.py`)

Template `(3,4,4)` at `g = h/4` (`A = 155`, `B = 11`, `m = 3`, window `M ≤ 27g²`). Lifts `r = r₀ + 2gj`, `j = 1, 2`:

  `Mⱼ = 4R₀ − (155g² − 11)/3 − j(3r₀² + 6r₀gj + 4g²j² − 1)/3`.

This was checked against the definition on 300 random targets: 0 mismatches.
- **Sizes over the frozen hole** (exact rational endpoints, `h ≥ 2¹²`): `M₁/g² ∈ [14.8709, 14.8712]` and
  `M₂/g² ∈ [5.1586, 5.1590]`. So `0 < Mⱼ ≤ 27g²`, and the box `|x| ≤ 3g`, `|y|, |z| ≤ 4g` is automatic
  (`seven_of_template` [Lean]).
- **Regression** (`k = 36`, `r₀ = 1073741184`, `n = 344800963262078397209347885454784`): `M₁ ≡ 0 (mod 4)`,
  `≡ 5 (mod 9)`; `M₂ ≡ 3 (mod 4)`, `≡ 7 (mod 9)`. Both pass.

## 3. Exact periodicity and the finite check [proof + comp]

From `3Mⱼ = 12R₀ − 155g² + 11 − j(3r₀² + 6r₀gj + 4g²j² − 1)` with `g = 2^{k−2}`:
- **Mod 4:** `Mⱼ mod 4` is determined by `(g mod 12, r₀ mod 12)`. For `k ≥ 4` and even `r₀`, **`M₁ ≡ 0` and
  `M₂ ≡ 3 (mod 4)`**, independent of `R₀`. This was asserted on every class.
- **Mod 9:** `Mⱼ mod 9` is determined by `(R₀ mod 9, r₀ mod 27, g mod 27)`, and `g mod 27` has period 18 in `k`.
  - A class passes if `Mⱼ mod 9 ∈ {1, 2, 3, 4, 5, 7, 8}`, which is sufficient: then `Mⱼ ≠ 9ˢ(9t + 6)`.
  - `≡ 6` is a definite failure.
  - `≡ 0` needs the exact valuation.
- **Class space:** `R₀ mod 72` (`≡ 6 mod 8`), even `r₀ mod 1728`, `k mod 18`, restricted to the subcell
  `2R₀ ≡ r₀² + r₀h (mod 3)`. It refines both the (3,4,4) data and REPORT19's table.

**Result (`certify344.txt`):**

| phase | classes certified by (3,4,4) | further certified by `g = 9h/16` | uncertified |
| --- | --- | --- | --- |
| `k ≡ 0 (mod 3)` | 2592/2592 | — | 0 |
| `k ≡ 2 (mod 3)` | 2592/2592 | — | 0 |
| `k ≡ 1 (mod 3)` | 1824/2592 | 384–576 | 192–384 |

For `k ≡ 1`, the fraction not certified by (3,4,4) is `768/2592 = 24/81` per phase, matching your enumeration.

## 4. `k ≡ 1 (mod 3)`: exact valuation, union, and the residual

**Union with REPORT19's shots** (`union.py`; `d = 9`, `i = 4`: nine shots; `d = 3`, `i = 2`: `(1,1,1)` `s = 3`;
`d = 3`, `i = 4`: `(1,1,4)` `s = 14`; sizes certified in REPORT19).
- **General shot formula:** `L·M = 3·8ⁱR₀ − d³A·h² + d·4ⁱB − 3·4ⁱs·r₀² − 3·2ⁱ⁺¹r₀h·s² − 4h²s³ + 4ⁱs`,
  with `L = 3d·4ⁱ`. Verified on 200 random targets, all shots: 0 mismatches.
- **Class dependence:** `N mod 64L` depends on `R₀ mod d·2^{max(6−i,0)}`, `r₀ mod 32d` and `h mod 3d`, so the class
  space `R₀ mod 144`, `r₀ mod 1728`, `k mod 18` suffices.
- With mod-64 tests, 384/384/192/384/384/192 of 5184 classes per `k ≡ 1` phase remain uncertified. All have
  `M₁ ≡ 6 (mod 9)`, and `M₂ ≡ 0` or `6 (mod 9)`.

**Exact one-parameter analysis (`tree.py`).** Inside a residual class put `R₀ = R₀ᶜ + 144t`:
- every shot's integrality and `(M₁, M₂) mod 9` are fixed;
- each integral 2-adic shot has `M(t) = M(0) + ct` with `c = 2ⁱ·144/d`;
- `M₂ ≡ 0 (mod 9)` fails on a nonempty 3-adic set of `t` (for example `M₂/9 ≡ 6 (mod 9)`).

A depth-first search over `t mod 2ᵃ` decides each branch: some shot provably passes, or every shot provably fails.
- Example of a covered class: `R₀ ≡ 6 (mod 144)`, `r₀ ≡ 16 (mod 1728)`. There
  `M₁₁₄(t) = 2⁶(53 + 12t)` has odd part `≡ 5` or `1 (mod 8)`, so it passes for every `t`. The mod-64 table had been
  too coarse (`residual_refine.txt`).
- Covered vs not covered per phase: 288 vs 96 (`k ≡ 1, 4, 10, 13 (mod 18)`) and 144 vs 48 (`k ≡ 7, 16`).

**First reachable residual:** `k ≡ 1 (mod 18)`, `r₀ ≡ 88 (mod 1728)`, `R₀ ≡ 150 (mod 288)` (that is,
`R₀ ≡ 6 (mod 144)` and `t` odd), inside the frozen hole and subcell. On the whole subclass:
- both (3,4,4) lifts are `≡ 6 (mod 9)`: they fail at the **norm** (3-adic) condition;
- all scale-9 shots and the scale-3 `(1,1,1)` shot are non-integral: they fail at the **congruence**;
- the scale-3 `(1,1,4)` shot is integral with `M = 2⁶·(odd ≡ 7 mod 8)`, `= 4³(8b + 7)`: it fails at the **norm**
  (2-adic) condition.

**Exact witnesses** (`hole_witness.txt`):
- `k = 37`: `n = 2758407706096627177688322269486588`.
- `k = 55`: `n = 49691055669250699218925284312361879173793585798652`.

Every union shot and every REPORT17 table shot was checked directly with exact criteria: none works. (A hole in the
table is not a counterexample to seven.)

## 5. Rescore

- The REPORT17 hole is closed for `k ≡ 0, 2 (mod 3)`, at paper level (Legendre for REPORT18's part, Dickson–Jones
  regularity for (3,4,4)).
- It is **not** closed for `k ≡ 1 (mod 3)`; the residual is reachable, with exact witnesses.
- Hence no full-band rerun, no tail threshold, and **benchmarks #5 and #6 are unchanged** (not done).

## Files

- `research/sevens/table/row344/`:
  - `crit344.c` (`crit344_1e8.txt`);
  - `row344.py`;
  - `certify344.py`, `union.py`, `tree.py`;
  - `residual_witness.py`, `residual_refine.py`, `hole_witness.py`;
  - `.txt` outputs; and copies of `table9.py`, `rows.py`.
