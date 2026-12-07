# The ternary quadratic reduction of the five-window band construction

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only.
- **[comp]**: exact, exhaustive computation, not formalized.
- **[proof]**: a short argument given here.
- **[sample]**: Monte Carlo estimate.

No all-n theorem is claimed.

**Setup.**
- Band `B_H = [7Q(H+1), 7Q(H+2) − 1]`, of length `L = 3.5(H+1)(H+2)`.
- Windows `W5 = {(H−1,0), (H,0), (H+1,0), (H,1), (H,−1)}`, with offset radius `r = ⌈2√h⌉`.
- The singleton is `x = h + u`. There are three pairs with sums `Dₖ = 2h + aₖ` and differences `dₖ`; the pair
  indices are `h + (aₖ ± dₖ)/2`.
- The quartet (pairs 1 and 2) has `a₁ + a₂ = q`, so `A + B = 4h + q`. The triple (pair 3 plus the singleton) has
  `a₃ + u = j − q`, so `C = 2h + j − q − u`.

**Outcome.**
- There is no uniform selection lemma with a bounded number of `(A, u)` choices. The obstruction is exact, global
  and parametric (§3), not local: local solubility is cheap (§2).
- The restriction to drop is **"one fixed `(A, u)` per target"**. Restricting `q` to `{−1, 0, 1}` costs nothing
  in the tested range (§1).

## 0. The reduction, both directions [Lean] (`lean/Proofs/PairForm.lean`)

- **`pair_identity`:** `24(Q a + Q b) = D³ − 4D + 3Dd²`.
- **`seven_pairs_iff`:** for any `n, x` and `D, d : Fin 3 → ℤ`, the following are equivalent:
  - there are integers `aₖ, bₖ` with `aₖ + bₖ = Dₖ`, `aₖ − bₖ = dₖ` and `n = Q x + Σ(Q aₖ + Q bₖ)`;
  - `2 ∣ Dₖ − dₖ` for every `k`, and `24(n − Q x) − Σ(Dₖ³ − 4Dₖ) = 3 Σ Dₖ dₖ²`.

  The parity condition is per pair. Nothing ties the parities of different pairs, the singleton, or the four
  quartet offsets together.
- **`pair_window`:** `lo ≤ a, b ≤ hi ⟺ |d| ≤ D − 2·lo ∧ |d| ≤ 2·hi − D`. With the band window this reads
  `|aₖ| + |dₖ| ≤ 2r`.
- **`sevens_of_pair_form`:** if the ternary condition holds with `x ≥ 0` and `|dₖ| ≤ Dₖ`, then
  `Simplex.SumOfAtMost 3 7 n`. Nonnegative indices suffice because `Q(0) = Q(1) = 0`.
- **`pair_even`, `pair_odd` (parity-free form):**
  - `Q(m+e) + Q(m−e) = 2Q(m) + m·e²`;
  - `2(Q(m+1+e) + Q(m−e)) = 2(Q(m+1) + Q(m)) + (2m+1)·e(e+1)`.

  So the equation is `N′ = Σ_{Dₖ odd} Dₖ·tri(eₖ) + Σ_{Dₖ even} (Dₖ/2)·eₖ²`, with
  `N′ = n − Q(x) − Σ c(Dₖ)`. Here `c(2m) = 2Q(m)` and `c(2m+1) = Q(m+1) + Q(m)`.

## 1. Restricted families [comp] (`bandq.c`, `scanq.sh`, `tern.c`)

`bandq` is `band.c` with `Q4=q₁,q₂,…`, which keeps only the 3+4 splits whose 4-part offset sum lies in the list.
`tern.c` enumerates the pair parametrization directly. The two agree, for example on 2 misses for `q = 0` at
`H = 48`, 0 for `{0, −1}`, and 1 for `{0, −1}` at `H = 9`.

**Reproduction** at H = 8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 512:
- `q = 0` misses exactly 2 targets, both at `H = 48` (offsets 7558 and 8107);
- `q = −1` fills them;
- `q = −1` alone misses 1 target at `H = 8`.

This is exactly as stated.

**Consecutive H** (`q_single_4_290.txt`, `q_scan_4_600.txt`):

| family | failing H in [4, 600] |
| --- | --- |
| `q = 0` (H ≤ 290) | 22 values: 9, 20, 30, 42, 47, 48, 49, 60, 69, 77, 78, 79, 81, 100, 108, 120, 140, 144, 164, 203, 239, 287 (1 or 2 targets each) |
| `q = −1` (H ≤ 290) | 12 values: 8, 9, 20, 30, 36, 38, 41, 45, 65, 72, 87, 144 |
| `q ∈ {0, −1}` | **first failure `H = 9`**, then `H = 20`; nothing else up to 600 |
| `q ∈ {−1, 0, 1}` | **none**: every band `4 ≤ H ≤ 600` is covered |

**Failures of `{0, −1}` and witnesses** (all witnesses use `q = +1`):

| H | target `n` (offset) | witness: centre `(h, j)`, `q`, `u`, `D`, `d`, indices |
| --- | --- | --- |
| 9 | 1426 (271) | `h=10, j=0, q=1, u=−1`, `D=(16,25,20)`, `d=(2,7,0)`; indices 9 + (9,7) + (16,9) + (10,10) |
| 20 | 12183 (1403) | `h=20, j=1, q=1, u=−8`, `D=(29,52,48)`, `d=(7,6,2)`; indices 12 + (18,11) + (29,23) + (25,23) |

**The two `q = 0` misses at H = 48, filled by `q = −1`:**
- 7558: `h=48, j=0, u=−10`, `D=(76,115,107)`, `d=(0,7,13)`; indices 38 + (38,38) + (61,54) + (60,47). This target
  has 36 representations.
- 8107: `h=48, j=0, u=−7`, `D=(72,119,104)`, `d=(2,5,8)`; indices 41 + (37,35) + (62,57) + (56,48). This target
  has 120 representations.

**Repair:** use the symmetric family `q ∈ {−1, 0, 1}`. Negating all offsets sends `(j, q) ↦ (−j, −q)` and maps W5 to
itself, so `{0, −1}` was not closed under the symmetry of the window.

## 2. Local structure: exact bad classes [proof + comp] (`local_tern.py`)

Write `M = (24(n − Q x) − Σ(D³ − 4D))/3`, which is an integer because `3 ∣ D³ − 4D`. The equation is
`M = A d₁² + B d₂² + C d₃²` with `dₖ ≡ Dₖ (mod 2)`.

**At 2.**
- If some `Dₖ` is odd, there is **no obstruction**. For odd `D`, `D·d² = D + 8D·tri(e)`, and an odd multiple of
  `tri` is surjective on `ℤ₂`. So the attainable `M` are exactly `M ≡ Σ_{D odd} D (mod 8)`.
- That congruence is forced by the identity. For odd `D`, `(D³ − 4D)/3 ≡ −D (mod 8)`; for even `D`,
  `(D³ − 4D)/3 = 16Q(D/2)`.
- [comp] Checked mod `2⁹` for every triple of coefficients in `[1, 16]` with at least one odd: 0 mismatches.
- If all `Dₖ` are even, the condition at 2 is that of the plain form `⟨D₁/2, D₂/2, D₃/2⟩` at `N′ = M/8`.
- **Selection:** `q` odd forces exactly one of `A, B` to be odd. For `q` even, take `A` odd.

**At odd p.** Parity is a condition at 2 only, so `M` must be represented by `⟨A, B, C⟩` over `ℤ_p`. The exact
criterion is the recursive Jordan-splitting test `rule()`. The squarefree cases are:
- `p ∤ ABC`: no bad class.
- `p ‖ A` only: bad iff `(−BC|p) = −1`, `v_p(M)` is odd, and `(M/p^{v}|p) ≠ (A/p|p)`.
- `p ‖ A`, `p ‖ B`, `p ∤ C`. Write `μ` for the unit part of `M`.
  - If `(−(A/p)(B/p)|p) = −1`: bad iff `v_p(M)` is even and `(μ|p) ≠ (C|p)`.
  - Otherwise: bad iff `v_p(M) = 0` and `(M|p) ≠ (C|p)`.
- [comp] `rule()` agrees with solvability mod `p^K` in every case compared: 761 256 at `p = 3`, 1 753 300 at
  `p = 5` and 6 318 648 at `p = 7`, including coefficients with `v_p` up to 2. There were 0 mismatches.

**Uniform local selection [proof].**
- Among any 6 consecutive `A`, one has `A` odd and `3 ∤ A(4h + q − A)`, because the odd residues mod 6 cover all
  classes mod 3.
- Among any 3 consecutive `u`, one has `3 ∤ C`.
- That removes the obstructions at 2 and 3. Primes `p ≥ 5` dividing `ABC` are bad only on the classes above, so
  each one removes a proportion `O(1/p)` of choices.
- [sample] (`gap.py`): about 70% of random `(choice, target)` pairs are locally soluble everywhere, at `H = 32`
  and `H = 128` alike.

## 3. The exact obstruction: one ternary form is sparse [Lean + proof + comp]

**`pair_form_card_le` [Lean].** Fix `x` and `D`. Every set of targets represented with `|dₖ| ≤ 2r` and
`dₖ ≡ Dₖ (mod 2)` has at most `(r + 1)³` elements. The reason: `n` depends only on `(|d₁|, |d₂|, |d₃|)`, and with
the parity fixed, `|dₖ|` is determined by `⌊|dₖ|/2⌋ ∈ [0, r]`.

**Consequence [proof].** Take any rule that assigns to each target a choice from a set `𝒞` of tuples
`(h, j, q, A, u)`. It covers at most `|𝒞|(r + 1)³` targets. Covering `B_H` therefore needs

  `|𝒞| ≥ 3.5(H+1)(H+2)/(r+1)³ ≈ 0.44·√H`.

- So no lemma of the form "for every `n`, some choice in a progression of bounded length represents `n`" can hold,
  whatever local conditions it imposes.
- With `q ∈ {−1, 0, 1}` and the 5 centres, the `(a₁, u)` search box around the symmetric choice must have radius
  `ρ ≫ H^{1/4}`.
- **Size regime.** This is not a failure of local-to-global in the usual sense. The ternary form has discriminant
  `ABC ≍ 8h³`, while `M ≍ h²`, which is far below the range `M ≫ disc^{c}` where Duke–Schulze-Pillot-type results
  (themselves ineffective) apply. The expected number of representations per `M` is
  `≍ √M/√(ABC) ≍ h^{−1/2}`, so most locally soluble `M` are not represented.

**Data.**

| H | best single choice covers | bound `(r+1)³/L` | distinct choices per target (min) | box radius needed `ρ` |
| --- | --- | --- | --- | --- |
| 16 | 0.285 | 0.681 | 48 | 3 |
| 32 | 0.238 | 0.560 | 145 | 3 |
| 64 | 0.146 | 0.327 | 142 | 4 |
| 128 | 0.109 | 0.236 | 117 | 6 |
| 256 | 0.074 | 0.155 | 256 | 6 |
| 384 | 0.064 | 0.133 | 290 | 6 |
| 512 | 0.055 | 0.113 | 468 | 8 |

Notes on the table:
- These are from `tern H -1,0,1`; `ρ` is the `max_rho` column of `tern`.
- The best single choice covers about half its counting bound, and both decay like `H^{−1/2}`.
- Every target nevertheless has at least 48 working choices, and the minimum grows.

**[sample] Local versus integral** (`gap.py`, 4000 random pairs with `h = H`):

| H | locally soluble | integral, any size | integral in window |
| --- | --- | --- | --- |
| 32 | 0.722 | 0.204 | 0.119 |
| 128 | 0.702 | 0.112 | 0.048 |

The integral rate halves when `H` quadruples (`h^{−1/2}`). The window removes a further constant factor, which is
the size restriction.

**Special families, compared with REPORT12.**
- `A = B = C`: forces `u = j − 3q/2` and `A = 2h + q/2`. Then `M = A·Σd²` needs `A ∣ M`. This is REPORT12's
  common-shift obstruction: divisibility by a modulus in a window of width about `√h`.
- `A = B`: for each `d₃`, `A ∣ M − C d₃²` with a sum-of-two-squares quotient. That is a sparse set times about
  `√h` values of `d₃`, still one choice and still bounded by `pair_form_card_le`.
- Distinct `A, B, C ≈ 2h`: the general sparse regime above.

All three special families are single-form statements, so all three are capped by the same `(r+1)³`.

## 4. What this says about the route

- **Which restriction kills the lemma:** fixing `(A, u)` as a function of `n` from any bounded menu. Neither
  parity nor local conditions is the problem: parity is handled exactly by `seven_pairs_iff`, the obstruction at 2
  disappears with one odd `D`, and the one at 3 with a choice mod 6.
- **What survives:** the identity `Σ_{(A,u)∈𝒞} r_{A,u}(M_{A,u}(n)) ≥ 1`, which needs `|𝒞| ≫ √H`. An averaged
  representation count over `≍ √H` ternary forms of discriminant `≍ h³` is a genuine sum over the whole family.
  Bounding it below pointwise in `n` is again the `s = 7` Hilbert–Kamke difficulty of REPORT12, now written as an
  average of class numbers or ternary theta coefficients.
- **Repair supported by witnesses:** use `q ∈ {−1, 0, 1}` instead of `{0, −1}`. Its witnesses cover every
  `4 ≤ H ≤ 600`, and it fixes the only two `{0, −1}` failures (H = 9, 20).

## Files

- `bandq.c`: `band.c` plus the `Q4=` quartet filter. `scanq.sh` runs it.
- `tern.c`: pair-parametrized checker, witnesses, coverage statistics.
- `local_tern.py`, `gap.py`.
- `q_single_4_290.txt`, `q_scan_4_600.txt`.
- `lean/Proofs/PairForm.lean`, imported in `Proofs.lean`.
