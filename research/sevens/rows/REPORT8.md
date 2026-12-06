# Selection theorem, widened window, and the 32-row table

The all-n theorem remains open. All Lean results below compile through `Proofs.lean` with axioms
[propext, Classical.choice, Quot.sound]. Nothing uses sorry, admit, native_decide, GRH or sampled certificates.

## 1. Widened even window (unconditional): `Proofs/Uniform/Window123Even.lean`

**`six_window_even`**: let `H = 2^h`, `2H | r`, and `12H³ ≤ r + 2H ≤ 16H³`. Then `r` is a sum of at most six
tetrahedral numbers. Write `r = Hs` and `m = s + 2 − 12H²`; then `m` is even and `0 ≤ m ≤ 4H²`.

- **Case `NotExc(6m)`.**
  - `rep_123` gives `m = x² + 2y² + 3z²`. Since `m` is even, `x ≡ z (mod 2)`.
  - `even_control`: if `|x| > |z|`, set `X = |x|`, `Z = |z|`, `x' = (X − 3Z)/2`, `z' = (X + Z)/2`. Then
    `x'² + 3z'² = x² + 3z²` and `x'² ≤ z'²`, so `4x'² ≤ m ≤ 4H²`.
  - So `|x'| ≤ H`, `|y| ≤ 2H`, `|z'| ≤ 3H`, and centres `(H, 2H, 3H)` apply.
- **Otherwise** `m = 2x` and `3x = 4^e(8l+7)`.
  - `notExc_shift_wide`: `x = 4^e·w` with `w ≡ 5 (mod 8)`. Since `w ≥ 5`, `4^e ≤ 2H²/5 < H²` and `e < h`.
  - So `x + 2H²` is not exceptional, and it is at most `4H²`. Equal centres at `2H` apply (`six_of_divisor`).

## 2. Global assembly (proved): `Proofs/Uniform/Assembly.lean`

**`RowHyp`**: for `h ≥ 28`, `H = 2^h`, `P = 2^(h−4)`: if `P | r` and `12H³ ≤ r + 2H ≤ 16H³`, then `r` is a sum
of at most six.

**`seven_of_rowHyp : RowHyp → ∀ n, SumOfAtMost 3 7 n`.**
- `n ≤ B`: use `seven_upto_B`.
- `n > B`: take the least `h` with `64n < 6152·8^h`. Minimality gives `769·8^h ≤ 64n`. If `h ≤ 27`, then
  `n < 96.125·8^27 ≈ 2.3·10²⁶ < B`, so `h ≥ 28`.
- The dyadic selector gives `t < P` with `Q(2t) ≡ n (mod P)`. `Nat.find` picks the last `k = 2t + 2Pj` with
  `Q(k) + 49152P³ ≤ n + 32P`. The initial candidate fits because `Q(2t) ≤ 64P³` and `n ≥ 49216P³`.
- Upper bound, in units of `P` (`H = 16P`):
  - If `r + 32P > 65536P³`, then `Q(k) < 328192P³ + 32P`.
  - So `k < 126P`: otherwise `k³ − k ≥ 2000376P³ − 126P > 6(328192P³ + 32P)`.
  - Then `k + 2P < 128P`, and the exact step bound `2(Q(k+2P) − Q(k)) ≤ 2P(k+2P)²` gives a jump of at most
    `16384P³ = 4H³`.
  - That contradicts the choice of the last `k`.

## 3. The 32 rows (`r = Pz`, `z mod 32`)

`seven_of_rows : RowsLow → OddCap → ∀ n, SumOfAtMost 3 7 n` (`Proofs/Uniform/Rows.lean`).

| Rows | Status in Lean, full interval, every `h ≥ 28` | Sampled coverage by proved rules (`rows.py`) |
|---|---|---|
| `z ≡ 0` (`2H \| r`) | **Complete**: `six_window_even` | 100% |
| `z ≡ 16` (`H \| r`, `m` odd) | **Complete given `OddCap`** (`row16_of_oddCap`). Unconditional only for `r + 2H ≤ 13H³` (`six_window_123`) | 67.5% |
| `z ≡ 8` | Open | 84%, from `(4,4,5)` at `H/2`, `4 \| m` |
| `z ≡ 24` | Open | 0%: at `H/2`, `m ≡ 2 (mod 4)` for `(4,4,5)` and `m ≡ 1 (mod 4)` for `(4,5,5)`, and no lemma covers either |
| `v₂(z) ≤ 2` (24 rows) | Open | 0%: no proved form has a window at any scale `G \| r` |

Row 16 checks:
- `capx.py` reproduces the claim exactly: among odd `m ≤ 10⁷`, 19 fail `4x² ≤ m` (the largest is 2155), and
  only 1 and 47 fail `3x² ≤ 2m`.
- `(4,5,5)` at `H/2` covers `[13.08, 16]H³` with `4 | m`, but only when `m mod 5 ∈ {0,1,4}`.
- `(4,4,5)` at `H/2` gives odd `m`, covered only for `m ≡ 5 mod 20` or `m ≡ 9 mod 36`.
- No forced-partner implication was found.

Why the low rows fail:
- With only `P = H/16` dividing `r`, every admissible scale `G ≤ 2^v·P` has `r/G³ ≥ 8^(4−v)·12`.
- The six-term rule then needs a ternary form with all centres around `8^(4−v)·12` to the power 1/3, e.g. about 37 for `v = 0`.
- No representation theorem for such forms is available. This is an absence of a representation theorem, not a
  local impossibility.

Choice of `k` (Step 4):
- Along `k_j = 2t + 2Pj`, the row advances by an odd step mod 32.
- A row-0 candidate is guaranteed only if about 32 candidates fit inside the window. That needs `k ≲ √2·H`, which
  holds only near the bottom of each octave.
- So `k`-freedom alone does not replace the low rows.
- The cheaper fallback (an odd cap `m ≤ 3H²/2`) is itself an unproved universal cap, and a single strip would
  still need tiling. It was not formalized.

## 4. First surviving family and the missing assertions

- **First surviving family.** Every `n > B` whose selected residual lies in a row with `v₂(z) ≤ 3`. These rows
  are equidistributed: 20000 random `n` in `(B, 8B)` give about 1/32 per row. A concrete member is
  `n = 2809616027319847939844921897`, with `h = 29`, `k = 1744546514`, and row `z ≡ 1`.
- **Exact missing assertions** (`seven_of_rows`):
  - **`RowsLow`**: for `h ≥ 28`, if `2^(h−4) | r`, `2^h ∤ r`, and `12H³ ≤ r + 2H ≤ 16H³`, then `r` is a sum of
    at most six.
  - **`OddCap`**: every odd `m` has `m = x² + 2y² + 3z²` with `4x² ≤ m`, or else `m ≤ 2155`.

## Dependency chain of the reduction

`seven_of_rows` → `seven_of_rowHyp`, which uses `seven_upto_B`, `exists_tet_two_mod`, `Cj_spec`,
`tet_step_le` and `seven_of_six_add`.
- Row 0 → `six_window_even`, which uses `rep_123` (from `rep_112` and Legendre), `even_control`,
  `notExc_shift_wide`, `six_of_centres` and `six_of_divisor`.
- Row 16 → `row16_of_oddCap`, which uses `six_of_centres`.
