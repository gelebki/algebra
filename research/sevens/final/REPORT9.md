# Final Pollock pass: regressions pinned, selector obligation refuted for the certified union

**Outcome.** The all-n theorem `∀ n, SumOfAtMost 3 7 n` is **not** proved. Both regressions are now Lean
theorems. The proposed selector obligation, for the union of every residual rule we have certified, is
**false**: an explicit counterexample sits 4 above the finite base. The fallback `seven_of_rows : RowsLow →
OddCap → ∀ n` is unchanged.

All Lean below compiles through `Proofs.lean` (`lean/Proofs/Uniform/Regressions.lean`). Each theorem depends
only on [propext, Classical.choice, Quot.sound]. Nothing uses sorry, admit, native_decide, new axioms, GRH or
sampled certificates.

## 1. Regressions (Lean)

Throughout, `H = 2^29` and `Q(k) = tet k = (k³ − k)/6`.

**A.** `n = 90H³ + 1 + 32Hj` with `|32j| ≤ H²`.

- **`regA_miss`.** For every `k` and every `h ≥ 28`, with `G = 2^h`, the conditions `G | n − Q(k)` and
  `12G³ ≤ r + 2G ≤ 16G³` cannot both hold. These are rows 0 and 16 of the old window.
  - `h ≥ 30` is impossible by size.
  - `k_form` gives `n ≡ 1 (mod G)`, hence `k = 2 + 2Gt`:
    - odd `k` gives `Q(k) ≡ 0 (mod 4)` (`tet_odd_mod4`);
    - even `k = 2u` uses `3(Q(2u) − 1) = (u − 1)(4u² + 4u + 3)` with an odd factor (`u_cong_one`).
  - The candidates then jump across the window:
    - `G = H/2`: `8H+2` overshoots and `9H+2` exceeds `n`;
    - `G = H`: `6H+2` overshoots and `8H+2` undershoots.
  - The check uses the band endpoints `89H³+1` and `91H³+1` and monotonicity of `Q`.
- **`regA_seven`.** Every such `n` is a sum of seven: `k = 2`, `r = n − 1`, equal centres `C = 4H`, and
  `m = (13/2)H² + 8j + 1 ∈ [0, C²]` with `m ≡ 1 (mod 8)`. This is the new complete rule
  **`six_equal_eight`**: if `4 | C`, `8C | r` and `C³ ≤ r + C ≤ 2C³`, then `r` is a sum of six.
- **`regA_indices`.** At `j = 0` the indices are `13H/2, 3H/2, 9H/2, 7H/2, 4H+1, 4H−1, 2`.

**B.** `n = 2809616027319847939844921897`.

- **`regB_rows`.** `k = 1744546514` gives row 1 and `k = 1274784466` gives row 16 (`P = 2^25`). Both
  residuals lie in the `[12, 16]H³` window.
- **`regB_seven`.** The indices `1274784466, 851006076, 222735748, 1792336450, 355147198, 1610612753,
  1610612719` sum to `n`. Their centres are `H, 2H, 3H` with `x = 314135164 < H`, so OddCap is not needed here.

## 2. The universal target, made precise

**Certified union `U`.** A residual `r` is in `U` at a dyadic `G = 2^g` if one of these holds. Each is an
unconditional Lean theorem.

| Rule | Condition | Lean |
| --- | --- | --- |
| E | `G \| r`, `m = r/G − G² + 1 ∈ [0, G²]`, `NotExc m` | `six_of_divisor` (contains `six_equal_eight`) |
| W0 | `2G \| r`, `12G³ ≤ r + 2G ≤ 16G³` | `six_window_even` |
| W1 | `G \| r`, `12G³ ≤ r + 2G ≤ 13G³` | `six_window_123` |
| F | `G \| r`, `m = r/G + 5 − 135G² ∈ [0, 64G²]`, `m mod 64` safe | `seven_456_of` / `safe64_rep` |

**Obligation `SEL(U)`:** for every `n > B`, there exist `k` and `g` with `n − Q(k) ∈ U` at `G = 2^g`.
Together with `seven_upto_B`, this would give the all-n theorem. Unlike the 32-row route, it allows every `k`,
not only the selector's.

**Result: `SEL(U)` is false.** This was checked by an exact computation (`research/sevens/final/union.py`),
not by sampling and not in Lean.

- **Method.**
  - The checker enumerates every `k` at every scale. It finds the residues `k mod 2^(g+1)` with
    `2^g | n − Q(k)` by lifting one bit at a time.
  - It then intersects those residues with the `k`-interval allowed by each rule's window.
  - It agrees exactly with a naive loop over all `k` on 300 random `n` (`crosscheck.py`).
- **First counterexample:** `n₀ = B + 4 = 600034713267865034226469573`.
  - Only 8 `(k, g)` pairs pass the divisibility and window filters, and all 8 fail every rule.
  - `n₀` is still a sum of seven (`first_fail.py`): `k = 1532648394` with equal centres at the non-dyadic
    scale `H = 2756971`, and `M = 3901462726408` not exceptional.
- **Frequency:** 198 of 400 random `n ∈ (B, 1000B]` are uncovered by `U` over all `k`.
- **Reason:** for each dyadic `G`, only `O(1)` values of `k` meet both the divisibility and the window.
  The expected number of hits per `n` is therefore `O(1)`, so a positive fraction of `n` gets none. This matches
  the geometric inequality in `PHASE1.md`.

## 3. The first remaining universal obligation

Every failure of `U` examined so far is repaired by an equal-centre certificate at a **non-dyadic** scale.
The smallest statement that the data support, and that would close the theorem through `six_of_divisor` and
`seven_upto_B`, is:

> **EQ.** For every `n > B` there exist `k` and `H ≥ 1` with `H | r = n − Q(k)`,
> `H³ − H ≤ r ≤ 2H³ − H`, and `r/H − H² + 1` not of the form `4^a(8b + 7)`.

- **EQ is a divisor-in-window statement.** It asks for some value of the cubic `n − Q(k)` to have a divisor
  near its own cube root, with one excluded 2-adic class.
- **Why no current method proves it.** This is the obstruction named in REPORT8 and PHASE1.
  - Restricting `H` to selector-reachable `{2,3}`-smooth scales fails, as `SEL(U)` just showed.
  - Allowing all `H` needs either divisors of cubic-polynomial values in short windows, or Chebotarev-type
    control of the cubic field of `x³ − x − 6n`, whose discriminant is about `n²`.
  - The Burgess barrier blocks both unconditionally.
- **The fallback route** remains `seven_of_rows`, with `RowsLow` and `OddCap` stated explicitly in
  `lean/Proofs/Uniform/Rows.lean`.

## Files

- `lean/Proofs/Uniform/Regressions.lean`: Step 1 theorems and `six_equal_eight`.
- `research/sevens/final/regs.py`: numeric check of both regressions.
- `research/sevens/final/union.py`, `crosscheck.py`, `first_fail.py`: the `SEL(U)` refutation.
