# Six tetrahedral numbers: two reflected pairs at a dyadic centre plus two free indices

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[comp]**: exact, exhaustive computation, not formalized.
- **[proof]**: a short argument given here.
- **[paper]**: published, not checked here.

No all-n six-term theorem is claimed. The seven-term files are unchanged; this round only adds files.

**Construction (family F0).**

  `Q(h−s) + Q(h+s) + Q(h−t) + Q(h+t) + Q(a) + Q(b) = 4Q(h) + h(s² + t²) + Q(a) + Q(b)`

with `h = 2ᵉ`, `a, b ≥ 0`, `b` even and `|s|, |t| ≤ h`. The free indices `a, b` are not windowed.

For `h = 2ᵉ`, `u ↦ Q(2u) = (4u³ − u)/3` permutes `ℤ/h`. So for each `a` the admissible even `b` are exactly
`b = 2u + 2kh`, `k ≥ 0`, with `u` found by bit lifting. Every such `b` is tried. A candidate is accepted only if
`M = (n − 4Q(h) − Q(a) − Q(b))/h` equals `s² + t²` with **both** `s, t ≤ h`.

## 1. Checker and regression [comp] (`dy.c`, `band6.c`)

**Correctness of the lifting search.**
- `dy brute 0 20000` runs an exhaustive search over all `a`, all even `b` and all admissible dyadic `h`, with no
  lifting, and compares it with the lifting search: **0 mismatches**.
- With `ODD=1` (all `b`): also 0 mismatches.
- A residue error aborts the search (`lift error`). Every printed witness is re-evaluated exactly (`CHECKFAIL`
  would flag a bad one; none occurred).

**Balanced six-term regression.**
- `band6.c` uses the band `[6Q(H+1), 6Q(H+2) − 1]`, offsets `|zᵢ| ≤ ⌈2√h⌉`, and centres `(H,0), (H±1,0), (H,±1)`.
- It reproduces **96 misses at H = 128 and 56 at H = 384**.
- **F0 covers all 152** of them. Exact witnesses are in `reg6_H128_witnesses.txt` and `reg6_H384_witnesses.txt`.
  For example, at H = 128 the first miss is
  `2148812 = 4Q(128) + 128(50² + 58²) + Q(9) + Q(8)`, with indices 78, 178, 70, 186, 9, 8.

**Misses of F0.** The search uses all dyadic `h` with `4Q(h) ≤ n`.
- `0 ≤ n ≤ 2·10⁶`: **41 misses** (`f0_misses.txt`).
  - The first is **194**.
  - Then 243, 254, 266, 271, 282, 317, 319, 339, 351, 522, …
  - The last are 20128, 21532, 21852 and **171192**.
- `2·10⁶ < n ≤ 1.002·10⁹`: **0 misses** (exhaustive, four chunks; `f0_scan_2e6_1e9.txt`).
- Further windows with 0 misses:
  - `[B − 10⁵, B + 4·10⁵]` with `B = 15 059 275 044 026` (the Lean `six_upto` bound);
  - ±2·10⁵ around every boundary `2h³ − h`, `e = 8, …, 12` (§2).
- Sample witnesses above B (exact; the program re-evaluates each one):
  - `n = 15059275044027`: `h = 16384`, `a = 0`, `b = 32950`, `(s, t) = (11143, 15878)`.
  - `n = 10¹⁵`: `h = 65536`, `a = 9`, `b = 152272`, `(s, t) = (233, 58450)`.
  - `n = 4·10¹⁸`: `h = 2²⁰`, `a = 16`, `b = 2097136`, `(s, t) = (776205, 1006585)`.

## 2. Failure modes and scale intervals [Lean + comp]

**Room at a fixed scale [proof].** Write `ν = n/h³`. Since `4Q(h) ≈ (2/3)h³` and `hM ∈ [0, 2h³]`, there is room
exactly when `Q(a) + Q(b) ∈ [(ν − 8/3)h³, (ν − 2/3)h³]`, so `ν > 2/3` is necessary. The number of admissible
`(a, b)` is about `(h/2)·Area{α, β ≥ 0 : 6ν − 16 ≤ α³ + β³ ≤ 6ν − 4}`. That is `Θ(h)` for `ν ≥ 1`, and it tends
to 0 as `ν ↓ 2/3`.

**`room` [Lean]** (`lean/Proofs/SixDyadic.lean`). For `h = 2ᵉ`, `e ≥ 5`, and `2h³ − h ≤ n ≤ 16h³`, there exist:
- `a ≥ 0`;
- an even `b` with `0 ≤ b < 2h`;
- `0 ≤ M ≤ 2h²` with `n = 4Q(h) + hM + Q(a) + Q(b)`.

The proof:
- `a` is the least index with `n − 4Q(h) − Q(2h) < Q(a + 1)`. Then `a ≤ 5h`, and the gap `a(a+1)/2` fits inside
  the window of length `(2h³ + h)/3`.
- `b = 2u` comes from `dyadic_lift`.
- `Q_mono_nonneg` and `Q_nonneg_of_nonneg` give `0 ≤ M ≤ 2h²`, which needs `h ≥ 19`.

**`dyadic_candidate` [Lean].** For every `n ≥ 65504` such a candidate exists at some dyadic `h ≥ 32`. The windows
`[2h³ − h, 16h³]` for `h` and `2h` overlap, because `2(2h)³ − 2h ≤ 16h³`. So **the factor 8 between dyadic scales
leaves no gap** for the divisibility and size conditions. The only unproved condition is the two-square box test.

**Endpoint loss [comp].**
- Restricted to the *top* admissible scale (`MODE=top`), F0 misses 17 659, 44 332, 83 006, 120 749 and 149 800
  targets in `[4Q(h), 4Q(h) + 2·10⁵]` for `e = 8, …, 12`.
- At `h = 256`, all but 2 of these lie in `ν − 2/3 < 0.05`.
- Restricted to the *room* scale of `dyadic_candidate` (`MODE=room`), there are **0 misses** in ±2·10⁵ around each
  boundary `2h³ − h`, `e = 8, …, 12`.
- So the endpoint loss is real but is absorbed by the next scale down, where `ν ≈ 16/3`.

**Quotient counts at the room scale [comp]** (`dy diag`; columns are distinct `M ∈ [0, 2h²]` / sums of two squares
/ in the box):

| h | ν = 2 | ν = 4 | ν = 8 | ν = 15.9 |
| --- | --- | --- | --- | --- |
| 2⁸ | 340 / 77 / 72 | 285 / 66 / 50 | 202 / 40 / 23 | 164 / 36 / 28 |
| 2¹⁰ | 1348 / 323 / 273 | 1148 / 261 / 172 | 815 / 175 / 114 | 617 / 151 / 112 |
| 2¹² | 5439 / 1019 / 874 | 4568 / 828 / 574 | 3229 / 688 / 486 | 2521 / 491 / 339 |

- The distinct quotients number about `1.3h` at `ν = 2`, falling to about `0.6h` at `ν = 16`.
- About 20% of them are sums of two squares.
- The box costs little near `ν = 2` and up to about a third near `ν = 8`, because quotients above `h²` must use
  `s, t ≤ h`.

**At the small misses** (`dy diag`), every scale has only a few quotients in range. For example at `n = 171192`
there are 3, 8 and 27 at `h = 8, 16, 32`, with 0, 1 and 2 sums of two squares, and none of them is in the box. At
these sizes the expected number of successes is about 1.

## 3. Toward a theorem: what is proved, and the exact obstruction to a progression argument

**Proved [Lean].**
- `six_of_dyadic` (soundness, any `h`).
- `Q_two_mul_sub`: `3(Q(2u) − Q(2v)) = (u − v)(4(u² + uv + v²) − 1)`.
- `dyadic_lift`: bit lifting; the valuation argument is in the proof.
- `room`, `dyadic_candidate`.
- `six_all_of_dyadic`: if every `n > B` has a bounded dyadic two-square witness, then `∀ n, SumOfAtMost 3 6 n`.
  The range `n ≤ B` comes from Lean's `six_upto`.

**Exact obstruction to choosing `a` along a progression [Lean + proof].**
- **`Q_shift_two_h`, `dyadic_dvd_shift`:** `3(Q(a + 2hk) − Q(a)) = hk(3a² + 6ahk + 4h²k² − 1)`. So for `h = 2ᵉ` the
  lifted class of `b` depends only on `a mod 2h`. Along a progression `a + 2hk` with `b` fixed, the quotient is a
  cubic polynomial in `k`. This is the only algebraic family the lift gives.
- **`Q_step_two_h`:** `3(Q(a + 2h) − Q(a)) ≥ h(4h² − 1)`, so consecutive quotients along a class differ by at least
  `(4h² − 1)/3 > h²`. **Each lift class therefore contributes at most 2 quotients to `[0, 2h²]`**, and the same
  holds in `b`.
- The `Θ(h)` candidates thus come from `Θ(h)` different classes `a mod 2h`, each with its own 2-adic root `u`. No
  polynomial or norm-form family of growing length survives inside the admissible window. A sieve lower bound for
  two-square values of a polynomial has nothing to act on.

**Exact identities, tried.**
- Pairing the free indices (`a + b = 2c`) gives `2Q(c) + ce²` and the ternary condition
  `n − 4Q(h) − 2Q(c) = ce² + h(s² + t²)`.
- With `c ≡ 0 (mod h)` it becomes three squares times `h`, but then `h ∣ n − 4Q(h) − 2Q(c)` is a fixed residue
  condition. That is REPORT12's divisor obstruction.
- With `c ≢ 0`, the lift is lost.
- The unpaired `b` is exactly what buys divisibility, and it is also what destroys the algebraic structure of `M`.

**Relaxations, one at a time** (`relax.py` on the 41 misses up to 2·10⁶):

| change | misses left | what it fixes | arithmetic cost |
| --- | --- | --- | --- |
| odd `b` allowed | 29 | candidates with `R ≡ 0 (mod 4)` | `Q(2u+1) = 4P(u)` (`P` square pyramidal). `P` is surjective mod `2ᵏ` [comp, `k ≤ 10`], so odd `b` reach exactly `R ≡ 0 (mod 4)`, via two lift classes mod `h`. Controlled, but for only 1/4 of the `a`. |
| any centre `h ≥ 1` | 0 | all 41 | no permutation lift unless `h = 2ⁱ3ʲ` (cf. `Uniform/SixScales.lean`); divisibility becomes a search |
| centres `(h, 2h)` | 0 | all 41 | `n = 2Q(h) + 2Q(2h) + h(s² + 2t²) + Q(a) + Q(b)`, with `|s| ≤ h`, `|t| ≤ 2h`, `M ≤ 9h²`. Same modulus `h`, so the lift is intact. The form is `s² + 2t²`, also a norm form (from ℤ[√−2], class number 1); the box is rectangular. |
| centres `(h, 3h)` | 0 | all 41 | form `s² + 3t²`, `M ≤ 28h²`; the lift is intact |

For distinct centres `(h₁, h₂)` the general weighted binary form is `h₁s² + h₂t²`. Divisibility by a common
modulus survives only when `h₁ ∣ h₂`, which is why `c·h` is the natural relaxation.

## 4. Status of the finite range and "full bands"

**Finite ranges.**
- **Lean [Lean]:** `six_upto` gives `n ≤ 15 059 275 044 026` (`SevenRange.lean`).
- **Chou–Deng [paper]** (Math. Comp. 66, 1997): every `343867 < n < 4·10¹⁰` is a sum of at most 4. This is
  published computation, not checked in Lean, and it is much smaller than Lean's `six_upto` range anyway.
- **F0 [comp]:** exhaustive on `(171192, 10⁹]`, plus the windows in §1. That is evidence, not a proof beyond `B`.

**Full bands: no.** All n would follow from the single unproved statement:

> every `n > B` has, at some dyadic `h`, a candidate quotient `M` from `dyadic_candidate` that is `s² + t²` with
> `s, t ≤ h`.

By `six_all_of_dyadic`, that statement together with Lean's `six_upto` gives `∀ n, SumOfAtMost 3 6 n`. The
obstruction above shows that a progression-based proof of it cannot work inside F0.

## Files

- `research/sixes/`:
  - `dy.c`: the checker, with modes `band`, `range`, `list`, `diag`, `brute` and env `MODE`, `SCALES`, `ODD`, `WIT`.
  - `band6.c`: the balanced six-term regression.
  - `relax.py`.
  - `f0_misses.txt`, `relax_out.txt`.
  - `reg6_H128.txt`, `reg6_H384.txt` and their `_witnesses.txt`.
- `lean/Proofs/SixDyadic.lean`, imported in `Proofs.lean`.
