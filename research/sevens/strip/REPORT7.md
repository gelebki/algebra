# Mixed centres, a locally complete window, and why no exception-free strip closes

**Outcome.**
- Stage 1 succeeded.
- Stage 2 did not close: no exception-free interval was found.
- Stage 3 was not reached.

So `∀ n, SumOfAtMost 3 7 n` remains open. Every theorem below compiles through `Proofs.lean` with axioms
[propext, Classical.choice, Quot.sound]. Nothing uses sorry, admit, native_decide or GRH.

## Stage 1: the (4,5,6) rule (succeeded; `Proofs/Uniform/Rule456.lean`)

The convention throughout is `Q(k) = tet k = (k³ − k)/6`.

- **`rep_456`**: let `m` be even with `M = 3m/2`, `M ≡ 0, 3 (mod 4)`, and `NotExc(5M)`. Then
  `m = 4x² + 5y² + 6z²`. The proof follows the planned route.
  - `G_rep` gives `M = a² + b² + 5c²`.
  - Mod 3: swap `a` and `b` so that `3 | b`, and choose the sign of `c` so that `a ≡ c`.
  - Mod 4: all three coordinates have the same parity.
  - Then `x = (a + 5c)/6`, `y = (a − c)/3`, `z = b/3`.
  - Corollaries: `rep_456_10` (`m ≡ 10 mod 16`), `rep_456_8` (`8 | m` and `NotExc(15m/2)`), and `safe64_rep`
    (`m mod 64 ∈ {10, 26, 42, 58, 16, 24, 40, 48, 56}`).
- **`six_rule_456`**: if `r + 5H = 135H³ + Hm` with `0 ≤ m ≤ 64H²`, then `r` is a sum of at most six, using
  `six_of_centres` with centres `(4H, 5H, 6H)`.
- **`regression_456_i20`**: `233405463502471701453` is a sum of seven. The data are `k = 3917530`,
  `m = 64602512927978`, `(x, y, z) = (774219, 3527176, 47)`. This integer is below `B`; the theorem only
  validates the mechanism.
- **`seven_456`** (uniform): let `D = 2^i` with `i ≥ 6`, and `189D³ ≤ n ≤ 199D³ − 5D`. Take `u < D` with
  `Q(2u) ≡ n (mod D)`.
  - All three targets `m_j` lie in `[0, 64D²]`.
  - Mod 64, `m_j ≡ m_0 + 43·j·(1 − 12u²)`.
  - If some `m_j mod 64` is safe, then `n` is a sum of seven.
  - `accept456_count` (kernel): 25 of the 64 classes of `m_0` for even `u`, 24 for odd `u`.
- **`block456`**:
  - Advancing `n` by `DP` with `P` odd keeps `u` and advances `m_0` by `P`.
  - So any 64 consecutive terms of such a progression contain exactly 25 (or 24) accepted terms. This holds
    even on a CRT class that defeats a fixed prime pool.
  - A complete block of 64 terms fits in the band iff `63DP ≤ 10D³ − 5D`, i.e. `63P ≤ 10D² − 5`.
- **REPORT6 correction**: a residue class modulo a fixed product `P` has positive density `1/P`. The set a pool
  defeats has positive density, about `10^−382`.

## Stage 2: no exception-free strip (failed); the first false implication

**Checker.** `strip/check2.py` and `strip/check3.py` are exact checkers on the original `n`. Every candidate
`k`, residual `r = n − Q(k)`, scale `H | r` and verdict refers to that same `n`. Only the proved sufficient
conditions of these rules are used: (1,1,1), (1,1,2), (1,2,2), (1,2,3), (1,1,5), (1,1,4), (1,5,6), (4,5,6), and
(2,2,5) with `m ≡ 7 mod 8`. Slot failures are labelled `div`, `low`/`high` (size cap) or `local`; a failed
search is never reported as an impossibility.

**Failure rates** (*computation*, random original `n`):

| Setting | Uncovered |
|---|---|
| `[189, 199]·D³`, dyadic slots `j ≤ 7`, scales `D·2^a` | 871 / 3000 |
| Best dyadic band, scan of `ν ∈ [1, 1200]` (best at `ν ≈ 813`) | ≈ 6.7% |
| Add `{2,3}`-smooth selectors (`exists_F_mod` lifted exactly, not via mod 64) and scales `2^a 3^c`, `[189, 199]` | 20 / 300 |
| Same, `[800, 830]` | 15 / 1500 |

**Local completeness** (`strip/complete.py`, `strip/complete3.py`). Normalize `r/H³` to one octave. The
positions where some proved rule accepts every 2-adic state of `r` are only:
- `[1.505, 1.622]`: this is the `(1,2,3)` window at `H`, combined with `(1,1,1)` at `2H`;
- `[1.7835, 1.7924]`.

Together these are 3.8% of the log-octave. Adding 3-adic partner scales does not enlarge them (3.3%).

The first window is proved with no residue hypothesis:
- **`six_window_123`** (`Window123.lean`): if `H = 2^h` with `h ≥ 1`, `H | r`, and
  `12H³ ≤ r + 2H ≤ 13H³`, then `r` is a sum of at most six.
- The key step is `notExc_shift`. If `3x` is exceptional, write `x = 4^e·w` with `w ≡ 5 (mod 8)`. Inside the
  window, `e ≤ h − 1`, so `x + 2H²` has odd part `≡ 5 (mod 8)` and is not exceptional.
- `rep_123` (`x² + 2y² + 3z²` whenever `NotExc(6m)`) comes from `rep_112` through
  `(x+2y)² + 2(x−y)² + (3z)² = 3(x² + 2y² + 3z²)`.

**Coverage of the complete window** (`strip/cover123.py`). Every selector slot at every dyadic scale was
checked. At every tested `ν`, a positive fraction of selector positions `t = u/D` never reaches the window; the
minimum is 9.1%, at `ν = 13`. Every `u < D` occurs, so these states are realizable, and a slot-based uniform
theorem cannot close the band from this window.

**First false implication.** The route needs: "at the selector slots, the proved local rules accept every
realizable state". This is false.
- Explicit integer: `n₀ = 995602543121835306865925527701`, which is greater than `B`, with `i = 30`.
  `fail_big.py` finds no candidate for it, over dyadic and `{2,3}`-smooth selectors, `j ≤ 11`, scales `2^a 3^c`,
  and every rule.
- `n₀` is still a sum of seven (`seven_gap_n0`), by an equal-centre certificate at the non-smooth scale
  `H = 13508199`. The failure is in the construction, not in seven-term representability.

**Not done.**
- The `(4,5,9)` / `(1,1,20)` rule was not formalized or tested.
- Its window `[306, 370]` has relative width 0.21. It adds one more partial rule. It does not enlarge the
  locally complete set unless a complementary partner with an overlapping window exists, and I did not find one.

## Stage 3: not reached

Stage 3 needs an exception-free strip, and none exists in this model.

## Final status

- **Strongest unconditional pointwise theorems.**
  - `seven_upto_B`: every `n ≤ 600034713267865034226469569`.
  - `seven_456`: every `n` in `[189D³, 199D³ − 5D]` whose `(u mod 8, m₀ mod 64)` is accepted. That is 25/64 or
    24/64 of the `m₀` classes, for every `i ≥ 6`.
  - `six_window_123`: the complete local window.
  - `broad99` / `narrow99`: the 99% density theorems.
- **First explicit family not covered.** Realizable selector states at positive-measure positions `t`. A
  concrete member is `n₀` above.
- **Single assertion that would allow assembly.** `SixBand` (`Proofs/Uniform/SixBand.lean`):
  `∀ a r, 26 ≤ a → 4 ∣ r → 935·8^a ≤ r → 2r ≤ 1873·8^a → SumOfAtMost 3 6 r`.
  `seven_of_sixBand` already proves `∀ n, SumOfAtMost 3 7 n` from it. A window-only variant (every `n > B`
  reaches `six_window_123`) would also suffice. Heuristically it is false for a positive proportion of `n`: the
  expected number of hits is `O(1)` and well below 1.
