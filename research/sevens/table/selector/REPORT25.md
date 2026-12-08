# The one-row selector: the misses do not stop

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[proof]**: argued here.
- **[exact]**: exact integer computation, re-checked by `verify.py`.
- **[paper]**: published, not re-checked here.

Frozen structure: three pair centres all equal to `g`, one even singleton, `g = 2ᵘ·3ᵃ`, `4 ≤ u ≤ k`,
`h/32 ≤ g ≤ 2h`, `h = 2ᵏ`, `h³ ≤ n < 8h³`. No other forms, primes or boxes are used.

## 0. Decision

- **No bound on consecutive misses fits within the available exponents.**
  - For **every** `k = 50, 51, …, 300` there is an explicit `n` with `h³ ≤ n < 8h³` and **no passing shot at
    any allowed `(a, u)` and any branch**: the miss spans the **entire allowed range**, `a = 0, …, a_max(k)`
    (`a_max = 29` at `k = 50`, `187` at `k = 300`).
  - These are exact, each re-verified from scratch [exact]. For `k ≥ 51` every such `n` exceeds
    `4962545917459763548345479408217967022324565755`.
- **Consequence for benchmark #5.** The one-row selector cannot be the engine of a tail theorem whose cutoff
  overlaps the published endpoint. A single miss above the endpoint (for example at `k = 60`) already rules that
  out. Benchmark #5 is **not done**, and no cutoff is claimed (paper or Lean).
- **What forces it.** The binding constraint is not the quotient's 2-adic obstruction. It is the
  **window-to-step ratio**.
  - Almost every miss is "no root in window": 503 of 504 shots at `k = 50`, 1,022 of 1,026 at `k = 96`.
  - With equal centres the quotient window is `g²`. Integrality puts the singleton on progressions of step `6g`.
  - The expected number of in-window roots per scale is `g²/r² ≤ 0.33`, and about 0.4 per level (§5).
  - A replacement construction must remove the equal-centre restriction on the window: it needs a quotient window
    of about `9–45·g²` at the best scale (§5).
- **Open for `k > 300`** (§4): the escape lemma. It is not needed for the benchmark decision.

## 1. The exact selector [proof + exact] (`selector.py`)

`n = Q(r) + Σⱼ [Q(g + xⱼ) + Q(g − xⱼ)] = Q(r) + (g³ − g) + g·M`, with `M = x₁² + x₂² + x₃²`.

- **Integrality.** Since `g ∣ g³ − g`, integrality is exactly `Q(r) ≡ n (mod g)`.
  - **Even branch:** `v ↦ Q(2v)` is a bijection mod `2ᵘ`, so `r ≡ 2v (mod 2^{u+1})` is unique (bit lifting).
  - **Ternary branches** (`a ≥ 1`): `2Q(3w + s) = 9w³ + 9sw² + (3s² − 1)w` for `s ∈ {−1, 0, 1}`. The difference
    quotient `9(w² + ww′ + w′²) + 9s(w + w′) + (3s² − 1)` is a unit mod 3, so each `s` gives a unique `w mod 3ᵃ`,
    i.e. `r mod 3^{a+1}`.
  - **CRT:** three progressions of step `6g` (one of step `2g` when `a = 0`).
- **Box.** `|xⱼ| ≤ g ⇐ 0 ≤ M ≤ g²`, i.e. `n − 2g³ + g ≤ Q(r) ≤ n − g³ + g`.
- **At most one root per progression [Lean `window_unique`, `window_unique'`].**
  `Q(r + 2g) − Q(r) = g(3r² + 6rg + 4g² − 1)/3 > g³` for `r ≥ 0`, `g ≥ 2`. This is also asserted at run time.
- **Pass:** `M` is a sum of three squares (Legendre [paper]). This includes `M = 0`; the criterion is exactly
  `M ≠ 4ᵉ(8b + 7)` at every valuation.

## 2. Regressions [exact] (`regress.py`, `regress.txt`)

- **`k = 60` (REPORT24 target).** It passes at `(a, i) = (4, 7)`, branch `s = +1`, with `r = 2154810345290319724`
  and `M = 18054736377207043452222752372861880`. All 60 shots at `a ≤ 3`, and the other 17 at `a = 4`, are
  "no root in window".
- **`k = 96`.** The given `r₀` is the even root. Levels `a = 0, …, 22` all miss:
  - 399 shots are "no root in window";
  - three are "root in window, M forbidden":
    - `a = 8`, `i = 13`, `s = 0`: `M ≡ 7 (mod 8)`;
    - `a = 20`, `i = 32`, `s = −1`: `M = 4·(8b + 7)`;
    - `a = 22`, `i = 35`, `s = 0`: `M ≡ 7 (mod 8)`.
- **First success at `k = 96`:** `a = 23`, `i = 37`, `s = +1`, with
  `r = 141483853963047083248573073260` and `M = 729383203293076820911785629121677258843625908502607312402`
  (`M ≡ 2 (mod 8)`).
- **What changed at the first successful level.** Nothing in the mechanism. The transition (§3) placed the single
  parent member that lies in the `i = 37` window into the child class selected by `n`'s ternary digit at position
  `23`, and that member's `m = (r − R₂)/2^{u+1}` lands outside the forbidden 2-adic classes (T5).

## 3. The exact transition [proof + Lean + exact] (`transition.py`, `transition.txt`)

Fix an octave `2ᵉh ≤ g < 2^{e+1}h`.

- **(T1)** The next scale in the same octave is `g′ = 2^{u−j}·3^{a+1}` with `j ∈ {1, 2}` (`j = 1` iff
  `3g/2 < 2^{e+1}h`). So `L′ = 6g′ = 3L/2ʲ`.
- **(T2)** For each branch `s`, the CRT roots satisfy `c′ ≡ c (mod L/2ʲ)`, so `c′ = c + b·L/2ʲ (mod 3L/2ʲ)` with
  `b ∈ {0, 1, 2}`.
  - The 2-adic part is a reduction.
  - The ternary part is a lift, unique by the unit difference quotient.
- **(T3)** `b ≡ ((ρ′_s − c)/3^{a+1})·2^{−(u−j+1)} (mod 3)`: the next ternary digit of the branch root, relative to
  `c`.
- **(T4)** The three branch roots are tied: `ρ₋₁ + ρ₀ + ρ₁ ≡ 0 (mod 3^{a+1})` [Lean `ternary_tie`: no `x²` term
  in `x³ − x − 6m`].
  - Shifting `ρ₀` by `d·3ᵃ` shifts `ρ±₁` by `−d·3ᵃ/2 ≡ d·3ᵃ (mod 3^{a+1})`.
  - So **one ternary digit `d` of `n` moves all three branches at once**.
- **Interval update.** The window `W(g′)` (Q-width `g′³`) contains at most one point of the parent progression of
  step `L/2ʲ = 2g′` (`window_unique`). That point lies in exactly one child class.
  - Hence each (octave, branch) pair forbids at most one value of `d`, and only if its parent point is in the
    window.
  - Level `a + 1` is forced to pass only if three such events select all three digits and each has an allowed `M`.
- **(T5) Quotient update.** For an in-window root `r`, with `R₂` the 2-adic even root to precision `2^{2k+20}` and
  `m = (r − R₂)/2^{u+1}`:

  `M ≡ 1 + m·(1 − 3R₂²)·3^{−a−1} (mod 2^{u−1})`.

  This follows from `Q(R₂ + y) − Q(R₂) = y(3R₂² − 1)/6 + y²(3R₂ + y)/6`. So the 2-adic obstruction is an affine
  condition, with odd slope, on the bits of `r − R₂` above `u + 1`. It hits a `1/6` share of residue classes; the
  window, not this condition, decides most levels.
- **[exact] checks:** T1–T5 hold with 0 violations on both regressions and on 4,000 full-band targets at
  `k = 50`, `ν ∈ [1, 8)`, 2,460 with `4 ∣ n` and 1,540 with `4 ∤ n`. No over-approximation is used anywhere:
  every miss below is checked on the actual integer.

## 4. Complete misses for every `k ∈ [50, 300]` [exact] (`construct.py`, `allk.py`, `allk_misses_*.txt`)

**Construction.** Fix `ν = 27/20` and an even 2-adic root `R₂`.
- Choose the ternary digits of `ρ₀` depth-first, one per level, keeping each level a miss.
- `n` is rebuilt by CRT at each step (`n ≡ Q(R₂) mod 2^{k+1}`, `n ≡ Q(ρ₀) mod 3ᵃ`) and centred at `νh³`.
- The search is only a generator: **every final `n` is re-verified from scratch** by `selector.select`, over all
  levels, all `u`, all branches.

**Result.**
- For every `k = 50, …, 300` (251 values) a complete miss was found within the 50 allowed random `R₂` choices. Each
  is recorded as `(k, n)`.
- Explicit examples:
  - `k = 50` (`a ≤ 29`): `n = 1926784385153045810372260523540082718757303235`, below the endpoint.
  - `k = 60` (`a ≤ 35`): `n = 2068868980168949958769792823274330862202023594756092867`.
  - `k = 96` (`a ≤ 58`): `n = 671386369153211966909766034997620001852749100338560185067233597679545437970493739225723`.
- **The misses cover the entire allowed range**, not just a fixed cap on `a`.
- **Descriptive band statistics** (`bandstats.txt`, `k = 50`, 3,000 random targets): 0 complete misses and 20
  with first pass at `a ≥ 12`. About 0.4 in-window roots per level; with miss probability about 0.67 per level
  over 30 levels, complete misses are expected at density about `10⁻⁵`. So they are rare per target but present
  in every band.

**Precise open lemma for `k > 300`. (Escape lemma E(k).)** There exist `ν ∈ [1, 8)`, an even `R₂ mod 2^{k+2}` and
`ρ ∈ 3ℤ₃` such that for every `a ≤ a_max(k)` the forbidden set `D_a ⊊ {0, 1, 2}`.
- Here `D_a` is the set of digits `d` for which some (octave, branch) has its unique parent point in the window, in
  child class `d`, with `M` a sum of three squares.
- E(k) holds for `50 ≤ k ≤ 300` by construction. A proof for all `k` needs a lower bound on surviving digit paths:
  a second-moment or branching estimate on `|D_a| ≤ 2` along some path.
- **It is not needed for the decision**: a tail with cutoff overlapping the endpoint is already excluded by any
  single miss above it.

## 5. The constraint a replacement must remove [proof + exact] (`windows.py`, `windows.txt`)

For a row whose three centres all equal `g`, the Q-window has width `m³g³` (`m = 1` here). In `r` it has length
`w ≈ 2m³g³/r²` with `r ≈ (6(n − 1.5g³))^{1/3}`. Integrality gives three progressions of step `6g`.

- **Expected in-window roots per scale:** `E = m³g²/r²`. At `ν = 1.35`, `E = 0.0002, 0.004, 0.016, 0.069, 0.21`
  for `g/h = 1/32, 1/8, 1/4, 1/2, 3/4`.
- **A guaranteed member of every branch needs** `w ≥ 6g`, i.e. `m³ ≥ 3r²/g²`. That is about 9–14 at `g/h = 3/4`,
  44 at `1/2`, 191 at `1/4`.
- **So the equal-centre one-row template is short by a factor of 9–45 in window width at its best scale.** Any
  replacement construction must change exactly this: a quotient window of at least about `3r²/g²` times `g²` with a
  proved representation criterion. With large coefficients this falls in the Brady-type, non-regular regime (parked).
  Alternatively, the integrality step `6g` must be shortened, which a single common scale `g` cannot do.

## 6. Status ledger

| kind | statement |
| --- | --- |
| **Lean (new)** | `window_unique`, `window_unique'`, `Q_mono`, `ternary_tie` (`lean/Proofs/Selector.lean`). Kept: `ScaleObstruction`, `OddLift`. |
| **paper** | Legendre's three-square theorem (sufficiency; necessity is elementary). Doyle et al., Table 1, row 89, for (3,4,4) (REPORT22/23 only; not used here). |
| **exact** | regressions (§2); T1–T5 audit (§3); complete misses for every `k ∈ [50, 300]` (§4); window table (§5). |
| **certificates kept** | REPORT23 closure (16/16 root classes; 480/480 residual classes); REPORT24 fast suite. |
| **open** | escape lemma E(k) for `k > 300`; any tail theorem. |

**Appendix: tower (superseded mid-run).** The 3-adic tower request was replaced by this one.
- `../tower/cutoff.py` proves the geometric cutoff exactly: `a ≥ 8` is impossible at `i ≤ 12`; minimal `i` is 8,
  10, 11 for `a = 5, 6, 7`; and only 1 and 4 rows are allowed at `(a, i) = (7, 11)` and `(7, 12)`.
- `../tower/tower.py` (3-adic digit tree with exact 2-adic verdicts) reproduces `216/729 = 8/27` at `a ≤ 4` with
  0 undecided. On the way it fixed REPORT24's `e3.py` handling of (3,4,4) and REPORT18-extension shots, whose
  3-adic part was not checked when `B₃ = 0`. The count is unchanged.
- The run for `a ≥ 5` was stopped and is not reported.

## Files

- `lean/Proofs/Selector.lean`.
- `research/sevens/table/selector/`:
  - **`verify.py`**: deterministic; `--full` re-verifies all 251 misses and the 4,000-target audit;
  - `selector.py`, `regress.py`, `transition.py`, `construct.py`, `allk.py`, `bandstats.py`, `windows.py`;
  - outputs.
- `research/sevens/table/tower/`: `cutoff.py`, `tower.py` (appendix).
