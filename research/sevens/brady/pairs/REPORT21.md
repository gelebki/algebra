# Benchmark #5: one represented candidate per target? Candidate relation, pair diagnostics, audit

Labels:
- **[Lean]**: kernel-checked; standard axioms only; no `sorry`, `admit` or `native_decide`.
- **[comp]**: exact computation.
- **[paper]**: published, not re-verified.
- **[unverified]**: a lead whose statement could not be read.

Benchmark #5 is **not closed**, and #6 is not claimed.

## 1. The candidate relation [Lean] (`lean/Proofs/BradyCandidates.lean`)

Set `C = 765219T³ − 91T`, `T·m₀ = n − C − Q(6a)`, `uⱼ = 6(a + 5Tj)`, `T·mⱼ = n − C − Q(uⱼ)`.

- **`candidate_relation`:** `mⱼ = m₀ + 5j − 540a²j − 2700aTj² − 4500T²j³`. This follows from `Q(6t) = 36t³ − t`.
- **`candidate_mod4`, `candidate_mod5`:** `mⱼ ≡ m₀ + j (mod 4)` and `mⱼ ≡ m₀ (mod 5)`. Hence exactly one of
  `m₀, …, m₃` is `2 (mod 4)` and exactly one is `3 (mod 4)`.
- **Size.** `uⱼ < 6(5T + 15T) = 120T`, the budget of REPORT20. So for `n ∈ [1054000T³, 1336000T³]` every member
  satisfies `781T² < mⱼ < 571787T²`.
- **Exact interval and failure set** (`intervals.py`). For fixed `(T, a)`,

  `m₀ ∈ I(T,a) = [⌈(1054000T³ − C − Q(6a))/T⌉, ⌊(1336000T³ − C − Q(6a))/T⌋]`, with `m₀ ≡ ±2 (mod 5)`.

  With `dⱼ = mⱼ − m₀` and `c = m₀ mod 4`, the pair `(m_{(2−c) mod 4}, m_{(3−c) mod 4})` fails exactly when
  `m₀ ∈ (E − d_{(2−c) mod 4}) ∩ (E − d_{(3−c) mod 4})`, where `E` is the eligible exceptional set.
- **Several `a` per target.** Every admissible `a = a₀ + kT` (`k ≤ 4`, `m₀ ≡ ±2 (mod 5)`) and every scale `T` in the
  window gives a further pair. A target fails only if all of them do.
- **At the join** (`T ≈ e^{30.39…30.45}`): `log m₀ ∈ [73.35, 74.15]`, and the members span `log m ∈ [67.45, 74.15]`.

## 2. The intersection [comp]

**Exceptional set** (`exceptions.c`, `exc_1e9.txt`; exact bitmap of all values of `F` up to `10⁹`).
- There are **375 641** eligible exceptions (`m ≡ 2, 3 (mod 4)`, `m ≡ 2, 3 (mod 5)`, ordinary representation).
- The largest is **689 469 562**, Brady's Remark 3 value. No eligible exception lies in `(689469562, 10⁹]`.
- These are not local obstructions. The binary forms at 3, 7, 11, 13 and 83 are isotropic (Lemma 4's
  conditions), `F` is unimodular at 5, and `F ≡ 3(x² + y² + z²) (mod 8)` is locally fine on `2, 3 (mod 4)`.

**Structure.** The shifts `dⱼ` are polynomials in `(a, T)` with no relation to the arithmetic of `F`. I found no
identity, no relation between representation counts, and no provable restriction on simultaneous exceptions. A
pointwise claim needs knowledge of `E` itself at the relevant size.

**Negative control** (`control.py`, `control.txt`).
- `689469562` is confirmed non-represented.
- It is a member of **3786** valid pairs (`T ∈ [36, 939]`, all admissible `a`, `j`).
- In **all 3786** the partner is represented, with explicit `(x, y, z)` listed.
- What this rules out: that this one exception defeats any `n` through any of those pairs. Nothing more.

**Simultaneous exceptions** (`pairs2.c`, `pairs2_1e9.txt`).
- 81 642 967 valid pair data contain an eligible exception `≤ 10⁹`.
- 2 731 270 are doubly exceptional; the largest exception involved is 408 628 898.
- All 3 185 635 partners above `10⁹` were tested directly, and all are represented.
- 1 324 888 distinct `n` have a doubly exceptional pair; the largest is 117 126 077 674.
- **278 719** of them have **every** admissible pair (all scales and all admissible `a`) doubly exceptional. The
  largest is **`n = 116 632 495 778`**.

**What this proves** [comp, exact]. If `n` has a valid pair with a member `≤ 10⁹`, then either some valid pair of
`n` has a represented member, or `n` is one of 278 719 values `≤ 116 632 495 778`. Those values lie inside Lean's
`seven_upto` range, so they are no threat to seven. It says **nothing** about the join, where all members have
`log m ≥ 67.4`.

## 3. Audit of alternatives to the walk bound

**Brady's machinery at the target scale** (`lemma9_audit.py`).
- At `log m = 67.4026`: `(747747m)^{1/26510} = 1.0031 < 8√3/3 = 4.6188`, so **Lemma 9's condition fails**. The same
  holds at `log m = 74.16` (`1.0033`).
- The smallest repaired `τ` is `0.0189` (at `67.40`) or `0.0175` (at `74.16`). Then `s ∈ [27, 54]`, and
  **`⌊s/11422⌋ = 0`**: Lemma 8 bounds non-tourists by `1625472·5ˢ`, which is `1.35·10⁶` times the total `(6/5)5ˢ`.
  The bound is vacuous, so the walk route gives nothing here.

**Unconditional explicit theorems.** None found for this form, or for general ternary forms.
- Explicit results (Ono–Soundararajan, Rouse) assume GRH.
- Unconditional results (Duke–Schulze-Pillot, and the Siegel class-number bound) are ineffective. Rouse states there
  is no general algorithm to determine the integers represented by a positive ternary form.
- Lemke Oliver (Bull. LMS 46 (2014)) **[unverified]**: a search summary attributes to him a dichotomy, "a large
  locally represented non-represented integer forces a Siegel zero". Combined with our different-squarefree-part
  pairs, that would be the right shape. The paper's host is not reachable from this session and no arXiv copy was
  found; other papers cite it for GRH-conditional results. Its hypotheses and constants (primitivity, spinor
  classes, size conditions) are unaudited.

**Comparison with a form that has an effective criterion [proof].** A sublattice `c·G ⊆ F` with `G` primitive only
represents multiples of `c`, and `c·min G ≥ min F = 83`. For `G` among the Legendre-type rows (minimum ≤ 4), this
forces `c ≥ 21`. Each target has at most 20 candidates per scale (5 values of `a`, 4 values of `j`), and shifting
`n` within its class moves all candidates of a scale together. So some reachable `n` has no candidate divisible by
`c`: a pigeonhole obstruction to a uniform comparison.

## 4. The remaining statement

Benchmark #5 at the join needs exactly this:

> For every target `n ≥ 4962545917459763548345479408217967022324565755 + 1`, some admissible pair `(T, a)` has a
> member `m ∈ {m_{(2−c)}, m_{(3−c)}}`, with `log m ∈ [67.40, 74.16]`, represented by `83x² + 91y² + 99z²`.

Equivalently, for each `(T, a)` and `c`: `I(T,a) ∩ (E − d_{(2−c)}) ∩ (E − d_{(3−c)}) ∩ {m₀ ≡ c (mod 4)} = ∅` for at
least one admissible `(T, a)` per target.

- **Best verified:** no eligible exception in `(689469562, 10⁹]` [comp]. Brady's Theorem 4 covers `m, m′ > e^{6.6·10⁶}`
  [paper].
- **Not available:** any theorem for `log m ∈ [67.40, 74.16]`. Lemma 9 fails and Lemma 8 is vacuous there, and no
  unconditional explicit ternary theorem is known.
- So **#6 is not done**.

## Files

- `research/sevens/brady/pairs/`:
  - `exceptions.c` (`exc_1e9.txt`);
  - `control.py` (`control.txt`);
  - `pairs.c`, `pairs2.c` (`pairs2_1e9.txt`);
  - `lemma9_audit.py`, `intervals.py`.
- `lean/Proofs/BradyCandidates.lean`, imported in `Proofs.lean`.
