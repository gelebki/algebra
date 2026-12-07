# Distribution of the lifted quotients modulo 7: resonance, the line law, and what is provable

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[proof]**: an argument given here, not formalized.
- **[comp]**: exact computation.

Starting point: REPORT15 at `450c985`. The raw scan was not extended. No all-n result is claimed.

**Notation.** `h = 2ᵏ`, `F(x) = Q(2x) = (4x³ − x)/3`, `c = n − 4Q(h)`.
- **Even–even branch:** `a = 2x`, `b = 2y` with `F(x) + F(y) ≡ c (mod h)`.
- **Odd–even branch:** `a` odd, `b = 2y`.
- **Quotient:** `M = (c − Q(a) − Q(b))/h`, restricted to `0 < M ≤ h²`.
- **Counting:** "pairs" means ordered `(a, b)` with multiplicity; "distinct" means distinct `M`. On the even–even
  branch `(x, y)` and `(y, x)` give the same `M`, so distinct = pairs/2 exactly in every case below.

## 1. Resonance: structure, exact law, and the counterexample to the curve-count law

**`three_mul_F_add`, `resonance_forcing`, `even_pair_line`, `resonant_quotient` [Lean]** (`lean/Proofs/Resonance.lean`).
- `3(F(x) + F(y)) = (x + y)(4(x² − xy + y²) − 1)`, and the second factor is odd.
- Consequently `2ᵏ ∣ F(x) + F(y) − c` and `2ʲ ∣ c` (with `j ≤ k`) force `2ʲ ∣ x + y`. When `v₂(c) < k`, the
  valuation is exact: `v₂(x + y) = v₂(c)`.
- With `σ = x + y` and `d = x − y`: `F(x) + F(y) = 2Q(σ) + σd²`. Every even–even candidate therefore lies on a
  line `σ`, and on that line `hM = c − 2Q(σ) − σd²` is a quadratic in `d`.
- **At resonance** (`h ∣ c`), `σ = ℓh` and `M = K_ℓ − ℓd²` with `K_ℓ = (c − 2Q(ℓh))/h`. Since `c ≤ 16h³`, the
  size budget allows only `ℓ ∈ {1, 2, 3}`. With `d = 2w` this is `M = K_ℓ − 4ℓw²`.

**Strata are a property of `n` [proof].** `4Q(2ᵏ) = 2^{k+1}(4ᵏ − 1)/3` has valuation `k + 1`. So
`v₂(c) = v₂(n)` at every scale `k > v₂(n)`, and every scale `k < v₂(n)` is resonant.
- Odd `n` (half of all targets) has `v = 0` at every dyadic scale.
- `n` divisible by `2^{k+1}` is resonant at scale `2ᵏ`.

**True residue law at resonance [proof].** On line `ℓ`, `w` runs over the interval(s) given by
`4ℓw² ∈ [K_ℓ − h², K_ℓ)`. Hence

  `#{M ≡ r mod 7} = (points on the line)·#{w mod 7 : K_ℓ − 4ℓw² ≡ r}/7 + O(1)`.

Since `7 ∤ 4ℓ`, the values `K_ℓ − 4ℓ·(squares)` cover exactly 4 classes mod 7. **On a single line, 3 classes are
empty.** The curve-count law of REPORT15 is positive on every class: `#{(u, w) mod 7 : Q(u) + Q(w) = c} ≥ 3` for
every `c` [comp]. So **the curve-count law is false for every resonant target with one admissible line**, by
`Θ(N)` in at least 3 classes. That gives a parametric family of counterexamples: `n = 4Q(2ᵏ) + 2ᵏm` with `K_ℓ`
in the window of a single `ℓ`.

**Regression [comp]** (`branch.c`; files `res_e*_nu*.txt`). `n = 4Q(h) + h·⌊(ν − 2/3)h²⌋`:

| h | ν | lines | EE pairs | empty classes (CC prediction) | max\|EE − LINE\| |
| --- | --- | --- | --- | --- | --- |
| 2¹⁰ | 1.5 | 2 | 726 | r = 4 (44), 6 (104) | 1.1 |
| 2¹⁰ | 4.0 | 1 | 591 | r = 0 (36), 4 (97), 5 (36) | 1.1 |
| 2¹⁰ | 10.2 | 2 | 575 | r = 2 (94), 3 (35) | 1.1 |
| 2¹² | 1.5 | 2 | 2898 | r = 1 (473), 5 (414), 6 (177) | 0.9 |
| 2¹² | 4.0 | 1 | 2365 | r = 2 (338), 3 (627), 5 (145) | 0.9 |
| 2¹² | 10.2 | 2 | 2301 | r = 4 (141) | 1.4 |
| 2¹³ | 1.5 | 2 | 5794 | r = 4 (355), 6 (828) | 1.1 |
| 2¹³ | 4.0 | 1 | 4729 | r = 0 (290), 4 (772), 5 (290) | 1.1 |
| 2¹³ | 10.2 | 2 | 4603 | r = 1 (752), 2 (282) | 1.1 |

A further example: `n = 320 690 888 704 = 4Q(2¹²) + 4·2⁴⁸` has one line (ℓ = 2). Its even–even counts by class
`r = 0…6` are 478, 478, 238, 0, 0, 478, 0, against curve-count predictions 273, 273, 102, 239, 444, 239, 102. The
odd–even branch of the same target follows the curve-count law to within 14.4, with `√(N/7) = 13.7`.

**Exploiting the quadratic branch [Lean].** At resonance with ℓ = 1, all three pairs are centred at `h`:
`n = 6Q(h) + h(s² + t² + u²)`. Since `6Q(h) = h³ − h`, `h ∣ c` is equivalent to `h ∣ n`, and the quotient is
`K = n/h + 1 − h²`.
- **`six_of_divisor`:** if `h ∣ n`, `h² ≤ n/h + 1 ≤ 2h²` and `K ≡ 3 (mod 8)`, then `SumOfAtMost 3 6 n`. This uses
  the repository's `six_pairs` and the 8m+3 three-squares theorem.
- Full Legendre (every `K ≠ 4ᵃ(8b + 7)`) would extend this. It is not in Mathlib or the repository.
- The ℓ = 2 line gives the form `s² + t² + 2f²`, which represents `K` iff `2K` is a sum of three squares. That
  also needs the general Legendre theorem.
- The norm step on the resonant branch is therefore **ternary and solved by three squares**: no sieve needed. The
  price is the divisibility `h ∣ n` with `h ≈ n^{1/3}`, which is REPORT12's divisor-in-a-window barrier. For a
  dyadic `h` it holds exactly for `n` with `v₂(n) ≥ k`.

## 2. Away from resonance: a provable line law with power saving for intermediate valuations

**Lemma (line law) [proof].** Let `p ≥ 5` be prime, `h = 2ᵏ`, and `1 ≤ v = v₂(c)`. For a line `σ`, let `D_σ` be
the set of `d` giving even–even candidates with `0 < M ≤ h²` (and `|d| ≤ σ`, so that `x, y ≥ 0`). Set

  `LINE_r = Σ_σ |D_σ|·#{δ mod p : (c − 2Q(σ) − σδ²)·h⁻¹ ≡ r}/p`.

Then

  `|#{pairs on the even–even branch with M ≡ r (mod p)} − LINE_r| ≤ 4p·Σ_σ s_σ`,

where `s_σ` is the number of roots `d mod P_σ` of `σd² ≡ c − 2Q(σ) (mod h)` and `P_σ = 2^{k−v}` is their period.

*Proof.*
1. For fixed `σ` with `v₂(σ) = v`, the 2-adic condition `σ′d² ≡ (c − 2Q(σ))/2ᵛ (mod 2^{k−v})` defines `s_σ`
   classes modulo `P_σ`; the parity condition `d ≡ σ (mod 2)` has period dividing `P_σ`.
2. The size condition `0 < M ≤ h²` together with `|d| ≤ σ` restricts `|d|` to one interval, so `D_σ` is a union of
   two intervals intersected with those classes.
3. The class of `M mod p` depends only on `d mod p`. By CRT (`p` odd), the `d` counted lie in `s_σ·|W_r(σ)|`
   classes modulo `pP_σ`, where `W_r(σ)` is the set of good residues of `d` mod `p`.
4. Each class meets each interval in `|J|/(pP_σ) + θ` points with `|θ| ≤ 1`. Summing over classes and intervals,
   and comparing with `|D_σ|` counted the same way, gives an error of at most `4·s_σ·max(|W|, 1) ≤ 4p·s_σ`
   per line. ∎

**Size of `Σ s_σ` [proof].**
- Write `σ = 2ᵛσ′` with `σ′` odd. For `v ≥ 1`, `g(σ′) = 2Q(2ᵛσ′)/2ᵛ = σ′(4ᵛσ′² − 1)/3` satisfies
  `v₂(g(σ′) − g(τ)) = v₂(σ′ − τ)`. So `g` is a 2-adic isometry, and `c/2ᵛ − g(σ′) ≡ 0 (mod 2^J)` holds for exactly
  one odd class of `σ′` mod `2^J`.
- Roots: if `4ʲ ∥ A`, the congruence `d² ≡ A (mod 2^m)` has at most `4·2ʲ` roots mod `2^m`; if
  `A ≡ 0 (mod 2^m)` it has `2^{⌊m/2⌋}`.
- The lines lie in an interval of `σ′` of length `X ≤ 1.5h/2ᵛ` (since `σ ≲ 3h`). Hence
  `Σ s_σ ≤ Σ_j (X/2^{2j−1} + 1)·2^{j+2} ≪ h/2ᵛ + 2^{(k−v)/2}`.

**Result [proof].**

  `#{even–even pairs with M ≡ r (mod 7)} = LINE_r + O(h/2ᵛ + 2^{(k−v)/2})`, uniformly in `n` with `v₂(n) = v`,
  `1 ≤ v < k`.

The total is `N_EE ≍ h` pairs [comp]. So this is a **power saving `h^{−δ}` for targets with `v₂(n) ≥ δk`**.
- At resonance the error is `O(p)`: at most 3 lines, each with `s_σ = 1`.
- For `v = 0`, the lines are odd `σ`, each with `O(1)` points, and the bound is trivial (`O(h)`).

**Main term.** `LINE_r ≥ 0`, and every line contributes to the class `r` reached by `d ≡ 0`. For the sieve, the
density of `p ∣ M` on line `σ` is `|W₀(σ)|/p ≤ 2/p` when `p ∤ σ`. When `p ∣ σ` it is 0 or 1; it is 1 on a whole
line when `p ∣ σ` and `p ∣ c − 2Q(σ)`, which happens on a fraction `≈ 1/p²` of lines. So the sieve main term is
positive with dimension 1/2. LINE is the derived law; it equals the curve-count law only after averaging over
many lines.

**Regression [comp]** (`out_e*_v*.txt`; targets `c = 2ᵛ·odd` near `(22/3)h³`):

| h | v | lines | EE pairs | max\|EE − LINE\| | max\|EE − CC\| | OE pairs | max\|OE − CC\| |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2¹⁴ | 0 | 1523 | 4098 | 18.3 | 26.6 | 4213 | 17.8 |
| 2¹⁴ | 1 | 381 | 4380 | 32.0 | 93.8 | 4211 | 32.6 |
| 2¹⁴ | 2 | 191 | 4048 | 20.0 | 80.0 | 4210 | 60.6 |
| 2¹⁴ | 3 | 97 | 4162 | 13.4 | 186.2 | 4196 | 56.6 |
| 2¹⁴ | 4 | 49 | 3968 | 12.0 | 159.3 | 4232 | 35.2 |
| 2¹⁴ | 6 | 15 | 5074 | 7.7 | 349.6 | 4242 | 25.0 |
| 2¹⁴ | 8 | 5 | 4368 | 1.7 | 574.9 | 4245 | 20.9 |
| 2¹⁴ | 10 | 2 | 2830 | 1.4 | 405.7 | 4185 | 51.3 |
| 2¹⁴ | 12 | 1 | 3146 | 1.1 | 834.7 | 4209 | 18.7 |

The same pattern holds at `h = 2¹²` (12 strata).
- The number of lines halves with each step in `v`.
- `|EE − LINE|` tracks the number of lines and lies far below the proved bound.
- `|EE − CC|` grows with `v`.
- The odd–even branch has `D = a + b` odd for every target and behaves like `v = 0`: the curve-count law holds to
  within about `√N`, but nothing elementary proves it.

**Completed sums for `v = 0` and the odd–even branch (frequency classification) [proof].** Detect
`σd² ≡ A_σ (mod h)` with characters `e(u·/h)`. Writing `ā` for the inverse of `a` modulo `h`, the `d`-sum is a
Gauss sum `G(uσ, t; h)` of size `√(h·2^{v₂(u)})`. Its phase is `e(−t²·(4uσ)‾/h)`. The `σ`-sum then becomes a
Kloosterman-type sum `Σ_σ e((−u·A_σ − t²·(4uσ)‾)/h)` over an interval of length about `h`.
- The large contributions come from `u = 0` (the main term) and from `u` with large `v₂(u)` (degenerate Gauss
  sums). The latter are exactly the resonant directions: the analogue of `v₂(c)` large.
- With square-root bounds for both sums, the `u`-average gives `(1/h)·h·√h·√h = O(h)`: **no saving**.
- A saving needs explicit 2-adic stationary-phase evaluation of the Kloosterman sum followed by cancellation in
  the `u`-sum. Carried through, that would give `O(h^{1/2+ε})`, i.e. a level of about `h^{1/2}`. It is not proved
  here.

## 3. Proof implications

1. **Positivity.** In its class (`δk ≤ v₂(n) < k`), the line law has a positive main term, and the density of
   `p ∣ M` is `≤ 2/p` except on the `≈ 1/p²` fraction of lines where the whole line is divisible by `p`.
2. **Excluded classes.**
   - `v₂(n) ≥ k` (resonant): an exact law with `O(1)` error. Here the curve-count law fails by `Θ(N)`, and the
     ternary/three-squares route (`six_of_divisor`) applies whenever `K ≡ 3 (mod 8)` lies in the window.
   - `v₂(n) < δk`, which includes all odd `n` at every dyadic scale, and the whole odd–even branch: nothing is
     proved.
3. **Composite moduli, precise loss.** For odd squarefree `q` coprime to `σ`, the same CRT argument gives an
   error per line of `O(s_σ·2^{ω(q)})` against a main term of about `|D_σ|·2^{ω(q)}/q`. The count is informative
   only while `qP_σ ≤ |J|`, i.e. `q ≲ 2ᵛ` (the line length). So **the level is `D ≈ 2ᵛ/(log h)^A`, capped by the
   points per line, not by `N ≈ h`.** Lines with `gcd(q, σ) = g > 1` lose a further factor `g`.
4. **First failing inequality for the norm step.**
   - Sieving to `√M` (`z = h`) needs `D > z`, i.e. `2ᵛ > h`. That holds only at resonance, where the ternary route
     makes the sieve unnecessary.
   - With switching (`z = M^{1/3}`) it needs `v > 2k/3`, i.e. `v₂(n) > (2/9)·log₂ n`. That is a class of density
     about `n^{−2/9}`, and the switching argument itself is not done.
   - For odd `n` the best plausible level, `h^{1/2}` via 2-adic stationary phase, is below `h^{2/3}`.

## 4. Verdict

- **Pursue the resonant quadratic branch as the provable part.** Its law is exact, and its norm step is ternary
  (three squares). `six_of_divisor` already proves six for every `n` with a divisor `h` in the window
  `h² ≤ n/h + 1 ≤ 2h²` and `K ≡ 3 (mod 8)`. A Lean proof of Legendre's theorem would remove the `mod 8`
  restriction.
- **Do not expect cancellation to close the binary norm step.** For the generic stratum (`v = 0`, all odd `n`),
  even the optimistic square-root outcome gives level `h^{1/2} < h^{2/3}`.
- **The underlying trade-off.** A ternary norm step (easy: Legendre) requires the third pair to be centred at a
  multiple of `h`, which forces `h ∣ n`: the divisor barrier. A binary norm step (dyadic lift, no divisibility)
  needs a half-dimensional sieve at level `> M^{1/3}`. Neither is available for odd `n`.
- **Recommended change.** Make the divisibility cheap instead of the norm step: look for a family whose third
  centre is forced to be a multiple of the modulus by construction, with the modulus chosen from a set dense
  enough that every `n` has one.
- **No all-n result, and no tail cutoff.** Lean's `six_upto` remains the finite range (`n ≤ 15 059 275 044 026`).

## Files

- `research/sixes/dist/`: `branch.c`, `out_e{12,14}_v*.txt`, `res_e{10,12,13}_nu*.txt`.
- `lean/Proofs/Resonance.lean`, imported in `Proofs.lean`.
