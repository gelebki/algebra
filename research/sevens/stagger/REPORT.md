# Staggered pair centres: what they give, what blocks them

> **Correction (round 2, see REPORT2.md §3).** The sieve requirement stated in §2.2 and §5 is too weak.
> Iwaniec's semilinear sieve with the mod-4 parity device needs information at modulus ≍ K^{1/2}:
> either level K^{1/2+η}, or level K^{1/2−η} *together with* a Brun–Titchmarsh-type upper bound at moduli K^{1/2±η}
> (to control survivors with two prime factors ≡ 3 (mod 4) near √K). REPORT2.md also gives the corrected local
> factor at p | r+δ (ν_p(n)/p, e.g. 3/7), and a level K^{1/4} result for a free-third-centre variant.

**Status labels.**

| Label | Meaning |
|---|---|
| **[Lean]** | kernel-checked, standard axioms |
| **[paper]** | written proof, not formalised |
| **[sketch]** | standard argument, constants not computed |
| **[comp]** | exact computation (scripts in this directory) |
| **[conj]** | conjecture |

No claim below is a frequency statement about every integer.

## 0. Summary

- **Removed for every n.** The staggered construction removes the root-location bottleneck of the old one-free-term scheme. For *every* large n it yields ≥ (r − 2√r)/2 admissible pairs (w, z) for every prime r in an explicit window.
  - The quotients K are almost all distinct.
  - They carry **no local obstruction**: once the third centre is chosen with r + δ ≡ 2 (mod 4), all local densities are uniformly bounded below.
- **Left open for every n.** The remaining condition, "some K is a sum of two squares", is a *level-½ sieve problem*.
  - Unconditional per-prime equidistribution reaches level K^{1/6}.
  - Iwaniec's semilinear sieve needs level K^{1/2 − η}.
- **No counterfamily, no proof.** I found no explicit infinite counterfamily, and proved that congruence conditions cannot produce one. I also found no unconditional positivity proof.
- **Mechanism found by search** (§3):
  - With centre r+1 and r ≡ 3 (mod 4), 5/8 of all quotients are ≡ 3 (mod 4) whenever N ≡ 1 (mod 4). This bias explains essentially all small failures.
  - Choosing the centre r−1 for r ≡ 3 (mod 4) removes it. The 2-adic admissible density is then exactly 1/2 for every N.

## 1. The construction for fixed n

### 1.1 Identities

1. **Pair identity.** `Q(h+u) + Q(h−u) = 2Q(h) + h·u²`. **[Lean `pair_choose`]**
2. **General third centre r+d.** `4Q(r) + 2Q(r+d) = 2Q(d) + r(r² + rd + d² − 1)`. **[comp, sympy]** Hence

   n − Q(w) − d·z² − 2Q(d) = r·(x² + y² + z² + r² + rd + d² − 1).

   The congruence Q(w) + d·z² + 2Q(d) ≡ n (mod r) holds for **every** r, with no gcd(r, 6) condition.
3. **d = ±1.** For δ = ±1, `C(r) = 4Q(r) + 2Q(r+δ) = r²(r+δ)` exactly. **[Lean `C_plus`, `C_minus`]** So

   **n − Q(w) − δz² = r·(x² + y² + z² + r² + rδ),   K := x² + y² = (N − Q(w) − (r+δ)z²)/r,   N := n − r²(r+δ).**

4. **Reduction.** `seven_of_stagger_plus` and `seven_of_stagger_minus` (lean/Proofs/Stagger.lean) state:

   > n = Q(w) + r²(r±1) + r(x²+y²) + (r±1)z², with x, y ≤ r and z ≤ r ± 1 ⇒ `SumOfAtMost 3 7 n`.

   **[Lean]** Axioms [propext, Classical.choice, Quot.sound]; 2.6 s, peak 1.5 GB, single thread.

### 1.2 The elementary box (a range that works for every n)

**Setup.**
- r ≥ 5 prime; δ = +1 if r ≡ 1 (mod 4) and δ = −1 if r ≡ 3 (mod 4), so that r + δ ≡ 2 (mod 4).
- Box: w ∈ [0, r−1], z ∈ [0, (r−1)/2].
- Window: n ∈ [A_δ(r), B_δ(r)], where
  - A_δ(r) = r²(r+δ) + Q(r−1) + (r+δ)·((r−1)/2)²,
  - B_δ(r) = r²(r+δ) + r³.

**Claim.** Every box point satisfying the congruence has 0 ≤ K ≤ r². Then x, y ≤ r automatically, z ≤ (r−1)/2 ≤ r + δ, and all seven indices are ≥ 0. **[paper; asserted in `worst_rd.c` for r ≤ 140]**

**Window size.** A_δ(r) = (17/12)r³ + O(r²) and B_δ(r) = 2r³ + δr². So n is covered whenever some prime r satisfies (n/2)^{1/3}(1 + O(n^{−1/3})) ≤ r ≤ (12n/17)^{1/3}(1 − O(n^{−1/3})). That interval has ratio (24/17)^{1/3} ≈ 1.1218.

**Tail endpoint.**
- **[paper]** By Dusart (2010), there is a prime in [x, x(1 + 1/(25 log² x))] for x ≥ 396738. So a suitable prime r exists for every n ≥ 10¹⁸, in particular for every n ≥ 6·10²⁶.
- No arithmetic property of r beyond primality is needed (δ is determined by r mod 4). **The endpoint is not an open hypothesis.**
- **[comp]** Below 10¹⁸ the window can be empty at small n because of prime gaps (`scan.c`: first windows near 2·10⁵). That is irrelevant given `seven_below_6e26`.

### 1.3 Fibres and the count inside the box

**The congruence curve.** The congruence is δz² ≡ c − Q(w) (mod r), with c = n mod r. It is the reduction mod r of the curve E_n^δ : δz² = n − (w³ − w)/6 over ℚ.
- E_n^δ is elliptic: the discriminant of w³ − w − 6n is 4 − 972n² ≠ 0.
- **Singular fibres:** exactly the primes r | 243n² − 1, where the cubic has a double root mod r. There the character sum below is O(1).

**Exact count in the box.**
- w runs over a full period mod r, and z over the half-system [0, (r−1)/2] of square roots. So each w contributes exactly one z when c − Q(w) is δ·(a nonzero square), one z when it is 0, and none otherwise. No incomplete-sum issue arises.
- Hence #cand = (r + Σ_w χ(δ(c − Q(w))) + Z)/2, where Z = #{w : Q(w) ≡ c}.
- **[paper]** By Hasse–Weil (cubic, nonsingular), |Σ| ≤ 2√r, so **#cand ≥ (r − 2√r)/2.**
- **[paper, elementary]** Without Weil: |Im Q mod r| = (2r ± 1)/3 (idea_B §1.3) and at most (r−1)/2 values are non-squares, so #cand ≥ r/6 − 1.
- **[comp]** The Weil bound is attained. The worst residue class c gives #cand = 474, 4904 and 49686 for r = 1009, 10007 and 100003, against (r − 2√r)/2 = 473, 4903, 49685 (`bigr.c`).

**Distinct quotients.**
- **[paper]** If K_w = K_{w'}, then (r+δ) | Q(w) − Q(w'). So every fibre of w ↦ K_w has size ≤ ν(r+δ), where ν(m) := max_c #{w ∈ [0, r) : Q(w) ≡ c (mod m)}.
- So #distinct ≥ #cand / ν(r+δ). ν(m) is m^{o(1)} when m is squarefree.
- **[sketch]** By an elementary sieve over the prime window, a positive proportion of the primes r there have r + δ squarefree.
- **[comp]**

  | r | #cand | #distinct |
  |---|---|---|
  | 1009 | 474 | 466 |
  | 10007 | 4904 | 4900 |
  | 100003 | 49686 | 49681 |

  For r ≤ 140, the minimum #distinct over all n in the window is ≥ 0.9·#cand (`worst_r.c`).

**Total over the family.** For each n ≥ 10¹⁸ the primes in the window give ≫ n^{2/3}/log n admissible quotients K ≤ n^{2/3}. **[paper]**

## 2. The two-square condition

### 2.1 Analytic attack (divisor formula)

**Main term.** Σ_cand r₂(K) = 4 Σ_d χ₄(d)·A_d, where A_d = #{cand : d | K} (and r₂(0) = 1 for K = 0).

The local densities are uniformly controlled:
- **2-adic.** [comp, `twoadic.py`, to precision 2⁻⁸] With r + δ ≡ 2 (mod 4), the density of "K = 0 or its odd part is ≡ 1 (mod 4)" is **1/2 for every N mod 64**. With r + δ ≡ 0 (mod 4) it varies between 1/4 and 3/4 with N.
- **Odd p ≠ r.** [paper, Weil] P(p | K) ≤ (p + 2√p + 1)/p². If p | r + δ, then P(p | K) ≤ 3/p.
  - **[comp]** For p ≡ 3 (mod 4) up to 59, the product over p of (1 − worst)/(1 − 1/p) is 0.81, and the factors converge (∏(1 − 2p^{−3/2})).
- Here "P" means the proportion of (w, z) mod p, which equidistribute in the box by Bombieri–Weil (§2.2).

So the expected main term is ≍ #cand·(log n)^{−1/2}, uniformly in n: no n is locally disadvantaged by more than a bounded factor. **[sketch]**

### 2.2 The first error term that cannot be beaten

**Level available.**
- For d coprime to r, A_d counts points of a genus-1 curve mod rd in the box [0, r) × [0, r/2].
- Completing the sums (Bombieri–Weil) gives error O_ε((rd)^{1/2+ε}) against a main term ≍ r/d. **[sketch]**
- So equidistribution holds for d ≤ r^{1/3−ε}, i.e. **level K^{1/6}**.
- Summing over the ≍ n^{1/3}/log n primes r does not raise the exponent: the per-prime errors attach to reductions of the single curve E_n^δ (conductor ≍ n²) at primes r ≍ cond^{1/6}. Cancellation across r is out of reach, even under GRH for L(E_n, s), because the needed sums are twisted box sums, not Frobenius traces.

**Level needed.**
- Iwaniec's semilinear (κ = ½) sieve, applied to primes ≡ 3 (mod 4) together with the parity device "K ≡ 1 (mod 4)":
  - sift up to z = K^{1/2−η};
  - the survivors are sums of two squares or have exactly two prime factors ≡ 3 (mod 4) near K^{1/2};
  - the latter are bounded above by an upper-bound sieve.
- This needs **level K^{1/2−η}**.
- The middle range of divisors d ∈ (K^{1/6}, K^{1/2}) is uncontrolled. Its trivial contribution, ≍ |A| log K, exceeds the main term.
- **This is the precise gap: exponent 1/6 versus 1/2.** It is a completion barrier: the box side is ≈ q^{1/2} for modulus q = rd ≈ r². Pólya–Vinogradov/Weil completion saves nothing at length √q, and Burgess-type bounds are not available for these two-variable polynomial phases.

**What does follow.**
- **[sketch]** A fundamental-lemma statement: for every large n, ≫ n^{2/3}/(log n)^{3/2} quotients satisfy K ≡ 1 (mod 4) and have no prime factor ≡ 3 (mod 4) below n^{1/9−ε}.
- Such K can still have 2, 4, … prime factors ≡ 3 (mod 4) above n^{1/9}. Excluding those *is* the level-½ problem.

**Average over n.**
- For fixed (r, w, z), K is affine in n, so as n varies the family is equidistributed to all moduli.
- An "almost all n" statement should follow from binary-correlation results for sums of two squares. I did not carry this out. It would not control any fixed n.

### 2.3 Algebraic attack: no norm-forcing parametrisation

- **(a) Norm forms are never linear.** A norm form N(α(s,t)) of a nonconstant polynomial α has degree ≥ 2 in each variable it depends on. So substituting a parametrisation x + iy = α(s,t) turns r(x²+y²) into another quadratic representation problem. It never becomes a free linear (always-solvable) equation. **[paper]**
- **(b) Gaussian factorisation is circular.** Taking r = |π|² and x + iy = β gives rK = |πβ|². This requires N − Q(w) − (r+δ)z² to be *already* a norm divisible by π: exactly the condition to be proved. This is the "silently assumes a divisor of the right size" trap the brief warns about.
- **(c) Specialisations make it worse.**
  - **y = z:** n − Q(w) = r x² + (2r+1)z² + r³ + r², a binary representation problem (density 0).
  - **K forced to be a square:** expected O(1) chances per r.
- **(d) What the third centre r+d buys.**
  - **d = ±1:** fixes the 2-adic factor (§3).
  - **General d:** only changes the constant 2Q(d) + r(rd + d² − 1) and the congruence weight d. No d makes K a norm identically, because K's dependence on (w, z) is through the irreducible curve E_n.

## 3. Search for hard targets

All families are defined before the search. The single-prime family E_δ(r) is the elementary box of §1.2: every n in its window, all w < r.

| Experiment | Finding |
|---|---|
| `worst_r.c`, δ = +1 always, every n in the window, primes r ≤ 113 | Zero-success n exist for every r ≤ 109. Typical zero counts: r ≡ 3 (mod 4): 40–300 per r; r ≡ 1 (mod 4): 1–10 per r. |
| `dump.py` on worst cases (r = 43, 83, 103, 107) | All quotients are distinct. Their K mod 4 counts are [5, 8, 6, **30**] of 49, [5, 6, 5, **29**] of 45, etc. Every failing K has an odd-power prime ≡ 3 (mod 4), and 3 (mod 4) is the dominant residue. |
| **Mechanism [paper]** | If r ≡ 3 (mod 4) then r + 1 ≡ 0 (mod 4), so K ≡ −(N − Q(w)) (mod 4) independently of z. Since Q(w) mod 4 = 0,0,1,0,2,0,3,0 for w mod 8, N ≡ 1 (mod 4) forces **K ≡ 3 (mod 4) for 5/8 of all w**. This is a genuine local bias, not an obstruction: density ≥ 1/8 survives. |
| `worst_rd.c`, auto δ (centre r−1 when r ≡ 3 (mod 4)), r = 41…139 | Zero-success n: r = 43: 306 → 48; r = 83: 211 → 1; r = 103: 112 → 0; r = 107: 61 → 0; r = 127, 131, 139: none. From r = 113 on, the only remaining zero is at r = 109 (r ≡ 1 (mod 4)). |
| `scan.c`, union over all primes r in the window, auto δ, all n ∈ [10⁵, 10⁷] | Last failure of this *restricted* family: n = 1,167,998. None in (1,167,998, 10⁷]. |
| `full.py`, unrestricted construction (all r, δ = ±1, all w, z ≤ r+δ, exact caps x, y ≤ r) | n = 1,167,998 has **1538** representations and n = 205,440 has 905. The restricted-family failures are artefacts of the restriction. |
| `bigr.c`, r = 1009 / 10007 / 100003, worst residue class c | #cand meets the Hasse bound. Successes per distinct K: 0.16–0.25. The smallest was 878 at r = 10007 and 7707 at r = 100003. |

**Can congruences force every candidate to fail?**
- **No [sketch].** For fixed M coprime to r, K mod M = r⁻¹(N − Q(w) − (r+δ)z²) mod M depends only on (w, z) mod M′ and N mod M. By Bombieri–Weil box counting, these residues equidistribute over the candidates with error O(M²√r log² r).
- Hence every congruence class of n leaves a positive proportion of candidates locally admissible at every prime dividing M:
  - 2-adic density 1/2 (§2.1);
  - p-adic density ≥ 1 − (p + 2√p + 1)/p².
- So **no explicit infinite obstruction built from congruences exists** for this family.
- A counterfamily would have to come from a global conspiracy of factorisations of irreducible-curve values. None is known, and the data show the opposite trend.

**Hardest surviving family [conj, from §1–3].** n chosen by CRT so that:
- n sits at the low end of every available window (N/r³ ≈ 0.40);
- n lies in the worst classes mod 7, 11, 19, 23, … (local factor ≈ 0.8 of generic);
- E_n mod r has extremal Frobenius trace for the window primes (#cand = (r − 2√r)/2).

For such n the expected count is still ≍ n^{2/3}/(log n)^{3/2}. Nothing in this round makes it zero.

## 4. Why not switch constructions: a structural trichotomy [paper, informal]

**Setup.** In every seven-term scheme built from shared-centre pairs (h ± u) plus one free term, the quotient by the modulus r (the common centre) is the diagonal form in the pair offsets. A congruence variable lies outside the quotient only if it is the free term.

**The three possible bottlenecks.**

| Variant | Quotient | Congruence | Bottleneck |
|---|---|---|---|
| (A) 3 pairs at r + free Q(w) | ternary x²+y²+z² (Gauss: exact local criterion) | one variable | Root location of x³ − x ≡ 6n (mod r) for r ≍ |disc|^{1/6}: Hooley-type, out of range; the GRH route |
| (B) Staggered (this round) | binary (two squares) | two variables, solved by Hasse | Level-½ sieve |
| (C) Fixed-coefficient ternary (ten-form) | fixed ternary forms | — | Effective last exception: Ramanujan / Siegel type |

- **Triples.** Σ Q(h + a_i) with Σa_i = 0 adds the cubic term −ab(a+b)/2, which couples the quotient variables back into the congruence.
- **Quadruples** with vanishing cubic term reduce to two pairs.

**Brady / Tatuzawa.** Brady's effective 7 (≈ e^{10⁷}) is route (A/C) with the Tatuzawa trick, which admits at most one exceptional squarefree class. No analogue is needed or helpful for (B): two-squares detection has no class-number input, only the sieve level.

**Combining routes.** Combining (A) and (B) for the same n gives no provable incompatibility: root-location failures and two-square failures are unrelated events.

## 5. Conclusion

**Strongest theorem this round.**
- **[Lean]** If n = Q(w) + r²(r±1) + r(x²+y²) + (r±1)z² with x, y ≤ r and z ≤ r ± 1, then n is a sum of ≤ 7 tetrahedral numbers.
- **[paper]** For every n ≥ 10¹⁸ there is a prime r with (n/2)^{1/3} ≲ r ≲ (12n/17)^{1/3} such that:
  - all ≥ (r − 2√r)/2 solutions (w, z) of the congruence in the box [0, r) × [0, (r−1)/2] give quotients K ∈ [0, r²];
  - these take ≥ (r − 2√r)/(2ν(r+δ)) distinct values;
  - any K that is a sum of two squares completes a seven-term representation.
- **[sketch]** These quotients have no local obstruction, and level of distribution K^{1/6}.

**Distance to positivity.** A level-of-distribution exponent of 1/2 (from 1/6) for this family, uniformly for each fixed n.

**Hardest surviving family.** §3 [conj]: n at the low end of every window, in worst local classes mod small primes ≡ 3 (mod 4), with extremal Frobenius traces. Still expected ≍ n^{2/3}/(log n)^{3/2} successes; no zero-family is known or constructible from congruences.

**The single lemma that would most directly finish seven.**

> **Level-½ lemma.** There are explicit η > 0 and B > 0 such that, for every n ≥ 6·10²⁶, with A(n) the multiset of quotients K_{r,w} over primes r in the window of §1.2 (auto δ) and admissible w < r:
>
> Σ_{d ≤ n^{1/3−η}, d odd squarefree} | #{K ∈ A(n) : d | K} − (g_n(d)/d)·|A(n)| | ≤ |A(n)| / (log n)^B.

Together with an explicit semilinear sieve, this yields a K ∈ A(n) that is a sum of two squares, and `seven_of_stagger_*` then gives seven terms.

**Caveat.** Explicit sieve constants at log n ≈ 62 may not reach 6·10²⁶. The lemma is the mathematical gap; explicitness is a second, separate hurdle.
