# Inhomogeneous cubic summands: literature check, where homogeneity is used, and new targets

Notation:
- Q(x) = (x³ − x)/6, so 6Q is x³ − x. Q is odd and has no x² term.
- f is a general integer-valued cubic. P = N^{1/3}.
- E_s(N) counts n ≤ N that are not sums of s values. N_3(X) = #{n ≤ X : n = f(x) + f(y) + f(z)}.

Tags:
- **[read]**: I read it directly in the paper (arXiv text).
- **[secondary]**: quoted by another paper or a search snippet.
- **[calc]**: my own bookkeeping, not checked line by line. Verify before relying on it.

## Access

- **Reached:** arxiv.org (abstract and PDF), en.wikipedia.org.
- **Blocked (proxy 403 or DNS):** ford126.web.illinois.edu (Ford's papers), math.purdue.edu (all of Wooley's preprints), researchgate.net, projecteuclid.org (Davenport 1939, Hooley 1986), geodesic.mathdoc.fr, export.arxiv.org.
- **Not read:** Ford, *Waring's problem with polynomial summands*, J. London Math. Soc. (2) 61 (2000) 671–680; Wooley, *On exponential sums over smooth numbers*, Crelle 488 (1997) 79–140, whose zbMATH keywords include "Waring's problem with polynomial summands"; Vaughan 1985 and 1986; Brüdern 1991; Davenport 1939 and 1950; Hua's polynomial-summand papers. I found nothing on arXiv by Lu, Bauer or Liu on exceptional sets for cubic polynomial summands.

---

## 1. Best known results for a general cubic f

### 1(a) E_4 and E_5

**I found no published theorem with an explicit power saving for E_4(N) or E_5(N) when f is inhomogeneous, tetrahedral numbers included.**

What exists:

1. **Brady**, arXiv 1509.04316 (JLMS 93 (2016)) [read].
   - **Theorem 1:** if f is an odd integer-valued cubic that takes at least two values mod every prime and is not of the form x³ + 6kx, then every n greater than an effective constant is a sum of 7 positive values of f.
   - Q is odd, integer-valued and not x³ + 6kx, so **every large n is a sum of 7 tetrahedral numbers**.
   - The method is Linnik's, using the pair identity f(αq + x) + f(αq − x) = 2f(αq) + 6aq·αx² (for odd f with leading coefficient a) and ternary quadratic forms.
   - Brady explicitly tried a Watson-style "ramification" idea: a residue t mod r with u ≡ t (mod r) ⇒ f(u) ≡ f(t) (mod r²). This is the critical-residue idea. He reports that he "got stuck", because a general cubic is surjective mod only finitely many primes.
2. **Basak–Dong–Saettone–Zaharescu**, arXiv 2608.08019 (IMRN 2025) [read].
   - Asymptotic formula for sums of s ≥ 9 icosahedral (and dodecahedral) numbers, with error saving m^{−4/108}.
   - Every m ≥ 10^{36} is a sum of 8 icosahedral numbers (Linnik, Hasse–Weil, Bombieri).
   - Their survey (§1) gives Hua: G_3(f) ≤ 8 for all cubics f = a(x³ − x)/6 + b(x² − x)/2 + cx + d.
   - Nothing on almost-all or exceptional sets.
3. **Chow**, *Sums of cubes with shifts*, arXiv 1409.4258 [read]. Real shifts (x − μ)³ with μ irrational, as an inequality |F(x) − τ| < η:
   - s ≥ 9: solvable (Thm 1.1);
   - s ≥ 5: exceptional τ have measure o(N) (Thm 1.3);
   - s = 3: false (Thm 1.4);
   - s ≥ 11: asymptotic formula (Thm 1.5);
   - general real cubics h_i with an irrationality condition: s ≥ 9 (Thm 1.7).

   Chow says (p. 2) that Linnik's method and Vaughan's smooth numbers "rely on arithmetic considerations which, due to the real shifts, are not useful". He also says that "the sixth moment estimate in Vaughan [10] [Bull. LMS 17 (1985)], which uses diminishing ranges, suffices".
4. **Parsell–Wooley**, arXiv 1209.2740 [read]. Real diagonal cubic forms in the inequality setting: Z_{4,3}(N) = o(N), Z_{5,3} ≪ N^{3/4−ξ}, Z_{6,3} ≪ N^{1/2−2ξ}. Their explanation of why Waring's problem does better for four cubes (Thm 1.3 remark): **"the absence of a p-adic iteration restricted to minor arcs in the context of Diophantine inequalities."** This is a direct, authoritative statement that the four-cube gains come from p-adic iteration.
5. **Hua (classical)** [secondary]. Hua's lemma ∫|f|⁸ ≪ P^{5+ε} and Weyl's sup ≪ P^{3/4+ε} hold for any integer cubic f. The standard Bessel argument then gives the folklore bound **E_5^f(N) ≪ N^{5/6+ε}** [calc: ∫_m|f|^{10} ≤ P^{3/2}·P^5, main term P², so E ≪ P^{5/2}]. For E_4 the full-range classical argument gives nothing, since P^{3/2}·P^{7/2}/P² = P³.
6. **Kawada–Wooley**, *Relations between exceptional sets*, arXiv 1001.2495 [read]. Theorem 1.3(a):

   |(A+C)^c ∩ (2N,3N]| ≪ N^{ε−1/6}·|A^c ∩ (N,3N]| + N^{ε−2}·|A^c ∩ (N,3N]|³

   Here C is a high-density subset of the cubes. They also give a second version with exponents −1/3 and −1.
   - The proof (Lemma 3.1, first estimate) uses only:
     - Weyl's sup ≪ P^{3/4+ε};
     - the major-arc bound f ≪ f*(α) + P^{1/2+ε} (Vaughan's book, Thms 4.1, 4.2, Lemma 2.8);
     - Brüdern's lemma ∫Υ|K|² ≪ P^{ε−3}(PZ + Z²).
   - **All three are available for any integer cubic f**, given the complete-sum bound S_f(q,a) ≪ q^{2/3+ε} and a polynomial version of Vaughan's Theorem 4.1 [calc]. So **E_5^f ≪ N^{ε−1/6}E_4^f + N^{ε−2}(E_4^f)³ transfers to Q**.
   - The first estimate of their Lemma 3.2 uses a Parsell/Hooley bound. Whether that transfers is unchecked; see §4.
7. **Cubes, for comparison** [read: Wooley 1502.01944 and Kawada–Wooley 1001.2495]:
   - E_4 ≪ N^{37/42−τ}, E_5 ≪ N^{5/7−τ}, E_6 ≪ N^{3/7−2τ}, with τ = 1/2725.15;
   - Brüdern 1991 had E_4 ≪ N^{37/42+ε};
   - Davenport 1939 had E_4 ≪ N^{29/30+ε} [secondary].

### 1(b) N_3(X) for a general cubic f

**I found nothing in the literature for inhomogeneous f.** For cubes [read: Wooley 1502.01944 intro]:

| Bound N_3(X) ≫ X^β | β | Method |
|---|---|---|
| Davenport | 13/15 | real and p-adic diminishing ranges |
| Davenport 1950 | 47/54 | |
| Vaughan 1985 | 8/9 | real |
| Vaughan 1986 | 19/21 | p-adic |
| Vaughan 1989 | 11/12 | smooth numbers |
| Wooley | 1 − ξ/3 ≈ 0.91686 | |
| Wooley 2015 | **0.91709477** | |

Conditionally on RH for Hasse–Weil L-functions, N_3 ≫ X^{1−ε} (Hooley, Heath-Brown).

---

## 2. Where homogeneity enters

### 2(a) Davenport 1950 / Vaughan 1986 p-adic iteration, and Vaughan 1989 / Wooley smooth numbers

The variables are taken of the form y = p·z, with p a prime in a range (p-adic), or y = m·u with m | y, u smooth (smooth numbers). Two separate features of x³ are used.

1. **Congruence gain.** (pz₁)³ − (pz₂)³ = p³(z₁³ − z₂³). In the equation, this forces the large variables to satisfy x₁³ ≡ x₂³ (mod p³), hence x₁ ≡ ωx₂ (mod p³) when p ∤ x. That is a saving of p³ from a set {pz} that is essentially "all" y.
2. **Self-similarity.** After dividing by p³, the reduced equation is again a sum of cubes at scale P/p. This is what lets the process be iterated, and in Wooley's efficient differencing it lets the bound for λ_{s+1} be expressed through λ_s.

Wooley's ICM 2002 description (math/0304237 §2) [read]:
- The polynomial ψ in the differenced slot can be arbitrary: the equation is ψ(z) − ψ(w) = m^k Σ(u_i^k − v_i^k).
- **The smooth variables must be pure k-th powers**, so that x = mu gives m^k u^k.
- The congruence ψ(z) ≡ ψ(w) (mod m^k) is upgraded to z ≡ w (mod m^k) using (ψ′(z)ψ′(w), m) = 1.

**What survives for Q** [calc]:
- Q(x₁) − Q(x₂) = (x₁ − x₂)(x₁² + x₁x₂ + x₂² − 1)/6.
- For y ≡ r (mod p) with r a critical residue, i.e. 3r² ≡ 1 (mod p), which needs (3/p) = 1, that is p ≡ ±1 (mod 12):
  - Q(r + pz) − Q(r) = p²·ψ_p(z), where ψ_p(z) = (p/6)z³ + (r/2)z² + (Q′(r)/p)z.
  - Differences within the class are divisible by p². They are divisible by p³ only when z₁ ≡ ±z₂ (mod p).
  - Q(x₁) ≡ Q(x₂) (mod p²) has about 3 solution classes mod p², so the saving on the large variables is p², not p³.
- **Efficiency is 2 instead of 3. Self-similarity is lost:** ψ_p is a new cubic with leading coefficient p/6 and a large quadratic coefficient.
- Q″ vanishes only at 0, where Q′(0) = −1/6 ≠ 0. So **no p-adic point exists where Q behaves like a cube**, and efficiency 3 is impossible.

**Brüdern 1991 (37/42)** and the Kawada–Wooley/Wooley refinements use the smooth sixth moment δ₆ ≤ 1/4 (Wooley 1502.01944: ∫|F(α;P)² f(α;P,R)⁴| ≪ P^{3+δ₆}, δ₆ = 0.24871567). That is homogeneous in an essential way. The classical (non-smooth) sixth moment P^{7/2+ε} gives nothing for E_4.

### 2(b) Vaughan 1985, real ranges R = P^{5/6}

- **The key statement** [reconstructed, calc]: ∫₀¹ |f(α;P)|² |g(α;P^{5/6})|⁴ dα ≪ P^{8/3+ε}.
  - This is consistent with: X^{8/9} = (P^{1+5/3})²/P^{8/3} over X = P³; Wooley citing Vaughan [19] for 8/9; Chow calling [10] a "sixth moment estimate … using diminishing ranges".
- **Proof shape:**
  - **Differencing.** Write x₁ = y₁ + h. Then h ≤ CP^{1/2}, because hP² ≪ (P^{5/6})³.
  - **The differenced sum.** Put G(α) = Σ_{0<h≤CP^{1/2}} Φ_h(α), with Φ_h(α) = Σ_x e(α(f(x+h) − f(x))).
  - **Weyl bound for G.** Cauchy–Schwarz, one more Weyl differencing, which makes the phase linear, and Vaughan's Lemma 2.2. This gives Chow (2.10): G(α) ≪ P^ε(P^{3/2}q^{−1/2} + P + P^{1/4}q^{1/2}).
  - **Minor arcs** (q > P): G ≪ P^{1+ε}, multiplied by Hua's ∫|g|⁴ ≪ P^{5/3+ε}.
  - **Diagonal** h = 0: P·P^{5/3}.
- **Homogeneity is not used.** After two differencings the phase is 6αhh₁(2y + h + h₁) + (linear in μ or a₂). The lower-order terms of f vanish or turn into harmless linear shifts. Chow carries this out for (x − μ)³ (Lemma 2.2, ranges P and P^{5/6}, four-variable version) and for general real cubics (Lemma 2.3, which he states only at P^{4/5} "for simplicity").
- **For Q:** 6Q = x³ − x has no x² term. Φ_h has phase αh(3x² + 3hx + h² − 1)/6, and **Chow's Lemma 2.2 proof goes through verbatim** [calc].
- **What the six-variable (|g|⁴) version needs beyond Chow** [calc]: g must decay on the arcs R(q,a) (q ≤ P, |β| ≤ q^{−1}P^{−3/2}). This needs:
  - **(a)** a Vaughan Thm 4.1-type approximation for the Q-Weyl sum: g = q^{−1}S(q,a)v(β) + O(q^{1/2+ε}(1 + R³|β|)^{1/2}). On these arcs the error is ≪ P^{1/2+ε}. Vaughan's book states it for monomials; the proof via Poisson / Kusmin–Landau is polynomial-robust.
  - **(b)** S_Q(q,a) ≪ q^{2/3+ε} (Hua / Chen). This holds for any cubic.
- **Bookkeeping with (a) and (b)** [calc]:
  - main-term part ≪ P^{3/2}·P^{5/6}Σ_{q≤P} q^{−5/6} ≪ P^{5/2};
  - error part ≪ P^{3/2}·P²·P^{−3/2}Σ q^{−1/2} ≪ P^{5/2};
  - the "+P" part of G ≪ P^{8/3}.

  All three are within P^{8/3}. This is consistent with the note in lemmaA_proof.md §5.3/§6.4: the R = P^{5/6} route fails only for lack of (a).

---

## 3. Translation-invariant substitutes

1. **Vinogradov's mean value theorem / efficient congruencing / decoupling** [read: Wooley 1404.3508 §6–7]. These apply to any cubic polynomial, Q included. For k = 3 they are **weaker than Weyl/Hua**:
   - The Hua-type bound (6.3) gives ∫|g|^{2s} ≪ X^{k(k−1)/2}J_{s,3} ≪ X^{2s−3+ε} only for 2s ≥ 12, worse than Hua's 8th moment.
   - The Weyl-type exponent from VMVT is σ = 1/(k(k−1)) = 1/6, worse than Weyl's 1/4 for cubes.

   They give **nothing** for s = 4 or 5 cubic summands, and I found no paper claiming otherwise.
2. **Wooley, *Mean value estimates for odd cubic Weyl sums*, arXiv 1401.7152** [read].
   - It bounds I_s = ∫∫|Σ e(αx³ + βx)|^s dα dβ: I₈ ≪ X^{13/3+ε}, I₉ ≪ X^{5+ε} (essentially optimal).
   - Minor arcs: I₁₀* ≪ X^{6+ε}Q^{−1/3}, I₁₂* ≪ X^{8+ε}Q^{−1}, read as "Weyl X^{2/3} on average over β".
   - 6Q = x³ − x lies on the line β = −α, so these **2D averages do not restrict to Q's 1D sum**.
3. **Critical residues** (§2a). This is the only inhomogeneous p-adic device I can identify. Brady considered it for a Linnik/Watson argument and abandoned it. **I found no use of it in Davenport-type mean values.** Ford 2000 and Wooley 1997 might contain a related device; I could not access either.

---

## 4. The pair structure

Two identities, both checked by hand [calc]:
- **Pair identity:** Q(u + x) + Q(u − x) = 2Q(u) + u x² = u·(x² + (u² − 1)/3).
- **Sum of two values:** with s = a + b and d = a − b, Q(a) + Q(b) = s(s² + 3d² − 4)/24.

The second is the exact analogue of a³ + b³ = s(s² + 3d²)/4. So **the binary factorisation, divisor structure and binary-quadratic-form structure of sums of two cubes survive for Q.** What fails is only the dilation x ↦ px.

Uses found:
- Linnik / Watson (7 cubes); Brady and Basak et al. (7 or 8 values) [read]. All of these are "every large n" results with 7–8 summands.
- Demjanenko-type identities for four cubes of integers of either sign [Wikipedia].
- **I found no exceptional-set result for four positive cubes, or four cubic values, that uses x + y = s fixed** (n = 2Q(u) + 2Q(v) + ux² + vy²). Hooley's Δ-function and divisor methods (behind Vaughan 1986's ∫|f|⁸ ≪ P⁵ and the Parsell/Hooley bound in Kawada–Wooley Lemma 3.2) rely on this factorisation, not on homogeneity. They should transfer to Q, but I could not read them.
- For four summands the pair route turns into an averaged problem of representing n by binary forms ux² + vy² with u, v ~ P. I know of no power-saving result of that type.

---

## 5. Concrete targets for Q

All exponents are [calc]. Each needs (a) and (b) from §2b, a singular-series lower bound, and local solubility for Q.

| # | Target | Novelty | Plausibility / what is needed |
|---|---|---|---|
| T1 | ∫\|f(P)\|²\|g(P^{5/6})\|⁴ ≪ P^{8/3+ε} for Q; hence **N_3^Q(X) ≫ X^{8/9−ε}**, **E_4^Q ≪ N^{17/18+ε}** (Bessel: sup_m\|f\|² ≤ P^{3/2} on arcs q > P; E ≪ P^{3/2+8/3−4/3} = P^{17/6}), **E_5^Q ≪ N^{7/9+ε}** (f³g²: P^{3+8/3−10/3}), E_6^Q ≪ N^{5/9+ε} (Kawada–Wooley second estimate from E_5) | New in the literature for any inhomogeneous cubic (no published exponent found). Methodologically an adaptation of Vaughan 1985 + Kawada–Wooley. Davenport's λ = 4/5 gives 29/30, which is your current route | High. The only real work is the polynomial Theorem 4.1 (Poisson / van der Corput with S_Q(q,a)) and wide arcs q ≤ P |
| T2 | **Critical-residue p-adic iteration**: variables y ≡ r_p (mod p), 3r_p² ≡ 1, p ≡ ±1 (mod 12), p ~ P^θ, with saving p² per step. Goal: **N_3^Q ≫ X^{8/9+δ}** or **E_4^Q ≪ N^{17/18−δ}** | Genuinely new: a Davenport/Vaughan p-adic method for an inhomogeneous summand with efficiency 2 instead of 3. Not found anywhere; Brady explicitly could not make the related idea work | Moderate. The congruence gain is clear. Self-similarity is lost (ψ_p depends on p), so only one or two iteration steps with uniform Weyl/Hua bounds for ψ_p are realistic. Whether 2 < 3 still beats the real barrier λ = 5/6 must be computed first |
| T3 | Transfer of Vaughan 1986 / Hooley-type eighth-moment and four-variable divisor bounds via Q(a) + Q(b) = s(s² + 3d² − 4)/24 | New statement; feeds Kawada–Wooley's sharper Lemma 3.2 and an asymptotic-formula E_4 ≪ N(log N)^{−ν} | Plausible but log-power only for E_4 |
| T4 | Exceptional set via n − 2Q(u) − 2Q(v) = ux² + vy² (averaged binary forms) | New if it gives a power saving | Speculative |

**Recommendation:**
- T1 is the safe, citable "first explicit exponent for tetrahedral numbers". Note that E_4 ≪ N^{17/18} and E_5 ≪ N^{7/9} would be the first such bounds.
- The genuinely new mathematical content would be T2. Before investing, do a feasibility computation: re-run Davenport's 1950 lemma with efficiency p² and the extra quadratic term (r/2)p²z² to see whether any θ > 0 improves λ = 5/6.

## Sources

- [Chow, arXiv 1409.4258](https://arxiv.org/abs/1409.4258)
- [Brady, arXiv 1509.04316](https://arxiv.org/abs/1509.04316)
- [Basak–Dong–Saettone–Zaharescu, arXiv 2608.08019](https://arxiv.org/abs/2608.08019)
- [Kawada–Wooley, arXiv 1001.2495](https://arxiv.org/abs/1001.2495)
- [Kawada–Wooley, arXiv 1004.2670](https://arxiv.org/abs/1004.2670)
- [Wooley, Sums of three cubes II, arXiv 1502.01944](https://arxiv.org/abs/1502.01944)
- [Parsell–Wooley, arXiv 1209.2740](https://arxiv.org/abs/1209.2740)
- [Lee, arXiv 1006.5142](https://arxiv.org/abs/1006.5142)
- [Wooley, ICM 2002, arXiv math/0304237](https://arxiv.org/abs/math/0304237)
- [Wooley, ICM 2014, arXiv 1404.3508](https://arxiv.org/abs/1404.3508)
- [Wooley, odd cubic Weyl sums, arXiv 1401.7152](https://arxiv.org/abs/1401.7152)
- [Wikipedia: Pollock's conjectures](https://en.wikipedia.org/wiki/Pollock%27s_conjectures)
- [Wikipedia: Sum of four cubes problem](https://en.wikipedia.org/wiki/Sum_of_four_cubes_problem)
- Ford, JLMS 61 (2000) 671–680 (not accessed)
