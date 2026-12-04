# Almost all n are sums of 4 tetrahedral numbers: literature and an elementary route

Notation:
- Q(x) = (x^3 - x)/6.
- f(α; X) = Σ_{X/2 < x ≤ X} e(α Q(x)) (or the full range [1, X]).
- N is the size of n, and P ≍ N^{1/3}.

**Network note.** Only arxiv.org was reachable. projecteuclid, ams.org, purdue.edu (Wooley's preprints), su.se, springer and de Gruyter were all blocked.
- Read directly: Kawada–Wooley arXiv 1004.2670 and 1001.2495, Parsell–Wooley 1209.2740, Wooley 1502.01944, Chow 1409.4258, Lee 1006.5142, Brady 1509.04316, Basak–Dong–Saettone–Zaharescu 2608.08019.
- Davenport 1939, Vaughan 1985/1986 and Brüdern 1991 are known only through those papers and search snippets. Each such statement is marked [secondary].
- Everything marked **[my calc]** is my own exponent bookkeeping. Check it before formalising.

---

## 1. Is "almost all n are sums of 4 tetrahedral numbers" in the literature?

**I found no paper that proves it, for tetrahedral numbers or for 4 values of a general cubic polynomial.** What exists:

- **Hua, polynomial summands:**
  - Math. Ann. 111 (1935) 622–628, for odd cubic f;
  - Amer. J. Math. 58 (1936) 553–562, "On Waring's problem with polynomial summands";
  - Proc. LMS (2) 43 (1937) 161–182, "On a generalized Waring problem";
  - J. Chinese Math. Soc. 2 (1940) 175–191, "On a generalized Waring problem II";
  - J. Indian Math. Soc. 4 (1940) 127–135, "On Waring's problem with cubic polynomial summands".

  These give G_3(f) ≤ 8 for every integer-valued cubic f (quoted in Brady §1 and BDSZ §1). Hua's classical "almost all" results for polynomial summands use the 2^{k-1}+1 = 5 variable Hua-lemma argument, i.e. exactly what you have already formalised. I could not verify an exact theorem number. A garbled snippet of Chou–Deng (Math. Comp. 66 (1997) 893–901) refers to "Hua's result that 'almost all' positive integers are expressible as …", citing Hua [15],[16]. The page was unreadable (ams.org blocked); it is most likely 5 summands, not 4.
- **Watson**, "Sums of eight values of a cubic polynomial", JLMS 27 (1952) 217–224: every n is a sum of at most 8 tetrahedral numbers (elementary).
- **Mit'kin** (Izv. Akad. Nauk SSSR; cited in Brady) defines G_n(f) and H_n(f); he conjectures G_3 = 7.
- **Brady**, "Sums of seven octahedral numbers", JLMS 93 (2016), arXiv 1509.04316: 7 values for a large class of odd cubics, which covers Q.
- **Computation:**
  - Salzer–Levine (Math. Comp. 1958): table up to 10^7.
  - Chou–Deng 1997: every 343867 < n < 4·10^10 is a sum of at most 4 tetrahedral numbers; 241 numbers need 5.
- **Related almost-all results for cubic polynomials, but different problems:**
  - Brüdern (cited in Wooley, ICM 2002, arXiv math/0304237): almost all values of an integral cubic polynomial are sums of 6 cubes.
  - Brüdern–Wooley: almost all φ(n) are a square plus 4 cubes.
- **Shifted cubes / real cubic polynomials:** Chow, "Sums of cubes with shifts", arXiv 1409.4258. His Lemma 2.3 is a diminishing-ranges fourth moment for **arbitrary real cubic polynomials** (ranges P and P^{4/5}, bound P^{9/5+ε}). This is the closest written-out source for the key lemma of the route below.

**Conclusion:** "almost all n are sums of 4 tetrahedral numbers" appears to be folklore-true but unpublished. Every ingredient below transfers from cubes.

---

## 2. Literature for cubes, and the most elementary proof

### 2.1 Results

| Year | Result | Method |
|---|---|---|
| Davenport, Acta Math. 71 (1939) 123–143 | almost all n are sums of 4 positive cubes; E_4(N) ≪ N^{29/30+ε} [secondary] | real and p-adic diminishing ranges give N_3(X) ≫ X^{13/15−ε} (Wooley 1502.01944, intro); plus Weyl and Bessel |
| Davenport, JLMS 25 (1950) 339–343 | N_3(X) ≫ X^{47/54−ε} | p-adic diminishing ranges |
| **Vaughan, "Sums of three cubes", Bull. LMS 17 (1985) 17–20** | N_3(X) ≫ X^{8/9−ε} | **purely real diminishing ranges, ranges P, P^{5/6}, P^{5/6}** (Chow 1409.4258 §2 "imitates Vaughan [10]", with h ≤ 3P^{1/2}) |
| Vaughan, J. reine angew. Math. 365 (1986) 122–170 | asymptotic formula for 8 cubes. Theorem 2: ∫_0^1 \|f\|^8 ≪ P^5 with no ε (quoted in Parsell–Wooley 1209.2740 §8). Minor arcs: ∫_m \|f\|^8 ≪ P^5 (log P)^{−γ}, "extremely delicate", relying on Hooley's Δ-function [secondary] | gives E_4 (asymptotic-formula version) ≪ N (log N)^{−ν}, ν > 0: Kawada–Wooley 1004.2670 eq. (1.3) with s = 4, k = 3 |
| Vaughan, Acta Math. 162 (1989) | smooth numbers; N_3 ≫ X^{11/12−ε} | smooth Weyl sums (Dickman, smooth numbers in APs) |
| Brüdern, Math. Proc. Camb. Phil. Soc. 109 (1991) | E_4(N) ≪ N^{37/42+ε}. Lee says "slightly smaller than N^{37/42}"; attribution to Brüdern 1991 is from memory | smooth / restricted variables |
| Kawada, Mathematika 43 (1996) 323–348, "On the sum of four cubes" | further four-cube results | |
| Wooley, Mathematika 47 (2000); arXiv 1502.01944 | N_3 ≫ X^{0.91709} | fractional moments of smooth Weyl sums |
| Brüdern–Wooley; Lee (arXiv 1006.5142) | almost all n = 3 cubes + a cube ≤ n^{5/36}; 2 cubes + 2 cubes ≤ n^θ, θ ≥ 192/869 | smooth numbers, primes p ≡ 2 (mod 3), several prunings |

### 2.2 Recommended route: Vaughan's 1985 real diminishing ranges, Weyl, Bessel

This uses no smooth numbers, no Dickman function, no primes in progressions, no Siegel–Walfisz, no Weil and no Hooley Δ. Every generating function is a Weyl sum over an interval, so the major-arc theory is the classical one you already have.

**Ranges.**
- P ≍ N^{1/3}; the large variables are x ∈ (P/2, P].
- R = P^{5/6}; the small variables are y ≤ R. (Any R = P^{θ} with 3/4 < θ ≤ 5/6 works in principle. The value 5/6 is Vaughan's, and it leaves the most room in the major arcs.)
- The representations used are F(α) = f(α;P)^2 · g(α)^2, where g(α) = Σ_{y≤R} e(αQ(y)).
- The main term is ≍ P^2 R^2 / N = P^{2/3}.

**Lemma A (Vaughan 1985 sixth moment, for Q).**

∫_0^1 |f(α;P)|^2 |g(α)|^4 dα ≪ P^{1+ε} R^2 = P^{8/3+ε}.

The diagonal-plus-ε bound is sharp, since 1 + 5/6 + 5/6 = 8/3 > 5/2. Proof chain, following Chow's Lemma 2.2/2.3 write-up of Vaughan:

1. **Diagonal x1 = y1.** This contributes P · ∫|g|^4 ≪ P R^{2+ε}. You already have Hua's fourth moment for Q.
2. **Off-diagonal.** Write x1 = x + h with h ≥ 1. Then Q(x+h) − Q(x) = h(3x^2+3xh+h^2−1)/6 ≥ hP^2/8. The right-hand side is at most ≍ R^3 = P^{5/2}, so h ≤ H ≍ R^3/P^2 = P^{1/2}. The off-diagonal count is ≤ ∫ G(α)|g(α)|^4, where G = Σ_{h≤H} Σ_x e(α(Q(x+h)−Q(x))).
3. **Bound on G** (Cauchy in h, then one Weyl difference). Δ_{h1}Δ_h Q(y) = h·h1·(y + (h+h1)/2), which is linear in y exactly as for cubes. Then

   G^2 ≪ H(HP + Σ_{u≤HP} d(u) min(P, ‖αu‖^{-1})),

   and for |α − a/q| ≤ q^{-2},

   G ≪ P^ε(P^{3/2} q^{-1/2} + P + P^{1/4} q^{1/2})   (Chow eq. (2.10)).

   This needs only the divisor bound and the standard reciprocal-sum lemma that is already inside your Weyl inequality.
4. **Dissection.** Use Dirichlet with T = P^{3/2}.
   - *Minor arcs* (P < q ≤ P^{3/2}): G ≪ P^{1+ε}, so the contribution is ≪ P^{1+ε}∫|g|^4 ≪ P^{1+ε}R^{2+ε}. This is fine.
   - *Major arcs* R(q,a) = {q ≤ P, |qα − a| ≤ P^{−3/2}}: here G ≪ P^{3/2+ε} q^{−1/2}. The remaining task is to bound Σ_q q^{−1/2} Σ_a ∫_{R(q,a)} |g|^4. **[my calc]** Split |g|^4 = |g|^2 · |g|^2:
     - bound one factor by Weyl: |g|^2 ≪ R^{2+ε}(q^{-1} + R^{-1} + qR^{-3})^{1/2};
     - bound the other with a Fejér majorant of the arc indicator: Σ_a ∫_{|β|≤δ} |g(a/q+β)|^2 ≪ qδ · #{y, y' ≤ R : q | Q(y) − Q(y'), |Q(y)−Q(y')| ≤ 1/δ}, with δ = q^{-1}P^{-3/2};
     - count with roots of the quadratic congruence h(3y^2+3yh+h^2−1)/6 ≡ 0 (mod q), at most q^ε·gcd(h,q) roots. The count is ≪ R + q^{−1/3}P^{1+ε} + q^{1/3}P^{1/2+ε}.

     Summing over q ≤ P gives a total ≪ R^3 + R^2P + … ≪ P^{8/3+ε}, which is just enough (R^2P = P^{8/3}). One could replace this step by Vaughan's Theorem 4.1 approximation (book, 2nd ed.), but then that theorem has to be formalised.

**Bessel step [my calc].**
- **Major arcs:** N0 = ∪{q ≤ L, |qα − a| ≤ L/N} with L = P^{2/3+η} (η > 0 small, e.g. 1/20).
- **Minor arcs** m = complement. On m, Dirichlet with T = N/L gives q > L, and Weyl gives sup_m |f(α;P)| ≪ P^{1+ε}L^{−1/4} = P^{5/6−η/4+ε}.
- **Minor-arc contribution:**
  - ∫_m |F|^2 ≤ sup_m|f|^2 · Lemma A ≪ P^{13/3 − η/2 + ε}.
  - By Bessel, the number of n ∈ (N/2, N] with |r_m(n)| > c·P^{2/3} is ≪ P^{13/3−η/2+ε}/P^{4/3} = N^{1 − η/6 + ε}.
- **Major arcs:** use the trivial approximation f = q^{−1}S(q,a)v(β) + O(q(1+N|β|)). The error is ≤ L = P^{2/3+η}, below the main size Pq^{−1/3} ≥ P^{7/9}.
  - Telescope F − F* into four terms.
  - Bound each by L^2 × (Lemma A), or by L^2 × explicit pruning sums Σ_q q·q^{−4/3}∫min(P,|β|^{−1/3})^4 dβ, etc.
  - All four are ≪ P^{4.12} < P^{13/3}. So ∫_{N0}|F − F*|^2 = o(N·P^{4/3}), and the same Bessel argument handles it.
- **What remains** is ∫_{N0} F* e(−nα) = S(n; L)·J(n) + small, with:
  - J(n) ≍ P^2R^2/N for n ∈ (N/2, N] (elementary);
  - S(n; L) ≥ c for most n (see below).

  So E(N) ≪ N^{1−δ}. For cubes the same bookkeeping gives E_4 ≪ N^{17/18+ε} if one could take L = P (wide arcs need Theorem 4.1). With trivial approximations one gets N^{1−η/6}.

**Singular series with 4 variables.**
- **Convergence.** With only Hua's bound |S(q,a)| ≪ q^{2/3+ε}, S(n) = Σ_q A(q,n) is **not** absolutely convergent, since Σ q·q^{−4/3} diverges. This was already the case with 5 variables, where Σ q^{−2/3} diverges.
- **Mean square instead of pointwise.**
  - Σ_{n≤N} |Σ_{L<q≤L'} A(q,n)|^2 ≪ (N + L'^2) Σ_{q>L} Σ_a |S(q,a)/q|^8, by the large sieve or orthogonality when L'^2 ≤ N.
  - The right side is ≪ N·L^{−2/3+ε}, because Σ_q q·q^{−8/3} converges.
  - So the requirement is: **|S(q,a)/q| ≪ q^{−θ} for some θ > 1/4.** Hua's θ = 1/3 − ε suffices.
- **Weil is not needed.**
  - Weil (|S(p,a)| ≤ 2√p) would give only A(p,n) ≪ 1/p, which is still not summable pointwise. Pointwise absolute convergence for Q would need Deligne (A(p,n) ≪ p^{−3/2} for the smooth threefold ΣQ(x_i) = n).
  - For cubes, pointwise convergence and S(n) ≫ 1 hold because S(p,a) is a sum of cubic Gauss sums: S(p,a) = 0 for p ≡ 2 (mod 3), and A(p,n) ≪ p^{−3/2} for p ≡ 1 (mod 3). Lee cites Vaughan's book §4.6 Ex. 3 for S(n) ≫ 1. **Q has no such structure.**
- **Lower bound for most n.** Write S(n) ≈ Π_p σ_p(n) with σ_p(n) = 1 + A(p,n) + Σ_{j≥2} A(p^j, n).
  - Large p: by Mordell's elementary bound |S(p,a)| ≤ 18^{1/6} p^{2/3} [my calc], |A(p,n)| ≤ 7p^{−1/3} < 1/2 for p > ~2600. For p ≥ 5, stationary phase gives |S(p^j,a)| ≤ 2p^{j/2} for j ≥ 2, since Q' = (3x^2−1)/6 has simple roots mod p. So Σ_{j≥2} is negligible.
  - Most n: E_n|A(p,n)|^2 ≪ p^{−5/3}, which is summable. Chebyshev then gives |Σ_p A(p,n)| + Σ_p |A(p,n)|^2 ≤ K for all but εN values of n, and so Π_{p>p0} σ_p(n) ≥ e^{−K'}.
  - Small p: σ_p(n) > 0 for every n, by surjectivity plus Hensel. For p = 2, 3, Q is surjective on Z_p (Brady, Lemma 2). For p ≥ 17, Cauchy–Davenport gives 4·(p−2)/3 − 3 ≥ p, so a nonsingular solution exists. Check 5 ≤ p ≤ 13 by computer. The finite product Π_{p≤p0} σ_p(n) ≥ c(p0) > 0.

**What does the restricted Weyl sum need on the major arcs?**
- In this route: nothing new. g is a Weyl sum over an interval [1, R], so you have f ≈ q^{−1}S(q,a)v_R(β) + O(q(1+R^3|β|)).
- In the smooth-number routes (Vaughan 1989, Wooley, Brüdern–Wooley, Lee): asymptotics for smooth numbers in short intervals and APs (Dickman ρ, Vaughan 1989 Lemma 5.4). The minicube papers also use primes p ≡ 2 (mod 3), i.e. Dirichlet's theorem / PNT in APs mod 3.
- In the Vaughan "x = p·y" variant: Σ_{p ~ M} 1/p from Chebyshev; the p ∤ q terms give S(q, a p^3) = S(q,a) for cubes. **This identity fails for Q**, since Q(px) ≠ p^3 Q(x).

---

## 3. Adapting to Q(x) = (x^3 − x)/6

| Step | Change for Q |
|---|---|
| Weyl inequality, Hua's 4th moment | already done (leading coefficient 1/6, period 6q) |
| Lemma A: diagonal reduction | identical. Q is increasing and Q(x+h) − Q(x) ≥ hx^2/2. Chow's Lemma 2.3 already does the 4-variable version for arbitrary real cubics |
| Lemma A: G bound | identical. The second difference is h·h1·(y + (h+h1)/2), and the linear term disappears after two differences |
| Lemma A: major arcs | count of q \| Q(y) − Q(y'): this needs root counts for h(3y^2+3yh+h^2−1)/6 ≡ 0 (mod q) instead of x^3 ≡ y^3. Slightly messier at 2 and 3 because of the /6. Bound ρ ≪ q^ε gcd(h, q)·C |
| Davenport / Brüdern p-adic iteration (x = p^j·u, needs cubing to be a bijection mod p, p ≡ 2 mod 3) | **does not transfer**: Q is not a permutation of Z/p for any p ≥ 5 (Q(0) = Q(1) = Q(−1) = 0), and Q(pu) is not p^3·(…). This is one more reason to use the real-ranges Vaughan 1985 version |
| Singular series | Gauss-sum structure lost. Use the mean-square-in-n argument with Hua's q^{−1/3+ε}: Mordell at primes, stationary phase at prime powers. No Weil, no Deligne. Local solubility: Q is surjective at 2 and 3; Cauchy–Davenport for p ≥ 17; computer check for 5–13 |
| Singular integral | ∫ v_P(β)^2 v_R(β)^2 e(−βn) dβ ≍ P^2R^2/N; elementary, as before |

---

## 4. Size of a formalisation, and the hardest lemma

These are rough estimates on top of your existing 5-variable development (Weyl, Hua 4th and 8th moments, Fejér major arcs, singular series via local densities, Chebyshev).

| Component | New Lean (lines, rough) |
|---|---|
| Lemma A: diagonal/off-diagonal split, H bound, G bound via Cauchy + Weyl differencing + divisor sum (much reusable from Weyl) | 800–1500 |
| Lemma A: Dirichlet dissection, minor arcs | 200–400 |
| Lemma A: major arcs (Fejér majorant, Σ_a∫\|g\|^2 identity, short-range congruence count, quadratic root counting mod q including 2 and 3) | 1200–2500 |
| Bessel with two ranges, L = P^{2/3+η}, four telescoped error terms, pruning sums | 1000–2000 |
| Singular series: 8th-power mean square, Hua/Mordell complete-sum bound if not already present (Mordell orbit counting + stationary phase at p^j + p = 2, 3) | 500 if the bound exists; 2000–3500 if not |
| Local solubility, Cauchy–Davenport, small-p computations, singular integral for mixed ranges | 500–1000 |
| **Total** | **~4k–9k lines** (one to a few person-months at your current pace) |

**Hardest single lemma: Lemma A**, ∫_0^1 |f(α;P)|^2 |g(α;P^{5/6})|^4 dα ≪ P^{8/3+ε}, and specifically its major-arc part. That part has to beat the trivial Q^4 bound by using the arithmetic structure of q | Q(y) − Q(y') together with the short β-range. The minor-arc part is a routine variant of Weyl's inequality.

A runner-up, if you do not already have |S(q,a)| ≪ q^{2/3+ε} for Q, is Hua's complete-sum bound (Mordell plus prime-power stationary phase).

Routes to avoid:
- Hooley-Δ log savings for the full eighth moment (Vaughan 1986), which is "extremely delicate".
- All smooth-number routes, which need Dickman and smooth numbers in APs.
