# Literature scan: sums of tetrahedral numbers T(x) = (x^3 - x)/6 (agent B)

Priorities, as revised by the user: (1) effective "all large n are sums of 7 (or 6)"; (2) the exact verified range; (3) what made seven cubes explicit and whether it transfers; (4) ideas for 6 terms.

**Network note.** These hosts were blocked in this session: link.springer.com, dl.acm.org, ams.org, msp.org, vadim.sdsu.edu, ramare-olivier.github.io, researchconnect.stonybrook.edu, export.arxiv.org. arxiv.org (PDF) and web search worked.

- **Read in full or in large part:** Brady (arXiv 1509.04316), Siksek (arXiv 1505.00647), Basak–Dong–Saettone–Zaharescu (arXiv 2608.08019).
- **Known only from search snippets or abstracts:** everything else. Each such item is marked [snippet] or [memory].

---

## 1. Status of "7" and "6" for tetrahedral numbers

### Brady's Theorem 1 already covers tetrahedral numbers, but its constant is not explicit

- **Source:** Z. Brady, *Sums of seven octahedral numbers*, J. London Math. Soc. 93 (2016), [arXiv:1509.04316](https://arxiv.org/abs/1509.04316) (read).
- **Theorem 1:** if f is an odd cubic integer-valued polynomial, takes at least two values mod every prime, and is not of the form x^3 + 6kx, then every n above an *effectively computable constant depending on f* is a sum of seven positive values of f.
  - T(x) = (x^3 - x)/6 is odd, so it qualifies (a = 1, c = 0).
  - The theorem is effective in principle. Nobody, Brady included, has computed the constant for tetrahedral numbers; I found no follow-up paper that does.
- **Theorem 2** (a(x^3-x)/6 + b(x^2-x)/2 + cx, surjective on Z_p, with v_p(a) ≤ v_p(2b)) also covers T.
- **Lemma 2** (Brady): T is surjective Z_p → Z_p for **both p = 2 and p = 3**, because v_p(gcd(a/6, b/2)) = v_p(1/6) ≠ 0.
  - This is exactly the "shortcut" situation Brady uses for octahedral numbers in Section 5, Theorem 3: every n > e^{10^7} is a sum of 7 octahedral numbers. The octahedral polynomial is likewise surjective at 2 and 3.
  - That proof needs only **one** ternary form. His explicit Theorem 4 is purely about the form: if m, m′ > e^{6.6·10^6}, m, m′ ≡ ±2 (mod 5), m ≡ 3 (mod 4), m′ ≡ 2 (mod 4), then one of m, m′ is primitively represented by 83x² + 91y² + 99z².

**My check: the Section 5 proof transfers to T almost verbatim.**

- The identity is T(A+x) + T(A−x) = 2T(A) + A x². This gives

  n − 2T(83t) − 2T(91t) − 2T(99t) − T(u) = t·(83x² + 91y² + 99z²), with t = 2^a 3^b chosen ≡ ±2 (mod 5).
- **Mod 5:** T(x) ≡ x³ − x takes only the values {0, 1, −1}. With t ≡ ±2 (mod 5) one can always arrange m ≡ ±2 (mod 5). I checked all five residues of n.
- **Mod 4t and 4t + 4t:** surjectivity mod 2^a 3^b gives the conditions m ≡ 3 (mod 4) and m′ ≡ 2 (mod 4).
- **Size of u:** the nonzero values ±1 mod 5 have only one preimage each, whereas the octahedral case has two. So u can only be bounded by about 120t, not Brady's 144t-type bound. Even so, T(120t) ≈ 2.9·10^5 t³, which is below the capacity 83³ t³ ≈ 5.7·10^5 t³, so the inequalities should still close. The constants 172/174 may need retuning, or a form with slightly larger coefficients.
- **Positivity** is easier than in the octahedral case, because T(x) ≥ 0 for x ≥ −1.
- **Expected result:** "every n > roughly e^{10^7} is a sum of ≤ 7 tetrahedral numbers", using Brady's Theorem 4 unchanged. This is a few pages of careful bookkeeping and would be publishable as a note. It does **not** reach "all n": 4.7e20 is about e^{47}, far below e^{10^7}.
- **Where the size of the bound comes from:**
  - Linnik's ergodic method, made explicit in Brady's Section 6. A non-backtracking-walk computation over the quaternion "good vertices" for r = 83·91·99 takes about 2 hours, with code walk.cpp on arXiv.
  - A Siegel–Tatuzawa–Hoffstein lower bound, Brady's Lemma 10, for primitive representations as sums of three squares. This holds for at least one of two numbers with different squarefree parts, which is how the Siegel zero is avoided effectively.
  - Brady reduced the dependence from doubly exponential to singly exponential in the discriminant.

### Other results

- **Watson 1952** ("Sums of eight values of a cubic polynomial", JLMS 27): every n is a sum of ≤ 8 tetrahedral numbers. Elementary. [cited in Brady]
- **Hua (1935, 1940):** G_3(f) ≤ 8 for every cubic f.
- **Mit′kin:** H_n = G_n for n ≥ 4; he conjectures G_3 = 7. Mit′kin's example 2(x³−x)/3 + x² has H_3 = 7, so "7" is sharp for general cubics but not for T. [from Brady §1]
- **Chou–Deng**, *Decomposing 40 billion integers by four tetrahedral numbers*, Math. Comp. 66 (1997) 893–901. [snippet] Every 343867 < n < 4·10^10 is a sum of ≤ 4. A search snippet claims this paper states that "the circle method in explicit form shows all sufficiently large integers are sums of at most seven tetrahedral numbers"; I could not read it (ams.org blocked). It is probably a paraphrase of Watson/Hua/Linnik-type statements, not a new explicit bound.
- **Salzer–Levine** (Math. Comp. 1958): table up to 10^7 of non-sums of 4. These are the 241 exceptions, largest 343867. [snippet]
- **Ponomarenko**, *Pollock's Generalized Tetrahedral Numbers Conjecture* (Amer. Math. Monthly; ResearchGate blocked) [snippet]. Signed/generalized indices give every integer as a sum of ≤ 4 *generalized* tetrahedral numbers. Lycan–Ponomarenko study sums of two. M. M. Ahmed ([arXiv:1904.02787](https://arxiv.org/abs/1904.02787)) [snippet]: every integer is an integer combination of 4 tetrahedral numbers. **Not relevant** to sums with nonnegative arguments.
- **"Almost all n are sums of 4 tetrahedral numbers":** I found no such paper. For cubes the analogue is Davenport (1939) / Vaughan / Brüdern–Wooley. The circle method should transfer to T, but this was deprioritised.

### Verified computational range (priority 2)

- **"Efficient Algorithms for Decomposing Integers as Sums of Few Tetrahedral Numbers"**, Springer LNCS chapter, DOI [10.1007/978-3-031-63021-7_20](https://link.springer.com/chapter/10.1007/978-3-031-63021-7_20), 2024 (COCOON/FAW-type venue). [snippet only: Springer and ACM are blocked; authors not retrieved]
  - States that **Pollock's conjecture (≤ 5) holds for all n ≤ 4.71·10^20**, improving the earlier 3.77·10^15.
  - Its deterministic algorithm checks [1, ℓ] in O(ℓ) time and O(ℓ^{2/3}) space. Its guarantee assumes an auxiliary conjecture on [1, ℓ] plus Pollock's on [1, ℓ], and both are said to be checkable in O(ℓ).
  - So the 4.71e20 claim is for "≤ 5", presumably established by that self-checking procedure.
  - It also gives a randomized ≤ 8 decomposition in O(log³n / log log n) under ERH.
- **The ≤ 4 statement** (no exceptions above 343867) is verified only to 4·10^10 (Chou–Deng 1997), possibly further in later work I could not access.
- **Recommendation:** fetch the Springer chapter from a network that allows it, to pin down authors and exactly what was certified.

---

## 2. Seven cubes: what made it explicit, and does it transfer? (priority 3)

Source: Siksek, *Every integer greater than 454 is the sum of at most seven positive cubes*, Algebra & Number Theory 10 (2016), [arXiv:1505.00647](https://arxiv.org/abs/1505.00647) (read §1–5).

**History, per Siksek:**
- Linnik 1943 proved the result ineffectively; Watson 1951 gave a simpler, still ineffective proof.
- McCurley 1984 made it effective: n > exp(exp(13.94)).
- Ramaré improved this to exp(205000) (2005) and then exp(524) (2007). The method uses Watson's approach plus explicit density / zero-free-region estimates for Dirichlet L-functions. I could not read Ramaré's paper because the host was blocked.
- Deshouillers–Hennecart–Landreau (2000) plus a greedy-algorithm lemma cover up to exp(78.7).
- Boklan–Elkies and Elkies handle n ≡ 0, 2 (mod 4).

**Siksek's key lemma (Lemma 2.1)** is elementary:
- Take m squarefree, with 3 | m and every prime of m/3 ≡ 5 (mod 6), so cubing is a bijection mod m.
- Use the identity (r+1+x)³ + (r−x)³ + … (three pairs, m = 6r+3) = m·(r²+r+1 + Σ(x²+x)).
- **Gauss's three-triangular-numbers theorem** then represents every admissible k, with no ternary-form theory at all.
- What remains is the condition that the cube root t of N/8 mod m lies in a short interval [εm, δm).
- He then runs a huge sieve over many moduli m ∈ [2.63, 2.92]·K^{1/3}, using a CRT "bad set" and a tower algorithm (about 31,000 CPU hours). The sieve shows that no N in each range (0.9K, K] fails, by proving that the bad set clusters near aM/q, which would force N to be a perfect cube.
- **This needs an analytic cap** (Ramaré's exp(524)). The method checks finitely many dyadic-type ranges: 4227 of them.

**Transfer to tetrahedral numbers:**

- *Ramaré/Watson route: blocked.* Brady §1 notes that Watson's trick (u ≡ 0 mod r ⇒ u³ ≡ 0 mod r³) has no analogue, because T is surjective only mod 2^a 3^b. So the only explicit analytic cap available is the Brady/Linnik one, about e^{10^7}.
- *Siksek's lemma: transfers well.* I worked this out and checked it numerically.
  - The half-integer-centre identity is

    **T(r+1+x) + T(r−x) = (m³−m)/24 + m·x(x+1)/2, with m = 2r+1.**
  - Hence, by Gauss's Eureka theorem, **n is a sum of ≤ 7 tetrahedral numbers whenever there exist an odd m ≥ 1 and u ≥ 0 such that**

    **m | n − T(u) and 0 ≤ (n − T(u) − (m³−m)/8)/m ≤ (m+1)(m+3)/8.**
  - The congruence simplifies because (m³−m)/8 ≡ 0 (mod m). All arguments are ≥ −1, and T(−1) = T(0) = T(1) = 0.
  - Equivalently: **some N = n − T(u) has an odd divisor m with (m³−m)/8 ≤ N ≤ (m³−m)/8 + m(m+1)(m+3)/8**, i.e. a divisor in the window about [(4N)^{1/3}, (8N)^{1/3}].
  - The integer-centre variant gives a second window: A | N with A³−A ≤ N ≤ A³−A + A(A+1)², with the cofactor not of the form 4^a(8b+7). Using universal weighted triangular forms such as t_x + t_y + z² gives further windows.
  - **Numerics** (my script `/tmp/claude-0/-home-user-algebra/2a411d7f-d59b-567a-9c91-a4a3240d6102/scratchpad/crit.py`):
    - Below 10^5 the odd-m criterion alone fails for 485 values, the largest 95737.
    - It failed for none of 3000 consecutive n starting at 10^5, 10^6, 10^7, 10^8 and 10^9.
    - Heuristically, the number of solutions grows like n^{1/3} divided by a power of log, so failures should stop. With the integer-centre window added, the last failure is presumably lower still (not computed).
  - **What does not transfer:** Siksek's *sieve* step. He uses the uniqueness of cube roots mod m to build a CRT bad set, and the "near aM/q ⇒ N is a cube" contradiction. For T, roots mod m are not unique, and T is not a bijection modulo any prime ≥ 5. A tetrahedral Siksek-type sieve would have to handle multivalued roots. In any case the range up to e^{10^7} is far too large: Siksek's ranges went up to exp(524) only.

---

## 3. Effective Linnik / Duke–Schulze-Pillot for ternary forms

- **Duke–Schulze-Pillot (1990):** every sufficiently large integer that is locally (primitively) represented and not spinor-exceptional is represented. This is **ineffective** because of a possible Siegel zero. [snippets: Duke's preprint, Hanke survey]
- **Effective only under GRH:** Ono–Soundararajan (Ramanujan's form x² + y² + 10z²: all eligible odd n > 2719) [memory]; Kane (forms with theta series in Kohnen's plus space) [snippet]; Rouse ([arXiv:1111.0979](https://arxiv.org/abs/1111.0979), GRH for three of Kaplansky's ternaries) [abstract].
  - **Lead (conditional):** under GRH, a Brady-type argument for T with a suitable diagonal form should give a threshold of moderate size, perhaps ≤ 10^20. Combined with the 4.7e20 verification, that would prove "7 for all n assuming GRH". This would be a real theorem: conditional, but fully checkable.
- **Unconditional route:** use Brady's "one of m, m′" Siegel–Tatuzawa trick, which allows at most one exceptional discriminant. In principle it can be combined with an *explicit* Duke/Iwaniec subconvexity bound instead of Linnik's ergodic method. Explicit Iwaniec–Duke constants are not available off the shelf, and the result would still be astronomically large. Not promising for "all n".
- **Regular forms (Jagy–Kaplansky–Schiemann, 913 regular ternaries) and class-number-one genera:** these avoid analytic input completely.
  - The catch is that the Linnik/Brady scheme needs the form's coefficients to be **large** (≥ ~ 26 relative to the modulus scale): the 7th term T(u) has u up to about (period)·t, so T(u) is about 10^4–10^5 t³, while the capacity of the form is about (min coefficient)³ t³. Regular diagonal forms have tiny coefficients.
  - The half-integer trick above escapes this by letting m vary over **all** odd numbers, not just 2^a 3^b. The price is that T(u) ≡ n (mod m) is no longer guaranteed, which becomes the divisor-in-window problem.

---

## 4. The Basak–Dong–Saettone–Zaharescu technique (arXiv 2608.08019, Aug 2026)

Source: [arXiv:2608.08019](https://arxiv.org/abs/2608.08019) (read intro and §9).

- They prove Pollock's icosahedral and dodecahedral conjectures, in corrected form (15 and 22 terms).
- **Key step:** an explicit "**8** terms for all m ≥ 10^36" via a Linnik-type identity:
  - six terms g(x+a+1) + g(x−a) + … reduce to a cubic in x plus a linear factor times a **sum of three triangular numbers** (Gauss: unconditional);
  - **two** extra terms g(ℓ) + g(r) fix the residue mod a prime p ≡ 1 (mod 6) of size about m^{1/3};
  - ℓ and r are found as points in a box on the curve g(ℓ) + g(r) ≡ c (mod p), using the **Bombieri–Weil** exponential-sum bound (explicit: error ≤ 6.0003 √p log²p);
  - primes in [1.54, 1.62]·m^{1/3} come from explicit Ramaré–Rumely bounds.
- **For tetrahedral numbers** this machinery reproduces "8" (already known, Watson). **It is, however, the template for an explicit, essentially elementary proof**: Weil's bound plus explicit primes in APs, with no Siegel zeros and no ternary-form theory.
- **To get 7** one would need the single term T(u) ≡ c (mod p) with u in a short box. That has density about 2/3 in c, so it fails for a positive proportion of p. One must then show that among the many primes p in the window, some prime has c(n, p) in the image with a small root. The condition "c(n, p) ∈ T(box) mod p" is a character-sum/Chebotarev-type condition varying with p, a Bombieri–Vinogradov-type average over p for a fixed n. Plausible but genuinely hard. With p replaced by general odd m, it is exactly the divisor problem in §2.

---

## 5. Ideas for 6 terms (priority 4)

- **No literature.** The cube analogue (every large n is a sum of 6 cubes) is a famous open problem, and G(3) ≤ 7 remains the best result. Six tetrahedral numbers for all large n is therefore at the frontier.
- **Elementary sufficient condition** from the identity above, using six terms with no 7th: n is a sum of 6 tetrahedral numbers if **n has an odd divisor m with (m³−m)/8 ≤ n ≤ (m³−m)/8 + m(m+1)(m+3)/8**. With integer centres: a divisor A with n/A − (A²−1) a sum of three squares, ≤ (A+1)². Mixed or unequal centres give ternary forms c₁x² + c₂y² + c₃z² whose coefficients grow with n.
  - Most n fail this: 17568 of n < 20000 fail the odd-divisor version. Ford's theorem on divisors in (y, 2y] shows the density of such n tends to 0.
  - So a 6-term proof needs genuinely new input, such as the full circle method with 6 cubic variables, which is beyond current technology for cubes.
- **Realistic 6-term targets:** "almost all n are sums of 4 (hence 6)" via Davenport/Vaughan-type circle-method arguments; or 6 for n in special classes, e.g. n having a divisor in the window, the analogue of Boklan–Elkies for residue classes.

---

## 6. Assessment table

| Idea | Gives | Effective? | Elementary? | Effort |
|---|---|---|---|---|
| Brady §5 redone for T (form 83x² + 91y² + 99z², t = 2^a 3^b) | 7 for n > ~e^{10^7} | yes | no (Linnik ergodic + Siegel–Tatuzawa), but Brady already did the hard part | low–medium |
| Same with GRH-effective ternary bounds (Ono–Sound./Kane style) | 7 for n > (hopefully ≤ 10^20), hence all n under GRH with the 4.7e20 computation | conditional | analytic | medium–high |
| Half-integer-centre identity + Gauss (Siksek Lemma 2.1 analogue) | elementary criterion: N = n − T(u) has an odd divisor in [(4N)^{1/3}, (8N)^{1/3}] | an exact criterion, checkable per n | **fully elementary** | criterion trivial; proving it for all n is a divisors-in-intervals problem for a cubic sequence (hard, sieve/Hooley-type) |
| BDSZ Weil-bound method | 8 for n ≥ ~10^36 (redundant for T) | yes | Weil + explicit primes in APs | medium; template for 7 if a "single-term" average over primes can be done |
| Siksek-type sieve over many moduli | would finish a bounded range | yes | elementary + huge computation | the range up to e^{10^7} is infeasible, and roots mod m are not unique |
| 6 terms | open (cube analogue open) | n/a | n/a | out of reach |

**Most promising lead.** Pair (a) an easy, publishable *explicit* 7-term theorem (Brady §5 adapted, about e^{10^7}) with (b) the elementary half-integer/Gauss criterion: "∃u, odd m | n − T(u) in the cube-root window". The criterion converts the remaining problem into showing that the polynomial sequence n − T(u), u ≤ ~1.8 n^{1/3}, always contains a value with a divisor in a fixed multiplicative window. This could be attacked unconditionally by:
- a lower-bound sieve, counting Σ_m ρ_n(m)·(#u in window)/m, where ρ_n(m) is the number of roots of T(u) ≡ n (mod m);
- equidistribution of roots of the cubic congruence T(u) ≡ n (mod m), in the style of Hooley / Duke–Friedlander–Iwaniec, but for a cubic and for fixed n, which is the hard part.

Under GRH, replacing Linnik with an effective ternary-form bound is the most realistic route to "7 for all n" (conditional).
