# A power saving for four tetrahedral numbers

*Note for an analytic number theorist. Q(x) = (x³ − x)/6; E₄(X) = #{n ≤ X : n is not a sum of at most four Q(x), x ≥ 0}.*

## Theorem (paper proof; one external input, Deligne's Weil I)

For every ε > 0, **E₄(X) ≪_ε X^{1 − 2/375 + ε}**. The constants are effective (computable, astronomically large).

**Closest prior results.** For cubic polynomial summands, Hua's lemma gives E₅ ≪ N^{1−δ} (folklore), and Hua proved G₃(f) ≤ 8. Brady (2016, Thm 1) proves every large n is a sum of 7 tetrahedral numbers. For four tetrahedral numbers the only candidate is a 1940 "almost all" result of Hua, cited by Salzer–Levine (1958) and **not yet consulted**; see §6.

**The idea specific to Q.** For p ∤ 6D(n), with D(n) = n(243n² − 4)(243n² − 16), the affine threefold V_n : Σ_{i≤4}(x_i³ − x_i) = 6n is smooth with a smooth (Fermat) cubic surface at infinity. So Deligne gives |N_p(n) − p³| ≤ 10p^{3/2} + 8p. Two consequences:
- the singular series is absolutely convergent;
- the singular series is ≥ c(log log n)^{−34} for **every** n.

This removes the only step of the four-term circle method that loses every power. The vanishing S(q,a) = 0 for 3 | q or 8 | q (proved in Lean) leaves no 3-adic factor, and a fixed 2-adic one.

## 1. Where the existing proof loses the power

Read backwards from `AlmostFour → window_four → (err_final, SS4_most_uniform → LD4_lower_uniform)`. The window is [t³⁰, (4/3)t³⁰), with X ≍ t³⁰ and w = t^{1/600}.

| Step | Exact inequality | Size | Cutoff dependence | Power saving? |
|---|---|---|---|---|
| `err_final` | Σ_{n<N}‖E(n)‖² ≤ M·w^{25104} = M·t^{41.84} | target t⁴² = J₀²·t³⁰ | M absolute (effective, from `tauK`) | **yes: t^{−0.16}** |
| `errM_le` | ‖R_w − SS4_t·J‖ ≤ t³·E_apx(t)/4 = t^{3.78+o(1)} | vs c·J₀ ≍ c·t⁶ | none | yes, if c ≥ t^{−2.2} |
| `J0_le` | J ≥ J₀ = t⁶/640 | | none | — |
| `LD4_lower_uniform` | LD(M₁, n) ≥ c = 1/(6·m₀(Q₂)³), where m₀ = ∏_{5≤p≤Q₂} p = e^{(1+o(1))Q₂} | | **exponential in Q₂** | **loses** |
| `SS4_most_uniform` | #{‖SS4_t‖ < c/4} ≤ 4(H·Tl₄(Q₂,t) + t⁶/2) + (16/c²)(H·Tl₄(k,t) + t⁶/2); needs k·(Q₂!)^k ≤ t | Tl₄(Q,·) ≪ Q^{−σ}, σ < 3/10 (Rankin on g₄) | Q₂, k | **loses** |

**The first loss.** The error term keeps t^{−0.16}. The singular-series step loses because the lower bound c is exponentially small in Q₂, while the tail is only a power of Q₂.
- For a power saving one needs Q₂ ≥ t^{η}. Then 1/c² = e^{6Q₂} is superpolynomial.
- On top of that, the modulus M₁ = (Q₂!)^k ≤ t forces Q₂ ≪ log log t.
- The proved exceptional count is therefore t³⁰·(log log t)^{−0.29}: no power.

The quantifier change "∀ε ∃t₀(ε)" is the symptom. The cause is that the main-term lower bound is only proved in mean square, with an exponentially bad constant.

**What is needed.** In each window, ‖SS4_t(n)‖ ≥ t^{−η} for **all** n, for some η < 0.08. Then no n is lost to the singular series. The window count becomes ≤ C·t^{29.84+2η} (`window_power`, Lean).

## 2. The elementary repair (step 2) fails, and why

Orthogonality plus the one-variable Weil bound give |N_p(n) − p³| ≤ (p − 1)(2√p)⁴/p ≤ 16p² for all n. The computed maximum of |N_p − p³|/p² is 2.8 (p ≤ 113). There are at most 16 affine singular points. Hensel then gives σ_p(n) ≥ 1 − 17/p, and σ_p(n) ≥ 0.56 for all p ≥ 5 and all n (computed).

So ∏_{p≤Y} σ_p ≫ (log Y)^{−17}, but this cannot be compared with SS4_t = Σ_{q≤t} A_q:
- The comparison needs an Euler product over a modulus ≤ t (forcing Y ≪ log t).
- The remaining denominators q with a prime factor p ∈ (Y, t] have A_p(n) of size up to 16/p pointwise, and ≍ p^{−1} in mean square.
- Their mean-square contribution is ≍ H·Y^{−2/3}: logarithmic, not a power.

**Obstruction.** Σ_{Y<p≤t} A_p(n) needs pointwise |A_p| ≪ p^{−1−θ}. Elementary means give only p^{−1}.

## 3. The geometric input (step 3): verified

**(a) At infinity.** At X₀ = 0 the threefold becomes ΣX_i³ = 0 in P³, which is smooth for p ∤ 3. The projective closure has no singular point at infinity: ∂F/∂X_i = 3X_i² there.

**(b) Affine singular points.** ∇ = 0 ⇔ 3x_i² = 1 for all i. Over F̄_p, x_i = ε_i/√3 and x_i³ − x_i = −(2/3)x_i. So the point lies on V_n iff 6n = −2s/(3√3), with s = Σε_i ∈ {0, ±2, ±4}. That is, 972n² = 4s², i.e. 243n² = s². Bad primes p > 3 therefore divide D(n). This was checked against exhaustive counts for p ≤ 113.

**(c) Deligne.** For p ∤ 6D(n):
- V̄_n is a smooth cubic threefold, with b₃ = 10 and H² = H⁴ = Tate classes;
- S is a smooth cubic surface, with #S = 1 + a·p + p² and |a| ≤ 7.

So N_p = #V̄ − #S = p³ + (1 − a)p − Tr(F | H³), giving **|N_p − p³| ≤ 10p^{3/2} + 8p** (max observed ratio 0.67). Hence |A_p(n)| ≤ 18p^{−3/2}.

**(d) Prime powers.** All F_p-points are nonsingular, so N(p^j) = p^{3(j−1)}N(p) and A_{p^j}(n) = 0 for j ≥ 2 (checked p = 5, 7). At bad p, use the Lean bound q·|S(q,a)|⁴ ≤ 8τ(q)⁴q^{−1/3}, i.e. |A_{p^j}| ≤ 8(j+1)⁴p^{−j/3}. Also A_{3^j} = 0, and A_{2^j} = 0 for j ≥ 3; σ₂(n) ∈ {15/16, 19/16}.

## 4. Pointwise singular series and the exponent

By multiplicativity (`Aq4_mul`, for gcd(6q₁, q₂) = 1), 𝔖(n) = Σ_q A_q(n) converges absolutely and equals ∏_p σ_p(n). Moreover SS4_t(n) = 𝔖(n) − Σ_{q>t} A_q(n) **exactly**, so no Euler-product/denominator identification is needed.

**Tail (Rankin, σ = 1/6).** Σ_{q>t}|A_q| ≤ t^{−1/6}·C₂·∏_{good}(1 + 18p^{−4/3})·∏_{p|D(n)}(1 + Σ_j 8(j+1)⁴p^{−j/6}).
- Split the bad primes at a large constant P₁. The last product is ≤ C(P₁)·exp(260·ω(D)·P₁^{−1/6}) = n^{o(1)}.
- So the tail is ≤ t^{−1/6+o(1)} for every n in the window.

**Lower bound.**
- σ₃ = 1 and σ₂ ≥ 15/16.
- σ_p ≥ 0.56 for 5 ≤ p < 200, and the product over 5 ≤ p < 200 of the minima is ≥ 0.2256.
- Good p ≥ 200 contribute ∏(1 − 18p^{−3/2}) ≥ c > 0.
- Bad p ≥ 200 contribute ∏_{p|D(n)}(1 − 17/p) ≫ (log log n)^{−34}.

Hence SS4_t(n) ≥ c₁(log log t)^{−34} − t^{−1/6+o(1)} ≥ t^{−η} for every n in the window, for any η > 0 and t ≥ t₀(η).

**Assembly.** Apply `window_power` (Lean) with k ≥ 1. The exceptions in [t³⁰, (4/3)t³⁰) number ≤ C·t^{29.84+2k/600}. Take windows t_{j+1} = ⌈(4/3)^{1/30}t_j⌉: they cover all large n, and the counts form a geometric sum. So

E₄(X) ≪ X^{1 − (96 − 2k)/18000}, for every k ≥ 1, i.e. **δ = 2/375 − ε**.

## 5. Status: what is proved where

| Part | Status |
|---|---|
| `err_final` | Lean |
| `window_bad` | Lean |
| `window_power` | Lean (all n-uniform reductions) |
| Pointwise SS4 lower bound | **paper**; uses Deligne (Weil I) and Weil 1948. Small-prime numerics are a finite computation that should be certified before claiming them |

The 2/375 is limited by the slack in the Lean error exponent (25104/600 = 41.84), not by the method.

**Pointwise consequence.** Every interval [X, X + X^{1−δ}] contains a sum of four tetrahedral numbers.

The proof does **not** control exceptions inside specific translates n − Q(a) − Q(b) − Q(c). Seven terms would need E₄ smaller than the number of three-term sums, and only ≫ X^{13/15} is proved for those.

## 6. Literature

Verdict of the audit (`priority_E4.md`): **no readable published theorem implies E₄ ≪ X^{1−δ} for Q, or even E₄ = o(X).**

| Source | What it gives for Q |
|---|---|
| Kawada–Wooley (arXiv 1001.2495), Thms 1.1/7.1 | Bootstrap E_s → E_{s+1} only. Condition (7.2) fails for B = {Q(x)}, A = three-term sums. Thm 1.3 is for subsets of cubes |
| Kawada–Wooley (arXiv 1004.2670) | Pure k-th powers only |
| Brady (arXiv 1509.04316), Thm 1 | 7 for large n; no almost-all statement |
| Ford, JLMS 61 (2000) | Abstract only, not read; no s = 4 exceptional-set statement found |
| Recent arXiv tetrahedral papers (Basak et al. 2608.08019; Dong–Nguyen–Zaharescu 2608.03309, Remark 2.6) | No almost-all result for tetrahedral numbers |

**Caveat.** Salzer–Levine, Math. Comp. 12 (1958) 141–144, attribute to Hua (their refs [15], [16], probably J. Indian Math. Soc. 4 (1940) and/or C. R. Acad. Sci. 210 (1940)) the result that "almost all" positive integers are expressible, most likely as sums of four tetrahedral numbers. Those sources were unreachable. Until they are read:
- **E₄ = o(X) should not be claimed as new.**
- Whether Hua had a power saving is unknown. A Davenport-1939-type argument could give one; Hua's 1940 tools (no Deligne, no pointwise bound for the singular series) make a uniform lower bound for it unlikely, but this is inference.
- Suggested wording: *"No explicit power-saving bound for E₄ for tetrahedral numbers is known to us; Salzer–Levine (1958) attribute an almost-all result to Hua, which we could not consult."*


## Question for the professor

Is a pointwise lower bound 𝔖(n) ≫ (log log n)^{−A} via Deligne for the threefold Σ(x_i³ − x_i) = c standard for four-variable *inhomogeneous* cubic problems? And does any published exceptional-set theorem (e.g. Kawada–Wooley's Davenport method) already apply to integer-valued cubics with this input, giving a better δ?
