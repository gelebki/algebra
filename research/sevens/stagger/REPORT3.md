# Round 3: three free tetrahedral terms and the direct two-square count

**Status labels.**

| Label | Meaning |
|---|---|
| [Lean] | kernel-checked |
| [paper] | written proof |
| [paper-cited] | proof relying on a cited standard theorem, whose hypotheses are checked here |
| [comp] | exact computation; scripts in this directory |
| [heur] | heuristic |

## Decision

**No.** The freedom of three independent tetrahedral terms does **not** give a route to positivity that the sieve could not reach.

**What it does buy.**
1. The weight r₂(K) gives an *exact* representation count. There is no sieve parity loss, and the needed weight χ₄ is completely multiplicative, hence well-factorable for free.
2. The congruence variety Q(u)+Q(v)+Q(w) ≡ n (mod r) is a smooth cubic surface. Its nontrivial twisted sums are O(p) for every twist (§3), so the controlled divisor range d ≤ K^{1/4−ε} is rigorously available (level R^{1/2}).

**What blocks it.**
- **Additive form.** Averaged over r, the count is a 6-variable problem at exactly the critical mean-value point: the "six cubes" diagonal.
- **Divisor form.** Positivity reduces to the middle range K^{1/4} < d < K^{1/2} of a χ₄-twisted divisor sum.
  - Its true size is tiny: ≤ 0.06 of the controlled part in all experiments.
  - Its only available bound is trivial and grows like log K. It already exceeds the controlled part at R ≈ 400 and would exceed it about 6-fold at n = 6·10²⁶.

**No new representation theorem is obtained.**

## 1. Exact algebra

**[Lean]** `Tetrahedral.seven_of_three_free` (lean/Proofs/Stagger.lean):

> n = Q(u) + Q(v) + Q(w) + 4Q(r) + r(x² + y²), with x, y ≤ r and u, v, w ≥ 0 arbitrary ⇒ n is a sum of at most 7 tetrahedral numbers.

- Q(t) = C(t+1, 3), so Q(0) = Q(1) = 0, and zero terms are dropped.
- The seven terms are Q(r ± x), Q(r ± y), Q(u), Q(v), Q(w). The only endpoint conditions are x, y ≤ r.
- `seven_of_centres'` re-derives the free-centre theorem as the case u = c + z, v = c − z with z ≤ c.
- **The parity link u ≡ v (mod 2) is gone**: u and v are arbitrary.
- Axioms: [propext, Classical.choice, Quot.sound]. Compile: 3.6 s, 1.5 GB.

**The count.** Since 4Q(r) = 2r(r²−1)/3 ≡ 0 (mod r) for 3 ∤ r, the quantity counted is

N_r(n) = Σ_{u,v,w ≥ 0, 0 < M ≤ r³, r | M} r₂(M/r),   M = n − 4Q(r) − Q(u) − Q(v) − Q(w).

**The K ≡ 1 (mod 4) subfamily** [paper + comp]:
- Q(t) mod 4 over t mod 8 is 0, 0, 1, 0, 2, 0, 3, 0, so T = Q(u)+Q(v)+Q(w) mod 4 has distribution (11, 7, 7, 7)/32.
- K ≡ 1 (mod 4) ⇔ T ≡ n′ − r (mod 4), where n′ = n − 4Q(r).
- So the subfamily has density **exactly 7/32 or 11/32 for every n**. Measured: 0.219 and 0.343.

## 2. The two attacks: scaling first

Throughout, R = n^{1/3}, r ≍ R, u, v, w ≲ 1.8R, and x, y ≤ r.
- **Fixed r:** main term ≍ R² (5 variables, target size R³).
- **Sum over a window of r:** main term ≍ R³.

### 2.1 Additive attack

**Setup.** N_r = ∫₀¹ f(α)³·g(rα)²·e(−n′α) dα, where f(α) = Σ_u e(αQ(u)) and g(β) = Σ_{|x|≤r} e(βx²), with a disc cut-off.

**Fixed r.**
- ∫|f|⁶ ≥ c·R³ (diagonal), and ∫|g(rα)|⁴ = ∫|g|⁴ ≍ R² log R (r is an integer).
- Any Cauchy–Schwarz split is therefore ≥ R^{3/2}·R = R^{5/2}, against a main term of R².
- **This fails by R^{1/2} even with optimal mean values.**

**Averaged over r.** Put G(α) = Σ_r e(4Q(r)α)·g(rα)².
- **The diagonal lower bounds meet the main term exactly.**
  - ∫|G|² ≥ #diagonal{(r, x, y)} ≍ R³ and ∫|f|⁶ ≥ c·R³.
  - Cauchy–Schwarz therefore gives at best R^{3+o(1)}, which equals the main term.
- **With known inputs** (Weyl sup_m|f| ≪ R^{3/4+ε}, Hua ∫|f|⁴ ≪ R^{2+ε}): ∫_m|f|³|G| ≪ R^{13/4+ε}.
- With a sixth moment ∫|f|⁶ ≪ R^{13/4−τ} (Wooley-type, cited from memory; not verified for the polynomial Q): R^{3.125−}.
- **This is the six-cubes barrier**, and it is a lower bound for the method.

**Frequencies with rα near an integer.** On |α − b/r| ≤ 1/(rR²), g(rα)² ≍ R² while |f(b/r)| ≪ √r·log r (complete cubic sum). These arcs contribute ≪ R^{3/2+ε} at fixed r, and ≪ R^{5/2+ε} averaged over r. **They are harmless, not the obstruction.**

**Local factors.** Two free Q's are already surjective mod every p ≥ 5 (Cauchy–Davenport, since |Im Q mod p| = (2p ± 1)/3 > p/2). So every σ_p > 0. There is no local obstruction for any n.

**Published mixed-power results.** Hooley's asymptotic for two squares and three cubes (J. reine angew. Math. 328 (1981), cited from memory) needs squares of size √n. Here the binary part r(x² + y²) has coefficient r ≍ n^{1/3} and range n^{1/3}: a "diminishing range" thinner by n^{1/3}. **Its hypotheses fail.** I found no applicable diminishing-ranges result with a growing coefficient.

### 2.2 Divisor attack

**[paper] Exact hyperbola formula.** For K ≡ 1 (mod 4), χ₄(K/d) = χ₄(d), so

Σ_{d|K} χ₄(d) = 2·Σ_{d|K, d<√K} χ₄(d) + 1_{K=□}·χ₄(√K).

Split d < √K at K^{θ}: **Ctrl** (d ≤ K^{θ}), **Mid** (K^{θ} < d < √K), **Sq** (the square term). Since Σ_{d>K^θ} χ₄(d)g(d)/d = O(K^{−θ}), the main term lives entirely in Ctrl. Mid is purely an error sum:

Mid = Σ_{K^θ < d} χ₄(d)·r_d,   where   r_d = (rd)^{−3} Σ_{h≠0} V̂_r(h d̄)·V̂_d(h r̄)·Ŵ(h)

(surface counts mod rd, with CRT twists).

**Controlled range [paper-cited, via §3].**
- Per (r, d): |r_d| ≪ C₀^{ω(rd)}·rd, against a main term ≍ R³/(rd).
- Hence θ = 1/4 − ε, i.e. **level R^{1/2}**.

**First sum not bounded: Mid with θ = 1/4.**
- Trivially |Mid| ≤ Mid_abs := 2·Σ_K #{d | K : K^{1/4} < d < K^{1/2}} ≍ c·(1/4)·log K·X₁, where X₁ = #{K ≡ 1 (mod 4)} in the family.
- In Fourier form, per dyadic d ∼ D: trivial size ≍ R·D², target R²/log. **The required saving is D²/R, i.e. R·log at D = R.** This needs simultaneous square-root cancellation over the moduli d (length D) and the frequencies h (D³ terms).

**Does χ₄ help?**
- **For:** χ₄ is completely multiplicative, so Σ χ₄(d)·r_d splits bilinearly at no cost, which Rosser's semilinear weights do not allow.
- **Against:**
  - The obstruction is the size of the individual r_d at modulus rd ≍ R², not their signs.
  - χ₄ only separates d mod 4, and the true r_d show no correlation with d mod 4 (Mid ≈ 0 in truth).
  - The bilinear estimate needed, for sums over moduli d of twisted surface sums V̂_d(h r̄)·V̂_r(h d̄), has no available spectral theory.
- **So no.**

**[comp] Exact counts** (`directcount.c`, r = 401, n ≈ 2r³; family over all ordered (u, v, w)):

| Target | X | S/X (mean r₂) | K ≡ 1 (mod 4) share | Ctrl/X₁ | Mid/X₁ (signed) | Mid_abs/X₁ (trivial bound) |
|---|---|---|---|---|---|---|
| generic, n = 128974747 | 683,220 | 2.58 | 0.219 | 1.506 | −0.028 | 2.316 |
| worst local densities at 7, 11, 19, 23 (CRT) | 695,596 | 3.20 | 0.221 | 1.618 | −0.003 | 3.392 |
| singular reduction mod 11 | 688,263 | 3.59 | 0.343 | 1.660 | −0.056 | 2.811 |
| generic, r = 409 | 711,039 | 2.36 | 0.218 | 1.313 | +0.042 | 2.509 |

- The square term is negligible: |Sq| ≤ 87 throughout.
- Adversarial targets do not reduce Ctrl. The truth has Mid ≈ 0.
- **The trivial bound on Mid already exceeds Ctrl** by 1.4 to 2.1 times. It grows like (1/4)log K, while Ctrl stays ≈ 1.5.

**At the threshold.** At n = 6·10²⁶ (R ≈ 8.4·10⁸, log K ≈ 41), Mid_abs/X₁ ≈ 10 against Ctrl ≈ 1.5. With only the trivial Mid bound, positivity needs the controlled range up to K^{θ} with c(½ − θ)·log K < Ctrl, i.e. **θ ≥ 0.46**.

**Explicitly at the threshold** [heur from the constants]: the completion constants C₀^{ω(rd)} restrict the controlled range to about d ≤ R^{1/2}·√(6/C₀²). That is d ≈ 1.2·10³ with the proved C₀ ≈ 60, or ≈ 8·10³ with the observed 8.3. So **θ_eff ≈ 0.17–0.22**, not 0.25.

## 3. Audit of the O(p) twisted-sum bound (the round-2 sketch)

**Surface.** V_n : Q(u) + Q(v) + Q(w) = n over F_p.
- Projective closure: (u³+v³+w³)/6 − (u+v+w)·X²/6 − n·X³ = 0. At infinity this is the Fermat cubic u³+v³+w³ = 0, smooth for p ≥ 5.
- **Affine singular points:** ∇ = 0 forces u, v, w ∈ {±1/√3}, where Q(t) = −t/9. So n = −(u+v+w)/9, i.e. **p | (27n² − 1)(243n² − 1)**. These are isolated nodes.

**Theorem [paper-cited].** Let p ≥ 5 and h ∈ F_p³ ∖ {0}. Then |V̂_p(h)| ≤ C₀·p with an absolute C₀ (≈ 60 from the argument below).

*Proof.*
1. **Pencil decomposition.** V̂(h) = Σ_s ψ(s)·(N_s − p − (1 − i)), where N_s = #(V ∩ {h·x = s}) and i is the number of F_p-points at infinity of the sections. i is independent of s, since all sections share the line at infinity.
2. **Smooth sections.** For s ∈ U, the smooth locus, N_s − p − (1 − i) = −a_s, the Frobenius trace on H¹ of the smooth projective plane cubic \bar C_s.
3. **The sheaf.** F = R¹π_*Q̄_ℓ on U is lisse of rank 2, pure of weight 1, and tame for p ≥ 5 (wild ramification of elliptic fibrations needs p ∈ {2, 3}). L_ψ is wild at ∞. So F ⊗ L_ψ has H⁰_c = H²_c = 0.
4. **Euler characteristic.** By Grothendieck–Ogg–Shafarevich, dim H¹_c ≤ 2·#(A¹ ∖ U) + 2. Deligne's Weil II then gives |Σ_U ψ(s)a_s| ≤ (2N_sing + 2)·p.
5. **Counting singular sections.** The pencil of planes is a line in dual P³, and the dual of a smooth cubic surface has degree 3·2² = 12, so N_sing ≤ 12 (plus the nodes at singular n). Each singular section contributes |N_s − p| ≤ 3p.
6. **Bertini.** The generic member is smooth: the base points are the 3 points of ℓ_∞ ∩ Fermat, which are smooth points of the surface. A tangency of ℓ_∞ makes only one member singular there. ∎

**Hypotheses checked.** Smoothness of \bar V for p ∤ 6(27n²−1)(243n²−1); smoothness of the curve at infinity; tameness for p ≥ 5.

**[comp] Numerics** (`uvw_fourier.py`, p ∈ [37, 101], all n, singular n included):
- max_{h≠0} |V̂(h)|/p ≤ **8.32**.
- **The worst direction is always h ∈ F_p·(1,1,1).** These are the sections u+v+w = s. With a = s−u etc., they become the curves abc = (s³ − s − 6n)/3 on a + b + c = 2s, which carry an extra cyclic symmetry.
- They contribute O(p) like every other direction: **no exceptional family exceeds O(p)**. Lines on special fibres contribute at most 3p per singular section, within the bound.
- At singular n, the maximum is 3.0–6.1·p, not larger.

**Zero frequency.** #V − p² = O(p) is a genuine p-term (up to 3.8p at p = 97), coming from H². It enters the local factor g(p)/p = 1/p + O(p⁻²), not the error.

**Consequence [paper-cited].**
- For squarefree q = r·d coprime to 6(27n²−1)(243n²−1), |V̂_q(h)| ≤ C₀^{ω(q)}·q·∏_{p|(q,h)} p.
- With smooth box weights, A_r(d) = main + O(C₀^{ω(rd)}·rd).
- This holds for every n: **level R^{1/2−ε} = K^{1/4−ε}**. The round-2 sketch is confirmed.

## 4. Conclusion

**Strongest unconditional statements this round.**
- **[Lean]** `seven_of_three_free`, as stated in §1.
- **[paper-cited]**
  - The uniform O(p) bound for all nontrivial twists of Q(u)+Q(v)+Q(w) = n mod p (p ≥ 5).
  - Consequently, for every n and every admissible prime centre r, the distribution of K = (n − 4Q(r) − T)/r in classes mod d, uniformly for d ≤ n^{1/6−ε} (K^{1/4−ε}).
  - This is a distribution theorem, **not** a representation theorem. It does not add to the existing sufficiently-large seven-term theorem (Watson/Brady: effective only at ≈ e^{10⁷}).
- **[comp]** Exact counts at R ≈ 400; Mid ≈ 0 in truth.

**The inequality that would unlock it.** For each n ≥ 6·10²⁶, some prime r in the window should satisfy

| Σ_{K∈A_r(n), K≡1(4)} Σ_{d|K, K^{θ} < d < K^{1/2}} χ₄(d) |  <  Σ_{K∈A_r(n), K≡1(4)} Σ_{d|K, d ≤ K^{θ}} χ₄(d),

with the right-hand side evaluated with explicit error.

**Best obtained.**
- Right side: asymptotic for θ < 1/4 (explicitly, at the threshold, only θ_eff ≈ 0.2).
- Left side: only the trivial bound ≈ (½ − θ)·log K·X₁.
- Data: Ctrl ≈ 1.3–1.7·X₁, Mid_abs ≈ 2.3–3.4·X₁ at log K ≈ 12, and ≈ 10·X₁ at log K ≈ 41.

**Why the gap persists.**
- The left side is a sum over moduli d ∈ (K^{1/4}, K^{1/2}) of errors for points of a cubic surface mod rd in boxes of side ≈ (rd)^{1/2}.
- This is beyond completion (box side below √q), beyond the large sieve (a family of size R³ needs modulus R², level 2/3 in its value range), and beyond spectral methods (no Kuznetsov formula for these sums over moduli).
- The additive form of the same count sits exactly at the six-cubes diagonal.
