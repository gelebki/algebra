# Round 2: does averaging over the centre beat the completion bound?

**Status labels.**

| Label | Meaning |
|---|---|
| [Lean] | kernel-checked |
| [paper] | written proof |
| [sketch] | standard argument, constants not computed |
| [comp] | exact computation; scripts in this directory |
| [heur] | heuristic |

Proved results of REPORT.md and `lean/Proofs/Stagger.lean` are unchanged. One stated *sieve requirement* in REPORT.md is corrected in §3.

**Notation.** n is fixed throughout; R = n^{1/3}; I = [(n/2)^{1/3}, (12n/17)^{1/3}] ≈ [0.794R, 0.891R]; δ = ±1 with r + δ ≡ 2 (mod 4); e = r + δ. The sieve modulus is m, and p denotes a prime. Define

K = [n − Q(w) − r²e − e z²]/r,   P_r(w,z) := n − Q(w) − r²e − e z²,   F(w,z) := n − Q(w) − δz².

Then P_r = F − r(r² + δr + z²). Hence r | P_r ⇔ r | F, and for (r, m) = 1, m | K ⇔ rm | P_r.

## Verdict

- **Averaging over r does not get past the single-centre bound** with any tool I could make work.
  - Via reciprocity, the r-averaged error becomes a problem about divisors r ∈ I of F(w,z) in residue classes mod m, with m comparable to r. Equivalently it is a sum over moduli r of twisted point counts of the elliptic curve E_n : δz² = n − Q(w).
  - No spectral theory is known for such sums over moduli.
  - Even granting square-root cancellation in r for each frequency, the level would only reach R^{2/3} = K^{1/3}.
- **The sieve needs more than REPORT.md said.** It requires information at modulus K^{1/2} = R: either level K^{1/2+η}, or level K^{1/2−η} *plus* a Brun–Titchmarsh-type upper bound at modulus K^{1/2±η}. "Level just below ½" alone does not suffice (§3).
- **A genuine fixed improvement, for a modified family.**
  - Decoupling the third centre from r (centres r, r, c with c free; already covered by the Lean theorem `seven_of_centres`) makes the congruence a surface mod r.
  - Plain completion then gives level **R^{1/2−ε} = K^{1/4−ε}** instead of R^{1/3} = K^{1/6} [sketch, with a Deligne–Katz input checked numerically].
  - This is half of the needed exponent (R^{1+2η}).
- **Numerics: the barrier is in the method, not the truth.**
  - Per-centre errors are Poisson-sized: their rms equals √(main) to within 1%, and is about 5·10³ times smaller than the Weil-completion bound.
  - Summing over r is a random walk with no coherent component.
  - There is no actual lower-bound obstruction; only the available upper bounds fall short.
- **No positivity, no explicit N₀.**

## 1. Local model (repaired)

**Fibre count** [paper, verified by `local_audit.py`]. For p ∤ 6r:
- If e ≢ 0 (mod p): ρ_r(p) := #{(w,z) mod p : P_r ≡ 0} = p + χ_p(e)·Σ_w χ_p(c_r − Q(w)), where c_r = n − r²e. Then |ρ_r(p) − p| ≤ 2√p.
  - The fibre is singular iff 243c_r² ≡ 1 (mod p); then |ρ_r(p) − p| ≤ 1.
- If **p | e = r+δ**: z drops out, and ρ_r(p) = p·ν_p(n) with ν_p(n) = #{w mod p : Q(w) ≡ n} ∈ {0, 1, 2, 3}. The local factor is ν_p(n)/p.
  - **Test case:** r = 13, δ = +1, p = 7, n ≡ 0 (mod 7) gives e = 14 ≡ 0 and ν = 3 (w = 0, 1, 6). The count is 21/49 = **3/7**. ✓ (`local_audit.py`)

**Small primes and p | r.**
- **p = 3** (a sieve prime): Q(w) mod 3 is uniform over w mod 9, so P(3 | K) = 1/3 exactly for 3 ∤ r.
- **p = 2:** handled by the 2-adic table of REPORT.md §2.1, which gives density 1/2 when e ≡ 2 (mod 4).
- **p | r:** among family members, (w,z) mod p lies on E_n mod p. For smooth points, Hensel gives conditional density 1/p for p | K.

**After summing over r.**
- **All odd centres, coprime to 30, smooth weight Φ(r/R).** r mod m is equidistributed (Poisson). By CRT, the main term **factors**:
  M(m) = (Σ_r Φ c_r)·∏_{p|m} g(p)/p, with g(p)/p = avg_{r mod p}(conditional density), up to a relative error O(R^{−1/2}).
  - The O(R^{−1/2}) comes from the correlation of c_r = #(box ∩ C_r) with r mod m. Here c_r/r = h(r) is multiplicative with h(p) = 1 − a_p(E_n)/p + …, and Σ|a_p|/p² < ∞.
  - **The averaged factor is the surface count.** g(p)/p = (1/p)Σ_{r≢0} ρ_r(p)/p² + 1/p², and Σ_r ρ_r(p) = #S(F_p) for the surface S: Q(w) + (r+δ)z² + r²(r+δ) = n in (r, w, z).
  - **#S(F_p) = p(p−1) + p·ν_p(n) + T**, where T = Σ_{e≠0}Σ_w χ(e(n − e(e−δ)² − Q(w))) is a character sum over the double cover of the (e, w)-plane.
  - **[comp]** max over n, δ of |T|/p is ≤ 4.12 for all p ≤ 127, against p^{3/2} if one takes absolute values fibre by fibre. So **g(p)/p = 1/p + O(p⁻²)**, compared with 1/p + O(p^{−3/2}) per fibre.
- **Prime centres.** The main term is a sum over r of r-dependent products. It factors only via equidistribution of primes r mod m, which is available on average (Bombieri–Vinogradov) only for m ≤ R^{1/2}. **So prime centres are the worse benchmark beyond √R.**

**Weight and region.**
- **Region:** n in the elementary window of r, with Φ(r/R)·ω₁(w/r)·ω₂(z/r), where ω₁ is supported in (0, 1) and ω₂ in (0, ½). Then 0 < K ≤ r² holds at every point of the support.
- **Composite r** [paper]: z ↦ r − z pairs the roots of z² ≡ a in [1, (r−1)/2] with those in [(r+1)/2, r−1]. So the box count is exactly (#C(ℤ/r) + Z_r)/2 for every odd r, with #C(ℤ/r) = ∏_{p^k∥r} p^{k−1}#C(F_p) at good p.
  - Hasse does *not* persist multiplicatively: #C(F_5) can be 1. Restricting to r with all prime factors ≥ 7 keeps #C(ℤ/r) ≥ r∏_{p|r}(1 − 2/√p) > 0.

**Is the surface the right object?**
- **Main term: yes.** The surface S gives the correct averaged local factor.
- **Error term: no.** In the joint condition rm | P_r, r is simultaneously a variable and the modulus. The divisibility r | F(w,z) is not a congruence for any fixed modulus.
- **The transfer.** Detect r | F with (1/r)Σ_{a mod r} e(aF/r):
  - the a = 0 piece is a 3-dimensional box count of S mod m with complete periods, whose error is negligible. That is exactly where the good surface count enters;
  - the a ≠ 0 pieces carry all the difficulty, and they involve E_n mod r, not S.
- **So the saving transfers to the main term only.**

## 2. The centre as a variable: the actual error sums

**Per-centre error** [sketch]. With q = rm and smooth box weights, frequencies are effectively |u|, |v| ≲ m. Then

E_r(m) = m⁻² Σ_{0≠(u,v)} Ŵ·Ĉ_q(u,v),   Ĉ_q(u,v) = Ĉ_r^{E_n}(u m̄, v m̄)·Ĉ_m^{(r)}(u r̄, v r̄)   (CRT),

with |Ĉ_r^{E_n}| ≤ 3√r (Bombieri) and |Ĉ_m^{(r)}| ≪ m^{1/2+ε}. This gives |E_r(m)| ≪ (rm)^{1/2+ε} against a main term of r/m. **Level R^{1/3}** per centre; summing |·| over r adds nothing.

**Rearrangement (ii): exchanging the centre sum for a divisor sum.**
- Use the reciprocity m̄/r + r̄/m ≡ 1/(rm) (mod 1), with r ≡ ρ (mod m) fixed.
- Σ_{r≡ρ} Ĉ_r^{E_n}(u m̄_r, v m̄_r) becomes

  Σ_{(w,z)} e(−ρ̄(uw+vz)/m)·Σ_{r | F(w,z), r∈I, r≡ρ (m)} Φ(r)·e((uw+vz)/(rm)).

- **The object is equidistribution mod m of pairs (divisor r ∈ I of F(w,z); (w,z)).**
  - [comp-scale] Each F(w,z) ≈ n has on average Σ_{r∈I} 1/r ≈ 0.115 divisors in I.
  - So this is a "divisors in arithmetic progressions for values of a 2-variable cubic" problem, with the modulus m (up to R) **comparable to the divisor r itself**.
- **Modulus m, length ≈ R² pairs (w,z), required saving:** Σ_{m≤D}|·| ≪ R²/log^A with D = R^{1+2η}. No known method treats divisors in progressions at modulus ≍ divisor. For d(n) in APs, the record is level 2/3 *relative to n*, here n^{2/3} = R²; but the variable here is the divisor r ≍ n^{1/3}, not n.

**Sum over moduli.**
- Solving z² ≡ a turns Ĉ_r^{E_n}(u′, v′) into r^{−1/2} Σ_x (x/r)·e((v′²x̄/(4δ) + nx)/r)·(cubic sum Σ_w e((u′w − xQ(w))/r)): a Salié kernel convolved with an Airy-type cubic sum.
- For Kloosterman and Salié sums there is Kuznetsov / half-integral-weight theory over moduli. For this convolution I know none.
- **Accounting even if it existed:** square-root cancellation in r for every frequency gives |Σ_r E_r(m)| ≈ R√m, hence Σ_{m≤D} ≈ R·D^{3/2} ≤ R²·log^{−A} ⇒ **D ≤ R^{2/3}**. Reaching R also needs cancellation across the m² frequencies (u, v).

**Rearrangement (i): Cauchy–Schwarz over frequencies, m-sum inside.** Explicit off-diagonal [sketch]:

Off = Σ_{m≠m′} λ_m λ_{m′}(mm′)⁻² Σ_{0≠(u,v), |u|,|v|≤U} Ĉ_{rm}(u,v)·conj(Ĉ_{rm′}(u,v))
    = Σ_{m≠m′} λλ′(mm′)⁻²·U²·[N_{m,m′} − main],

where N_{m,m′} = #{(P, P′) ∈ C(ℤ/rm) × C(ℤ/rm′) : m′P − mP′ ∈ box of side rmm′/U (mod rmm′)}.

| | Value |
|---|---|
| Modulus | Q′ = rmm′ ≍ R·D² |
| Object | the 2-dimensional variety C × C, mapped linearly into A² |
| Box side | ≍ RD |
| Required | |N − main| ≪ R²·D^{−2}·(log)^{−A} on average |
| Completion gives | Q′ ≍ RD² |

- **Decisive negative.** The *diagonal* m = m′ alone contributes U²·Σ_m λ_m² m⁻⁴ Σ_{u,v}|Ĉ_{rm}|² ≍ U²·R ≍ D²R to the square. So even with Off = 0, this arrangement yields only |Σ_m λ_m E_r(m)| ≲ D√R, i.e. **D ≤ R^{1/2}**.
- This is a lower bound *on the method* (the diagonal is genuinely of that size). It is not a lower bound on the truth.
- **Splitting m = d₁d₂ with well-factorable weights** (Cauchy over d₁, keeping d₂ inside):
  - For fixed r, the complete correlation of the curve's Fourier transform at multiplicatively shifted arguments (λ = d₂′/d₂) is r²·#(C ∩ λ⁻¹C) = O(r²), against r³ on the diagonal. This is a real saving and is in the spirit of the Fouvry–Kowalski–Michel bilinear trace-function bounds.
  - But the m-parts Ĉ_{d₁d₂}^{(r)}(u r̄, v r̄) couple d₁ and d₂ through d̄₂ mod d₁ (twisted multiplicativity), and the (u, v)-sum is incomplete mod r·d₁d₂d₂′.
  - I could not close this. It is the most promising untried mechanism (§5).

**Numerics** [comp, `errs.c`, n = 10¹² + 123456789, R = 10⁴, 105 prime centres, X = 444,016 quotients, all primes m ≤ 9000]:

| Statistic | Value |
|---|---|
| rms per-centre error / √(main) | median 0.99 (90%: 1.11): **Poisson** |
| rms per-centre error / √(rm) | median 0.0002: the Weil bound is far from the truth |
| \|Σ_r E_r(m)\| / √(Σ_r E_r(m)²) | median 0.70 (≈ median \|N(0,1)\|): **random walk, no coherent part** |
| Σ_{p≤D} \|E(p)\| | 2006 (D = 100), 5931 (10³), 14125 (9000 ≈ 0.9R), against X/log X = 34146 |

The largest normalised error was 3.34σ at m = 2521, among 1100 primes. That is consistent with Gaussian extremes.

## 3. What the sieve really requires (audit; corrects REPORT.md §2.2)

**Sieve used.** Iwaniec's semilinear (κ = ½, β = 1) beta-sieve (Acta Arith. 21 (1972); Friedlander–Iwaniec, *Opera de Cribro*, Ch. 14).
- **Sifted family:** the subfamily K ≡ 1 (mod 4), with sifting primes p ≡ 3 (mod 4). Note p = 3 is a sieve prime with g(3) = 1.
- **Hypotheses:** multiplicative g with 0 ≤ g(p) < p and the κ = ½ dimension condition. This holds since g(p) = 1 + O(p⁻¹) at p ≡ 3 (mod 4).
- **Weights:** λ_d⁻ ∈ {−1, 0, 1}, supported on squarefree d | P(z), d < D (Rosser truncation).
- **Lower bound:** S(A, z) ≥ X·V(z)(f(s) − o(1)) − Σ_{d<D, d|P(z)} |r_d|, with s = log D / log z, V(z) = ∏(1 − g(p)/p) ≍ (log z)^{−1/2}.
- **The sieve function** (as recalled; normalisation to be checked against *Opera de Cribro* Ch. 14): f(s) = (e^γ/π)^{1/2} ∫₁^s dt/√(t(t−1)) for 1 ≤ s ≤ 3, and **f(s) = 0 for s ≤ 1**, with f(s) ~ 2(e^γ/π)^{1/2}√(s−1) as s → 1⁺.

**Survivors.**
- Survivors are odd K ≡ 1 (mod 4) with no prime ≡ 3 (mod 4) below z. Primes ≡ 3 (mod 4) below z to *even* valuation are discarded too; this is harmless for a lower bound.
- Primes q ≥ z ≡ 3 (mod 4) occur with even total multiplicity, by the mod-4 device.
- If z > K_max^{1/3}, such survivors are of the form a, a·q², or a·q₁q₂ (q₁ ≠ q₂). The first two are sums of two squares. **The bad ones are B = #{a·q₁q₂}.**

**Sufficient positivity inequalities.**

| Option | Parameters | Condition | Bad survivors |
|---|---|---|---|
| (I) | z = K_max^{1/2}, D = K_max^{1/2+η}, so s = 1 + 2η | Σ_{d<D} \|r_d\| ≤ ½ f(1+2η)·X V(z) ≍ √η·X/√log | B = 0 (two primes ≥ √K_max cannot both divide K) |
| (II) | D = K^{1/2−η′}, z = K^{1/2−η}, η > η′ | lower-bound level K^{1/2−η′} **and** B ≤ ½ f(s)·X V(z) | B counts q₁, q₂ ∈ [K^{1/2−η}, K^{1/2+η}] |

- **The gap in option (II).** Bounding B needs, on average over primes q ∈ [K^{1/2−η}, K^{1/2+η}], an upper bound #{K ∈ A sifted : q | K} ≪ X V(z)/q. That is **information at modulus ≍ K^{1/2+η}**.
  - Iwaniec's p+1 = a²+b² had this for free: Brun–Titchmarsh holds for primes at every modulus.
  - For our family no such upper bound is known. Fixing (r, w) or (r, z) gives O(1) solutions per line, i.e. ≪ r per centre, against a main term of O(1).
  - **[comp-scale]** The generic large sieve (N + Q²) on a set of size ≍ R² in [0, R²] gives this upper bound on average, but loses (log R)^{3/4}.
- **Conclusion:** either way, distribution at modulus ≍ K^{1/2} = R is indispensable. The REPORT.md phrase "level K^{1/2−η} suffices" is **corrected**.

## 4. Milestone: a fixed improvement over R^{1/3}, for the free-centre family

**Family.**
- Centres r, r, c, with c a *free* variable (Lean: `seven_of_centres`, any c): n = Q(w) + 4Q(r) + 2Q(c) + r(x²+y²) + c·z², with x, y ≤ r, z ≤ c.
- For 3 ∤ r, 4Q(r) ≡ 0 (mod r), and the congruence is the **surface** V_n : Q(w) + 2Q(c) + c·z² ≡ n (mod r) in (w, c, z), with a fixed modulus.
- Here z no longer enters the quotient: K = x² + y² = [n − 4Q(r) − Q(w) − 2Q(c) − c z²]/r.

**[comp]** (`freec.py`, n = 10⁹) For r = 691 there are 509,787 triples (≈ 1.068r², against ≈ r/2 for staggered centres) and 213,361 distinct K, with maximum multiplicity 26. Seven-term representations were checked exactly.

**Geometry** [paper].
- The leading form w³ + 2c³ + 6cz² is smooth for p ∤ 6.
- Affine singular points occur only when p | (27n² − 1)(243n² − 1).

**Twisted sums** [comp, `surf_fourier.py`]. For p ≤ 31 and n ∈ {1, 2, 5}: **max_{h≠0} |V̂_p(h)| ≤ 5.45·p** (no p^{3/2} outliers), with #V(F_p) = p² + O(p).
- [sketch] The expected general bound is Deligne–Katz for a smooth affine surface with smooth section at infinity: |V̂_p(h)| ≤ C·p for h outside a lower-dimensional bad set. Tangent directions to the cubic at infinity enter only through constants.

**Level** [sketch]. With q = rm squarefree and coprime to the bad primes, CRT gives |V̂_q(h)| ≤ C^{ω(q)}·q·∏_{p|(q,h)} p.
- The box has sides ≍ R, frequencies |h| ≲ m, main term ≍ R²/m, error ≪ (Rm)^{1+ε}.
- So Σ_{m≤D}|r_m| ≪ R·D^{2+ε} ≪ R²·log^{−A} for **D = R^{1/2−ε}, i.e. K^{1/4−ε}**, for every n, at every single centre. The general rule is level R^{d/(d+2)} for a d-dimensional congruence variety.
- This meets the milestone, an improvement R^{1/3} → R^{1/2}, for this family. **It does not improve the staggered family itself.**

**Ceilings of available arrangements** (exponents of R; the target is R^{1+2η}):

| Family | Plain completion | + frequency dispersion (diagonal ceiling) | + hypothetical √-cancellation in r |
|---|---|---|---|
| Staggered (curve) | 1/3 | 1/2 | 2/3 |
| Free centre (surface) | **1/2** [sketch] | 2/3 | 3/4 |

## 5. Conclusion

**Strongest justified statements.**
- **[Lean]** The reductions of REPORT.md, including arbitrary third centre c (`seven_of_centres`).
- **[paper]**
  - The corrected local factors of §1, including ν_p(n)/p at p | r+δ (3/7 ✓).
  - Factorisation of the main term for all-integer centres.
  - The exact composite-centre count.
- **[sketch]** For every n and every admissible centre r, the free-centre quotients have level of distribution K^{1/4−ε}, against K^{1/6} for staggered centres.
- **[comp]** True errors are Poisson-sized and random over r.

**Distance to positivity.** From K^{1/4} to K^{1/2+η}; or to K^{1/2−η} together with Brun–Titchmarsh at K^{1/2±η}.

**Sharpest diagnosed obstruction.**
- Every route needs equidistribution of **divisors r ≍ n^{1/3} of F(w,z) = n − Q(w) − δz² in residue classes modulo m ≍ r**, jointly with (w,z) mod m.
- Equivalently, it needs cancellation in sums over moduli r of the twisted point counts Ĉ_r^{E_n}(u m̄_r, v m̄_r) (Salié ⊗ cubic sums), *and* across their frequencies.
- Single-modulus completion and Cauchy–Schwarz have diagonal ceilings at or below R^{2/3}.

**The estimate that would change the verdict.**

Σ_{m ≤ R^{1+2η}} λ_m^{well-fact} Σ_{r∈I} Φ(r)·E_r(m) ≪ R²(log R)^{−A}

for the staggered family, or ≪ R³(log R)^{−A} for the free-centre family. The most plausible attack is type-II bilinear bounds in (d₁, d₂) for the trace function x ↦ V̂_r(x·h) (Fourier transform of an elliptic fibration: rank-2 H¹ of the plane sections). The coupling factors V̂_{d₁}(h r̄ d̄₂) must also be handled. Nothing in this round proves it.

**No explicit N₀** is obtained; comparison with 6·10²⁶ is moot.
