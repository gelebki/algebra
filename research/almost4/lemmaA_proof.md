# Lemma A (diminishing-ranges mean value for tetrahedral numbers): proof, numerics, and almost-all bookkeeping

Scripts: `scratchpad/lemmaA/` (`ja.py` computes J_A exactly, `fit.py` fits the exponents, `mu2.py` tests the Cauchy-Schwarz step, `checkG.py` tests Lemmas S and G numerically). Raw output: `out56.txt`, `out45.txt`, `outmu2.txt`, `fits.txt`.

---

## 0. Verdict

1. **What is proved (Theorem A, §2–§4).** For every P ≥ 10 and every integer 1 ≤ R ≤ P,

   J_A ≤ (P+2)·D·R² + 54·D^{3/2}·log P·R⁵P^{-3/2} + 30·D^{3/2}(log P)^{3/2}·R^{9/2}P^{-1},

   where D := max_{1≤n≤P³} τ(n). By the divisor bound, D ≤ C_m^{1/m} P^{3/m}.
   - **R = ⌊P^{4/5}⌋ (recommended):** J_A ≤ 90·D^{3/2}(log P)^{3/2}·P^{13/5} = P^{13/5+o(1)}. This is diagonal-dominated, since the diagonal alone is ≍ P R² = P^{13/5}.
   - **R = ⌊P^{5/6}⌋:** J_A ≤ 90·D^{3/2}(log P)^{3/2}·P^{11/4}. The exponent is below 3 but above the truth P^{8/3}.

   The proof uses only these tools: one Weyl-differencing step, Dirichlet's theorem, a β-aware version of the standard "Σ min(Y, ‖mα‖⁻¹)" lemma, Ramanujan-sum bounds, Parseval, Cauchy–Schwarz, J2 and the divisor bound. It needs neither Hua's J4 nor any complete-sum bound.
2. **The scheme as stated (R = P^{5/6}, target J_A ≪ P^{8/3+ε}) does not close with the tools above.** A proof of J_A ≪ P^{1+ε}R² for any R ≥ P^{4/5+δ} needs the arithmetic of f_B on the major arcs of the differenced sum G (see §5.3). Fortunately it is not needed.
3. **A corrected variant closes (§6):** R = P^{4/5}, J_A ≪ P^{13/5+ε} (Theorem A), and major arcs 𝔐(Λ) with Λ = P^{9/10}. It needs three ingredients beyond what is formalised:
   - (C) the major-arc approximation f_A = q⁻¹S(q,a)v(β) + O(q^{3/4+ε}) on 𝔐(Λ), proved by Kusmin–Landau plus Weyl-strength complete sums;
   - (M) a Mordell-type complete-sum bound S(q,a) ≪ q^{2/3+ε}, which is elementary and needed only for pruning;
   - (SS) a lower bound for the singular series that holds for almost all n.

   The trivial approximation error O(q(1+P³|β|)), together with only the Weyl exponent 1/4 for complete sums, fails exactly at the boundary (§6.4). That failure is the precise reason the extra ingredients are needed.
4. **Numerics (§7)** confirm the following:
   - J_A ≍ 1.1–1.3·P R² for both choices of R. The fitted exponent is 2.55 at ρ = 4/5 (theory 13/5 = 2.6, with a slowly falling constant) and 2.61 at ρ = 5/6 (theory 8/3 = 2.667).
   - The off-diagonal is ≈ 2.3–3.0·R⁴/P and its share is falling: 28% → 18% at ρ = 5/6, and 21% → 10% at ρ = 4/5.
   - The intermediate quantity Σμ² of the proof is ≈ 0.6–0.8·H R⁴. So the step that bounds Σμ² is sharp, and the only loss is the Cauchy–Schwarz step.

---

## 1. Notation

- Q(x) = (x³ − x)/6 ∈ ℤ, e(t) = exp(2πit), ‖t‖ = distance from t to the nearest integer, τ = divisor function.
- P ≥ 10 is real. A = ℤ ∩ (P/2, P], so |A| ≤ P/2 + 1. B = ℤ ∩ [1, R] with 1 ≤ R ≤ P an integer.
- f_A(α) = Σ_{x∈A} e(αQ(x)) and f_B(α) = Σ_{y∈B} e(αQ(y)).
- r(u) = #{(y₁,y₂) ∈ B²: Q(y₁)+Q(y₂) = u}, and J2(R) = Σ_u r(u)² (the formalised 4th moment).
- ρ(k) = #{y ∈ B⁴: Q(y₁)+Q(y₂)−Q(y₃)−Q(y₄) = k}. Then ρ(−k) = ρ(k), ρ(0) = J2(R), Σ_k ρ(k) = R⁴, and |f_B(α)|⁴ = Σ_k ρ(k)e(kα).
- **D := max_{1≤n≤P³} τ(n).** The divisor bound τ(n)^m ≤ C_m n gives D ≤ C_m^{1/m}P^{3/m} for every m ≥ 1.

**Target.** J_A := #{(x₁,x₂,y₁,…,y₄) ∈ A²×B⁴ : Q(x₁)+Q(y₁)+Q(y₂) = Q(x₂)+Q(y₃)+Q(y₄)} = ∫₀¹ |f_A|²|f_B|⁴ dα.

Facts used throughout. All are finite and formalisable.
- (F1) Orthogonality: ∫₀¹ e(nα)dα = [n = 0] for n ∈ ℤ. Parseval for trigonometric polynomials: ∫₀¹|Σ c_n e(nα)|² = Σ|c_n|².
- (F2) Geometric sum: for an interval I of integers, |Σ_{x∈I} e(γx)| ≤ min(|I|, 1/(2‖γ‖)), using |sin πt| ≥ 2‖t‖.
- (F3) Dirichlet: for every real α and integer N ≥ 1 there are coprime a, q with 1 ≤ q ≤ N and |qα − a| ≤ 1/(N+1).
- (F4) Ramanujan sums: c_q(k) := Σ_{a mod q, (a,q)=1} e(ak/q) = Σ_{d|(q,k)} d·μ(q/d), hence |c_q(k)| ≤ Σ_{d|q, d|k} d. Also c_q(0) = φ(q) ≤ q.

---

## 2. Statement

**Theorem A.** Let P ≥ 10 and 1 ≤ R ≤ P. Then

J_A ≤ (P+2)·D·R² + 54·D^{3/2}·(log P)·R⁵/P^{3/2} + 30·D^{3/2}·(log P)^{3/2}·R^{9/2}/P.

More precisely: J_A ≤ |A|·J2(R) + 2T, where T is the off-diagonal count defined in §3. Every factor is explicit:

T ≤ H P^{1/2} J2(R) [D L (7 + 4 log(1+P))]^{1/2} + 2 D L (log(1+P))^{1/2} H^{1/2} R² J2(R)^{1/2},

with H = ⌊8R³/(3P²)⌋ and L = 1 + log(HP). If H = 0 then T = 0.

**Corollary A1 (R = ⌊P^{4/5}⌋).** J_A ≤ 90·D^{3/2}(log P)^{3/2}·P^{13/5}.

**Corollary A2 (R = ⌊P^{5/6}⌋).** J_A ≤ 90·D^{3/2}(log P)^{3/2}·P^{11/4}.

Proof of the corollaries: insert R ≤ P^{4/5} (resp. P^{5/6}) into Theorem A and use (P+2) ≤ 1.2P and P^{-1/10} ≤ 1. For A1, R⁵P^{-3/2} ≤ P^{5/2} and R^{9/2}/P ≤ P^{13/5}. For A2, R⁵P^{-3/2} ≤ P^{8/3} and R^{9/2}/P ≤ P^{11/4}. ∎

---

## 3. Auxiliary lemmas

**Lemma J2 (explicit fourth moment).** J2(R) ≤ (1 + D)R² ≤ 2DR², for R ≤ P.

*Proof.* Let ν(v) = #{(a,c) ∈ B²: Q(a) − Q(c) = v}. Then J2(R) = Σ_v ν(v)², because Q(a)+Q(b) = Q(c)+Q(d) is equivalent to Q(a)−Q(c) = Q(d)−Q(b). We have ν(0) = R by strict monotonicity of Q on ℕ≥1.

Now take v ≠ 0 and set d = a − c ≠ 0. Then 6v = d(3c² + 3cd + d² − 1), so d | 6v. For fixed d > 0 the map c ↦ Q(c+d) − Q(c) is strictly increasing on c ≥ 1, so at most one c works; the case d < 0 is symmetric and the sign of d is forced by the sign of v. Hence ν(v) ≤ τ(6|v|) ≤ D, since 6|v| ≤ R³ ≤ P³.

So J2 ≤ R² + D·Σ_{v≠0} ν(v) ≤ R² + D R². ∎ (Numerically J2/R² ≈ 2.03; see §7.)

**Lemma S (β-aware reciprocal-sum lemma).** Let M ≥ 1, Y > 0, gcd(a,q) = 1, q ≥ 1, α = a/q + β with |β| ≤ 1/(2qM). Then

S(α) := Σ_{m=1}^{M} min(Y, ‖mα‖⁻¹) ≤ 4(M+q)(1 + log q) + 2(1 + log M)·YM/(q(1 + YM|β|)).

The term with ‖mα‖ = 0 counts as Y.

*Proof.* Write m = kq + r with 0 ≤ r < q, so 0 ≤ k ≤ M/q.

(i) The case r ≠ 0. Here ‖mα‖ = ‖ra/q + mβ‖ ≥ ‖ra/q‖ − M|β| ≥ ‖ra/q‖ − 1/(2q) ≥ ‖ra/q‖/2, because ‖ra/q‖ ≥ 1/q. For fixed k, r ↦ ra mod q permutes the nonzero residues, so

Σ_r min(Y, ‖mα‖⁻¹) ≤ 2·Σ_{s=1}^{q−1} 1/‖s/q‖ ≤ 4·Σ_{s≤q/2} q/s ≤ 4q(1 + log q).

There are at most M/q + 1 values of k, giving ≤ 4(M+q)(1+log q) in total.

(ii) The case r = 0, i.e. m = kq with 1 ≤ k ≤ M/q. Here ‖kqα‖ = ‖kqβ‖ = kq|β|, because kq|β| ≤ 1/(2q) ≤ 1/2. So

Σ_k min(Y, 1/(kq|β|)) ≤ min(YM/q, (1 + log M)/(q|β|)) ≤ (1 + log M)·min(A′, B′),

with A′ = YM/q and B′ = 1/(q|β|). Finally min(A′, B′) ≤ 2A′B′/(A′+B′) = 2YM/(q(1 + YM|β|)). When β = 0 the sum is ≤ YM/q directly. ∎

(A randomized check over 3000 cases gave a maximum LHS/RHS of 0.36; see `checkG.py`.)

*Remark.* This is the formalised lemma behind "(X²/q+1)(6X + q(1+log q))" with the r = 0 class treated separately. Applying the same modification inside the formalised Weyl inequality gives the β-aware Weyl bound (W′) of §6.

**Lemma R (Ramanujan sums averaged).** For X ≥ 1 and k ≠ 0, Σ_{q≤X} q⁻¹|c_q(k)| ≤ τ(|k|)(1 + log X). Also Σ_{q≤X} φ(q)/q ≤ X.

*Proof.* By (F4), the sum is at most Σ_{d|k} Σ_{q≤X, d|q} d/q = Σ_{d|k} Σ_{l≤X/d} 1/l ≤ τ(|k|)(1 + log X). ∎

**Lemma I (arc integral).** For K > 0 and δ > 0, ∫_{|β|≤δ} (1 + K|β|)⁻¹ dβ = (2/K)·log(1 + Kδ). ∎

---

## 4. Proof of Theorem A

### Step 1: diagonal and off-diagonal

Split by x₁ = x₂ or not. The diagonal contributes |A|·ρ(0) = |A|·J2(R).

Swapping (x₁,y₁,y₂) ↔ (x₂,y₃,y₄) is a bijection between the solutions with x₁ > x₂ and those with x₁ < x₂. So the off-diagonal equals 2T, where (writing x₂ = x, x₁ = x + h, h ≥ 1)

T := #{(h, x, y) : x, x+h ∈ A, y ∈ B⁴, Δ_h(x) = Q(y₃)+Q(y₄)−Q(y₁)−Q(y₂)},

with Δ_h(x) := Q(x+h) − Q(x) = h(3x² + 3xh + h² − 1)/6.

**Range of h.** For x > P/2 and h ≥ 1, 3xh + h² − 1 ≥ 0, so Δ_h(x) ≥ hx²/2 > hP²/8. The right side is ≤ 2Q(R) < R³/3. Hence h < 8R³/(3P²), i.e. 1 ≤ h ≤ H := ⌊8R³/(3P²)⌋. If H = 0 then T = 0. Below H ≥ 1, so HP ≥ 10 ≥ 4.

For each h write I_h := ℤ ∩ (P/2, P − h], so |I_h| ≤ P/2.

### Step 2: Cauchy–Schwarz against J2

Let μ(u) := #{(h, x, y₃, y₄): 1 ≤ h ≤ H, x ∈ I_h, y₃, y₄ ∈ B, Q(y₃)+Q(y₄) − Δ_h(x) = u}. The equation is Q(y₁)+Q(y₂) = Q(y₃)+Q(y₄) − Δ_h(x), so T = Σ_u μ(u)r(u). Cauchy–Schwarz gives

(4.1)  T ≤ (Σ_u μ(u)²)^{1/2}·J2(R)^{1/2}.

Put G(α) := Σ_{h=1}^{H} G_h(α), with G_h(α) := Σ_{x∈I_h} e(αΔ_h(x)). Then f_B(α)²·conj(G(α)) = Σ_u μ(u)e(uα), so Parseval (F1) gives

(4.2)  Σ_u μ(u)² = ∫₀¹ |G(α)|²|f_B(α)|⁴ dα.

### Step 3: pointwise bound for G (Lemma G)

**Lemma G.** Let M := ⌊HP/2⌋ and K := HP²/2. For α ∈ ℝ, take (a, q) from (F3) with N = 2M, so q ≤ 2M, gcd(a,q) = 1 and β := α − a/q satisfies |β| < 1/(2qM). Then

|G(α)|² ≤ 7·D L·H²P + D L·H²P²/(q(1 + K|β|)),  with L := 1 + log(HP).

*Proof.*
1. Δ_h(x+d) − Δ_h(x) = hd·x + h d(d+h)/2 is linear in x with slope hd. So by (F2) and |I_h| ≤ P/2,

   |G_h|² = |I_h| + 2 Re Σ_{d=1}^{|I_h|−1} Σ_{x} e(α(Δ_h(x+d) − Δ_h(x))) ≤ P/2 + Σ_{d=1}^{⌊P/2⌋} min(P, ‖hdα‖⁻¹).
2. Cauchy–Schwarz over h gives |G|² ≤ H Σ_h |G_h|². Grouping the pairs (h, d) by m = hd ≤ M, each m arises at most τ(m) ≤ D times, so

   |G|² ≤ H(HP/2 + D·S(α)), with S as in Lemma S (M as above, Y = P).
3. Lemma S applies because |β| < 1/(2qM). Use q ≤ 2M, M ≤ HP/2, and the fact that t ↦ t/(1 + t|β|) is increasing with YM = PM ≤ K:

   S ≤ 4(3M)(1 + log 2M) + 2L·K/(q(1 + K|β|)) ≤ 6HP·L + 2L·K/(q(1 + K|β|)).
4. Since 2HK = H²P², we get |G|² ≤ H²P/2 + 6DLH²P + DLH²P²/(q(1 + K|β|)). ∎

(Randomized check: max |G|²/bound = 2·10⁻⁴; see `checkG.py`.)

### Step 4: majorant and its Fourier coefficients

Define on ℝ/ℤ

V(α) := Σ_{q≤2M} Σ_{a mod q, (a,q)=1} q⁻¹ (1 + K|α − a/q|)⁻¹ · 1[|α − a/q| ≤ 1/(2qM)].

V is a sum of nonnegative terms, and one of them is the term of Lemma G. Hence

|G(α)|² ≤ 7DLH²P + DLH²P²·V(α) for all α,

and therefore

(4.3)  ∫|G|²|f_B|⁴ ≤ 7DLH²P·J2(R) + DLH²P²·Σ_k ρ(k)|V̂(k)|.

Here V̂(k) := ∫₀¹ V(α)e(−kα)dα, and we used |f_B|⁴ = Σρ(k)e(kα) with ρ ≥ 0.

Each arc has width 1/(qM) < 1, so V̂(k) = Σ_{q≤2M} q⁻¹ c_q(k)·I_q(k), with I_q(k) = ∫_{|β|≤δ_q} (1 + K|β|)⁻¹ e(−kβ) dβ and δ_q = 1/(2qM).

- **Bound on I_q.** Since M ≥ HP/2 − 1 ≥ HP/4 (HP ≥ 4), Kδ_q = HP²/(4qM) ≤ P. Lemma I then gives |I_q(k)| ≤ 2 log(1+P)/K = 4 log(1+P)/(HP²).
- **k = 0.** By Lemma R, |V̂(0)| ≤ 2M·4 log(1+P)/(HP²) ≤ 4 log(1+P)/P.
- **k ≠ 0.** By Lemma R with X = 2M, and since 1 + log 2M ≤ L and |k| ≤ R³/3 ≤ P³ (so τ(|k|) ≤ D), |V̂(k)| ≤ 4 log(1+P)·D L/(HP²).

Using ρ(0) = J2(R) and Σ_{k≠0} ρ(k) ≤ R⁴:

Σ_k ρ(k)|V̂(k)| ≤ (4 log(1+P)/P)·J2(R) + (4 log(1+P) D L/(HP²))·R⁴.

Inserting this into (4.3) and then (4.2):

(4.4)  Σ_u μ(u)² ≤ D L H²P·J2(R)·(7 + 4 log(1+P)) + 4 log(1+P)·D² L²·H·R⁴.

### Step 5: assembly

From (4.1), (4.4) and √(x+y) ≤ √x + √y:

T ≤ H P^{1/2} J2 [DL(7 + 4 log(1+P))]^{1/2} + 2 D L (log(1+P))^{1/2} H^{1/2} R² J2^{1/2}.

Now apply the following, valid for P ≥ 10:
- J2 ≤ 2DR² (Lemma J2);
- HP ≤ (8/3)P², so L ≤ 1 + log(8/3) + 2 log P ≤ 3 log P;
- log(1+P) ≤ 1.1 log P, and 7 + 4 log(1+P) ≤ 8 log P;
- H ≤ 8R³/(3P²) and H^{1/2} ≤ 1.64·R^{3/2}/P.

This gives

T ≤ 2√24·D^{3/2}(log P)·R²HP^{1/2} + 2√2·3·√1.1·D^{3/2}(log P)^{3/2}·H^{1/2}R³
  ≤ 27·D^{3/2}(log P)·R⁵P^{−3/2} + 15·D^{3/2}(log P)^{3/2}·R^{9/2}P^{−1}.

Finally J_A ≤ |A|·2DR² + 2T ≤ (P+2)DR² + 54D^{3/2}(log P)R⁵P^{−3/2} + 30D^{3/2}(log P)^{3/2}R^{9/2}P^{−1}. ∎

### Formalisation notes

- Everything is a finite sum, except the integrals of trigonometric polynomials (used via (F1)) and the single real integral of Lemma I. For Lemma I only the bound ≤ (2/K)log(1+Kδ) is needed, not the oscillation.
- The arcs in V are allowed to overlap; V is only a majorant.
- The Dirichlet pair in Lemma G depends on α. This causes no measurability issue, because the bound holds pointwise for every α and V is a fixed explicit function.
- D enters in three places: τ(m) for m ≤ HP/2 ≤ P², τ(|k|) for |k| ≤ R³/3, and Lemma J2 (6|v| ≤ R³). All are ≤ P³.

---

## 5. Why the bound is P R² + R^{9/2}/P, and what fails at R = P^{5/6}

### 5.1 Size of each term

The heuristic sizes are T ≈ R⁴/P and Σμ² ≈ HR⁴ + HPR², with H ≈ R³/P². Numerically Σμ² ≈ 0.6–0.8·HR⁴ (`outmu2.txt`), so (4.4) is sharp up to the D·log factors.

The loss comes from Cauchy–Schwarz (4.1): √(HR⁴·R²) ≈ R^{9/2}/P, while the truth is R⁴/P. Numerically T/√(Σμ²·J2) ≈ 0.07 → 0.04 as P goes from 200 to 1000, consistent with a loss of order R^{1/2}.

### 5.2 Exactly when this is ≪ P R²

R^{9/2}/P ≤ PR² ⇔ R ≤ P^{4/5}. So Theorem A is diagonal-optimal precisely for R ≤ P^{4/5}. This matches Davenport's P^{13/5} for cubes.

### 5.3 The direct route at R = P^{5/6} fails, and why

Bounding T ≤ ∫|G||f_B|⁴ directly (without Cauchy–Schwarz) needs |G| on the arcs, and there |G| ≈ HP·q^{−1/2}(1 + K|β|)^{−1/2}. The weight q^{−1/2} produces Σ_{q≤P} q^{−1/2}|c_q(k)| ≈ τ(k)P^{1/2} in place of the τ(k)·log of Lemma R. This gives T ≲ R⁴P^{−1/2}, which is worse.

Cauchy–Schwarz (or Hölder with J4, as in Chow's Lemma 2.3) does not recover it either: Hölder with ∫|G|⁴ and ∫|f_B|^{16/3} ≤ J2^{2/3}J4^{1/3} gives R^{21/4}/P. Note that Chow's Lemma 2.2 (and Vaughan's 1985 lemma, R = P^{5/6}) is the **4-variable** count ∫|f_A|²|f_B|², where |f_B|² can be bounded pointwise by Weyl on the arcs. With |f_B|⁴ that pointwise route gives R⁴ from the q = 1 arc alone.

To get T ≪ P^{1+ε}R² with R = P^{4/5+δ}, one needs the decay of f_B on the arcs a/q (q ≤ P) of G. That requires major-arc approximations of f_B with Hua-type complete sums for q ≤ R, plus a large-q mean value with a power saving over the trivial ∫_{arcs}|f_B|⁴ ≤ J2. I do not see a clean route to this, and §6 shows it is unnecessary.

---

## 6. Almost-all bookkeeping

### 6.1 Set-up

- Represent n = Q(x₁) + Q(x₂) + Q(y₁) + Q(y₂) with x ∈ A, y ∈ B. Let r(n) = ∫₀¹ F(α)e(−nα)dα with F = f_A²f_B².
- Take n in the window 𝒩 = [P³/20, P³/4]. The window is chosen so that the singular integral is ≍ R²/P throughout; dyadic P covers all large n.
- Heuristic main term: 𝔖(n)𝔍(n), with 𝔍(n) ≍ R²/P.
- **Requirement:** for a set 𝔪 ⊂ [0,1) of "minor/pruned" arcs, Bessel gives Σ_n |∫_𝔪 F e(−nα)|² ≤ ∫_𝔪 |F|² = ∫_𝔪 |f_A|⁴|f_B|⁴. This must be ≤ P^{−δ}·|𝒩|·(R²/P)² ≍ P^{−δ}·PR⁴. (Bessel applies to any measurable set: 1_𝔪F ∈ L²(ℝ/ℤ).)
- **The proposed mean value is the right one:** ∫_𝔪 |f_A|⁴|f_B|⁴ ≤ sup_𝔪|f_A|²·J_A.

Write R = P^ρ. Major arcs are 𝔐(Λ) = ⋃_{q≤Λ} ⋃_{a} {α: |qα − a| ≤ ΛP^{−3}}, and Z(α) := q + P³|qα − a| is the "height".

### 6.2 Ingredients

| Ingredient | Statement | Status |
|---|---|---|
| (W′) β-aware Weyl | With N ≍ P² and Dirichlet q ≤ N, \|β\| ≤ 1/(qN): \|f_A\|⁴ ≤ c·D·log P·(P⁴/Z + P³). Off 𝔐(Λ) this gives \|f_A\|² ≪ (D log P)^{1/2}·P²Λ^{−1/2} for Λ ≤ P. | Formalised Weyl with its reciprocal-sum lemma replaced by Lemma S. Small change. |
| Theorem A | J_A ≪ D^{3/2}(log P)^{3/2}P^{13/5} for R = P^{4/5}. | **Proved here.** |
| (C) major-arc approximation | For α = a/q + β ∈ 𝔐(Λ), Λ ≤ P/8: f_A(α) = q⁻¹S(q,a)v_A(β) + E, \|E\| ≤ c·max_b\|S*(q,a,b)\|·(1 + log q). Here v_A(β) = ∫_{P/2}^{P} e(βQ(t))dt and S*(q,a,b) = Σ_{r mod 6q} e((a r³ + (b−a) r)/(6q)). | New, moderate effort. Proof sketch below. |
| (C′) twisted complete sums, Weyl strength | \|S*(q,a,b)\| ≤ c·q^{3/4}τ(6q)^{1/4}, uniformly in b: two Weyl differences kill the linear term; the formalised Weyl at X = 6q gives this. | Essentially formalised. |
| (M) Mordell-strength complete sums | \|S(q,a)\| ≪ q^{2/3+ε} (untwisted suffices). | New. Elementary. |
| (P) pruning lemma | ∫ w\|h\|² for an a-independent weight w on arcs, through Fourier coefficients and Lemma R, exactly as in §4. | Same machinery as Theorem A. |
| (SS) singular series | For all n ∈ 𝒩 outside O(P^{3−δ}) exceptions: 𝔖(n; Λ₀) ≫ (log P)^{−c}. | New. Standard probabilistic argument. |

**Sketch of (C).** The map x ↦ e(aQ(x)/q) has period 6q, so e(aQ(x)/q) = (6q)⁻¹ Σ_{b mod 6q} S*(q,a,b)·e(−bx/6q), and

f_A(α) = (6q)⁻¹ Σ_{|b|≤3q} S*(q,a,b)·Σ_{x∈A} e(g_b(x)),  g_b(t) = βQ(t) − bt/(6q).

On 𝔐(Λ) with Λ ≤ P/8 we have |βQ′| ≤ 1/(8q), so |g_b′| ≤ 1/2 + 1/(8q) ≤ 5/8, and g_b′ is monotone. Two facts follow:
- The Kusmin–Landau / van der Corput lemma (if |g′| ≤ θ < 1 with g′ monotone, then Σ e(g(x)) = ∫ e(g) + O_θ(1)) turns each inner sum into an integral up to O(1). It is proved via Euler–Maclaurin with the periodic B₂, which has an absolutely convergent Fourier series, plus the first-derivative test.
- For b ≠ 0 the first-derivative test gives |∫ e(g_b)| ≤ 8·6q/(π|b|).

The b = 0 term is q⁻¹S(q,a)v_A(β). Summing over b gives |E| ≪ max_b|S*|·log q. ∎

**Sketch of (M).** Use multiplicativity in q.
- Primes p ≥ 5 (Mordell): the sums over the orbit of f(ux + v), u ∈ F_p^×, v ∈ F_p, all have equal modulus, and the orbit has ≥ p(p−1)/3 members. The total sixth moment over all cubics a x³ + b x² + c x is p³·#{x₁+x₂+x₃ = y₁+y₂+y₃, Σx² = Σy², Σx³ = Σy³} ≤ 6p⁶, by Newton's identities (p > 3). Hence |S| ≤ 36^{1/6}p^{2/3}.
- Prime powers p^k, k ≥ 2: Hensel reduction, S(p^k) = p·Σ_{y mod p^{k−1}, p | f′(y)} e(f(y)/p^k), then the standard recursion.
- p = 2, 3: finitely many shapes, absorbed into the constant.

### 6.3 Exponent bookkeeping (R = P^{4/5}, Λ = P^{9/10}, Λ₀ = P^{1/10})

Target: everything ≤ P^{−δ}·PR⁴ = P^{21/5−δ}, up to D^{O(1)}(log P)^{O(1)} = P^{o(1)} factors.

| Piece | Bound | Exponent | Margin |
|---|---|---|---|
| (i) minor, off 𝔐(Λ), by (W′) + Thm A | sup\|f_A\|²·J_A ≪ P²Λ^{−1/2}·P^{13/5} | 4.15 | **P^{−1/20}** |
| (ii) replace f_A by f_A* on 𝔐(Λ) | ∫_𝔐\|E\|²\|f_A + f_A*\|²\|f_B\|⁴ ≤ 2 sup\|E\|²·(J_A + ∫_𝔐\|f_A*\|²\|f_B\|⁴); by (C)+(C′), sup\|E\|² ≪ Λ^{3/2+ε} = P^{1.35} | 1.35 + 2.6 = 3.95; and 1.35 + 2.65 = 4.0 (see note 1) | P^{−1/4}, P^{−1/5} |
| (iii) prune f_A*²f_B² from 𝔐(Λ) to 𝔐(Λ₀) | (P) with w = q^{−4/3}(1+P³\|β\|)^{−4/3} from (M) and \|v_A\| ≤ min(P/2, 17/(π\|β\|P²)) (first-derivative test; Q′ ≥ P²/8.5 on A): ≪ P·(ΛJ2 + Λ₀^{−1/3}·D log P·R⁴) | P^{3.5}, P^{4.2−1/30} | **P^{−1/30}** |
| (iv) core 𝔐(Λ₀), pointwise in n | f_B → f_B* with error O(q(1+R³\|β\|)) ≤ O(Λ₀): error ≪ RΛ₀^{8/3}/P ≪ R²P^{−1−0.53}; completing the series and the integral costs Λ₀^{−δ} | — | power saving |
| (v) main term | 𝔖(n; Λ₀)𝔍(n), 𝔍(n) ≍ R²/P on 𝒩, 𝔖 ≫ (log P)^{−c} outside O(P^{3−δ}) n by (SS) | — | — |

Notes on the table:
1. In (ii), ∫_𝔐|f_A*|²|f_B|⁴ ≪ P^{−1}Λ^{1/2}(ΛJ2 + D R⁴) = P^{2.65}. This uses the weight q^{−1/2}(1+P³|β|)^{−2/3} and Lemma R with q^{−1/2}, so it holds even with the Weyl exponent 1/4.
2. Taking the margins in (i)–(iv) together, #{n ∈ 𝒩: r(n) = 0} ≪ P^{21/5−1/30+o(1)}/(R²/P)² ≪ P^{3−1/30+o(1)}. **The scheme closes.**

**Choice of Λ.** The window is 4/5 < log_P Λ < min(16/15, …). Here (i) needs Λ > P^{4/5+}, and (ii) needs Λ^{3/2}·P^{13/5} < P^{21/5}, i.e. Λ < P^{16/15}, while (C) needs Λ ≤ P/8. So Λ = P^{9/10} works. With Mordell-strength twisted sums in (C), the upper limit loosens to Λ^{4/3} < P^{8/5}.

**Intermediate arcs.** f_B is approximated only on 𝔐(Λ₀) with q ≤ P^{1/10} ≪ R. On 𝔐(Λ) \ 𝔐(Λ₀), f_B is never approximated: it enters only through J_A, J2 and Σρ(k) = R⁴ inside the pruning lemma. So the "f_B useless for q > R" issue does not arise.

### 6.4 Why the scheme does not close with trivial approximations only

Suppose the approximation error is E ≪ q(1+P³|β|) ≤ 2Λ (the standard partial-summation version). Then (ii) needs Λ²·J_A < PR⁴ and (i) needs P²Λ^{−1/2}·J_A < PR⁴. Write R = P^ρ:

- **ρ = 4/5, J_A ≈ PR²:** (i) needs Λ > P^{4/5} and (ii) needs Λ < R = P^{4/5}. The window is empty, with an exact tie at the level of P^{o(1)}.
- **ρ = 4/5 + δ, with Theorem A's bound J_A ≈ P^{1+5δ/2}R²:** (i) needs Λ > P^{4/5+δ} and (ii) needs Λ < P^{4/5−δ/4}. The window is empty.
- **ρ = 5/6, if one had J_A ≪ P^{1+ε}R² (the original Lemma A target, not proved):** (i) needs Λ > P^{2/3} and (ii) needs Λ < P^{4/5}. The window is open. But the pruning (iii) with only the Weyl exponent 1/4 for S(q,a) produces Σ_{Λ₀<q≤Λ} φ(q)·q^{−2}… ≍ log(Λ/Λ₀). That is no power saving (four cubes is the critical case), so (M) is needed anyway.

**Conclusion.** The proved Theorem A at R = P^{4/5}, together with (C) + (C′), (M), (P) and (SS), closes the almost-all-4 argument. The hardest new pieces are (C), which is mainly a Kusmin–Landau lemma, and (SS).

---

## 7. Numerics

Exact counts come from `ja.py`. ρ(k) is computed by an exact FFT autocorrelation of r(u) (rounded and checked against ρ(0) = J2), then J_A = |A|J2 + 2Σ_{h,x}ρ(Δ_h(x)). It agrees with brute force for P ≤ 60 (12 cases).

**R = ⌊P^{5/6}⌋**

| P | R | J_A | diag = \|A\|J2 | off | off/J_A | J_A/(PR²) | off/(R⁴/P) | J2/R² |
|---|---|---|---|---|---|---|---|---|
| 200 | 82 | 1 924 426 | 1 382 600 | 541 826 | 0.282 | 1.431 | 2.40 | 2.056 |
| 300 | 115 | 5 566 070 | 4 085 250 | 1 480 820 | 0.266 | 1.403 | 2.54 | 2.059 |
| 500 | 177 | 21 330 962 | 16 073 250 | 5 257 712 | 0.247 | 1.362 | 2.68 | 2.052 |
| 700 | 234 | 50 924 862 | 39 167 100 | 11 757 762 | 0.231 | 1.329 | 2.75 | 2.044 |
| 1000 | 316 | 129 876 068 | 101 736 000 | 28 140 068 | 0.217 | 1.301 | 2.82 | 2.038 |
| 1400 | 418 | 311 256 462 | 248 610 600 | 62 645 862 | 0.201 | 1.272 | 2.87 | 2.033 |
| 2000 | 563 | 789 683 082 | 642 503 000 | 147 180 082 | 0.186 | 1.246 | 2.93 | 2.027 |
| 2500 | 678 | 1 412 495 504 | 1 162 692 500 | 249 803 004 | 0.177 | 1.229 | 2.96 | 2.024 |

Fitted exponents (200 → 2500): J_A 2.613, diag 2.666, off 2.428. Theory: 8/3 = 2.667 for the diagonal and 7/3 = 2.333 for the off-diagonal (the off-diagonal constant drifts slowly upward). Local exponents of J_A: 2.59–2.63.

**R = ⌊P^{4/5}⌋**

| P | R | J_A | diag | off | off/J_A | J_A/(PR²) | off/(R⁴/P) |
|---|---|---|---|---|---|---|---|
| 200 | 69 | 1 242 448 | 982 900 | 259 548 | 0.209 | 1.305 | 2.29 |
| 500 | 144 | 12 837 796 | 10 667 000 | 2 170 796 | 0.169 | 1.238 | 2.52 |
| 1000 | 251 | 75 045 558 | 64 363 500 | 10 682 058 | 0.142 | 1.191 | 2.69 |
| 2000 | 437 | 439 059 616 | 388 081 000 | 50 978 616 | 0.116 | 1.150 | 2.80 |
| 3000 | 604 | 1 235 229 614 | 1 108 392 000 | 126 837 614 | 0.103 | 1.129 | 2.86 |

Fitted exponents (200 → 3000): J_A 2.549, diag 2.595, off 2.286. Theory: 13/5 = 2.6 for the diagonal and 11/5 = 2.2 for the off-diagonal.

**The Cauchy–Schwarz step** (`mu2.py`; T is the half off-diagonal):

| ρ | P | H | Σμ²/(HR⁴) | T/√(Σμ²·J2) |
|---|---|---|---|---|
| 0.8 | 200 → 1000 | 21 → 42 | 0.71 → 0.80 | 0.071 → 0.041 |
| 5/6 | 200 → 1000 | 36 → 84 | 0.61 → 0.74 | 0.073 → 0.040 |

So (4.4) is sharp and (4.1) loses about R^{1/2}, as predicted in §5.1.

**Lemma checks:** Lemma S gives max ratio 0.36, and Lemma G gives max |G|²/bound = 2·10⁻⁴.
