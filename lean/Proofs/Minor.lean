import Proofs.Hua

/-!
# Minor arcs and the variance argument

Milestone (c) of the circle method for tetrahedral numbers. For `s ≥ 4` let

  r_s(n) = #{(x₁, …, x_s) ∈ [1, X]^s : Q(x₁) + ⋯ + Q(x_s) = n}.

With `N > s·X³` and the frequencies `j/N` split into a *major* set `M` and the rest (the *minor*
frequencies), write `r_s(n) = R_M(n) + R_m(n)`, where `R_M` collects the major frequencies.

* **Parseval:** `∑_n |r_s(n) − R_M(n)|² = (1/N)·∑_{j minor} |f(j/N)|^{2s}`.
* **Minor arcs:** if `|f|² ≤ U` at every minor frequency, this is `≤ U^{s−4}·J₄(X)` (Hua).
* **Chebyshev:** so at most `U^{s−4}·J₄(X)/T²` numbers `n` have `r_s(n) = 0` while `|R_M(n)| ≥ T`.

Weyl's inequality supplies `U` once the major frequencies are those close to `a/q` with `q ≤ P`
(Dirichlet's theorem gives every frequency some approximation `a/q`).
-/

namespace Weyl

open Complex Finset

/-! ### `r_s` and its Fourier formula -/

lemma e_sum {ι : Type*} (s : Finset ι) (t : ι → ℝ) : e (∑ i ∈ s, t i) = ∏ i ∈ s, e (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, e_add, ih]

/-- `s`-tuples in `[1, X]`. -/
abbrev Box (s X : ℕ) : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => I X

/-- `r_s(n)`: representations of `n` as `Q(x₁) + ⋯ + Q(x_s)` with `xᵢ ∈ [1, X]`. -/
def rs (s X : ℕ) (n : ℤ) : ℕ := #{x ∈ Box s X | ∑ i, Q (x i) = n}

lemma fQ_pow (s X : ℕ) (α : ℝ) :
    fQ α X ^ s = ∑ x ∈ Box s X, e (α * ((∑ i, Q (x i) : ℤ) : ℝ)) := by
  rw [← Fin.prod_const, fQ, prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← e_sum]; congr 1; push_cast; rw [mul_sum]

lemma sumQ_range (s X : ℕ) (x : Fin s → ℤ) (hx : x ∈ Box s X) :
    0 ≤ ∑ i, Q (x i) ∧ ∑ i, Q (x i) ≤ s * (X : ℤ) ^ 3 := by
  rw [Fintype.mem_piFinset] at hx
  constructor
  · exact sum_nonneg fun i _ => (Q_range _ X (mem_Icc.mp (hx i)).1 (mem_Icc.mp (hx i)).2).1
  · calc ∑ i, Q (x i) ≤ ∑ _i : Fin s, (X : ℤ) ^ 3 :=
          sum_le_sum fun i _ => (Q_range _ X (mem_Icc.mp (hx i)).1 (mem_Icc.mp (hx i)).2).2
      _ = s * (X : ℤ) ^ 3 := by simp

/-- **Fourier formula:** `N·r_s(n) = ∑_{j<N} f(j/N)^s · e(−jn/N)` for `0 ≤ n < N`, `N > s·X³`. -/
lemma rs_fourier (s X N : ℕ) (hN : s * X ^ 3 < N) (n : ℕ) (hn : n < N) :
    (N : ℂ) * (rs s X n : ℂ) =
      ∑ j ∈ range N, fQ ((j : ℝ) / N) X ^ s * e (-((j : ℝ) / N * n)) := by
  have hN0 : 0 < N := by omega
  simp only [fQ_pow, sum_mul]
  rw [sum_comm]
  rw [rs, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hb := sumQ_range s X x hx
  have hlt : |∑ i, Q (x i) - (n : ℤ)| < N := by
    rw [abs_lt]; constructor <;> push_cast at hN ⊢ <;> nlinarith
  have := orth_zero N hN0 (∑ i, Q (x i) - n) hlt
  rw [show ∑ j ∈ range N, e ((j : ℝ) / N * ((∑ i, Q (x i) : ℤ) : ℝ)) *
      e (-((j : ℝ) / N * n)) = ∑ j ∈ range N, e ((j : ℝ) / N * ((∑ i, Q (x i) - n : ℤ) : ℝ)) from
    sum_congr rfl fun j _ => by rw [← e_add]; congr 1; push_cast; ring, this]
  split_ifs with h1 h2 h2 <;> first | omega | simp

/-! ### Parseval -/

/-- **Parseval** for the finite Fourier transform on `ℤ/N`: for `T ⊆ [0, N)`,
`∑_{n<N} |∑_{j∈T} c_j e(−jn/N)|² = N·∑_{j∈T} |c_j|²`. -/
lemma parseval (N : ℕ) (hN : 0 < N) (T : Finset ℕ) (hT : T ⊆ range N) (c : ℕ → ℂ) :
    ∑ n ∈ range N, ‖∑ j ∈ T, c j * e (-((j : ℝ) / N * n))‖ ^ 2 = N * ∑ j ∈ T, ‖c j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ n : ℕ, ((‖∑ j ∈ T, c j * e (-((j : ℝ) / N * n))‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ T, ∑ j' ∈ T, c j * (starRingEnd ℂ) (c j') *
        e ((n : ℝ) / N * (((j' : ℤ) - (j : ℤ) : ℤ) : ℝ)) := by
    intro n
    rw [norm_sq_eq, map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
    rw [map_mul, ← e_neg]
    have : e (-((j : ℝ) / N * n)) * e (-(-((j' : ℝ) / N * n))) =
        e ((n : ℝ) / N * (((j' : ℤ) - (j : ℤ) : ℤ) : ℝ)) := by
      rw [← e_add]; congr 1; push_cast; ring
    rw [← this]; ring
  have hnorm : ∀ j, ((‖c j‖ ^ 2 : ℝ) : ℂ) = c j * (starRingEnd ℂ) (c j) := fun j => norm_sq_eq _
  push_cast at hterm hnorm
  simp only [hterm, hnorm]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  have hinner : ∀ j' ∈ T, ∑ n ∈ range N, c j * (starRingEnd ℂ) (c j') *
      e ((n : ℝ) / N * ((j' : ℝ) - (j : ℝ))) =
      if j' = j then (N : ℂ) * (c j * (starRingEnd ℂ) (c j)) else 0 := by
    intro j' hj'
    rw [← mul_sum]
    have hjN := mem_range.mp (hT hj)
    have hj'N := mem_range.mp (hT hj')
    have hlt : |((j' : ℤ) - (j : ℤ))| < N := by rw [abs_lt]; constructor <;> omega
    have h := orth_zero N hN _ hlt
    push_cast at h
    rw [h]
    split_ifs with h1 h2 h2
    · rw [h2]; ring
    · omega
    · exfalso; apply h1; rw [h2]; ring
    · simp
  rw [sum_congr rfl hinner, sum_ite_eq' T j, if_pos hj]

/-! ### The variance identity -/

/-- The major-arc part `R_M(n) = (1/N)·∑_{j∈M} f(j/N)^s e(−jn/N)`. -/
noncomputable def RM (s X N : ℕ) (M : Finset ℕ) (n : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j ∈ M, fQ ((j : ℝ) / N) X ^ s * e (-((j : ℝ) / N * n))

lemma rs_sub_RM (s X N : ℕ) (hN : s * X ^ 3 < N) (M : Finset ℕ) (hM : M ⊆ range N) (n : ℕ)
    (hn : n < N) : (rs s X n : ℂ) - RM s X N M n =
      ∑ j ∈ range N \ M, (fQ ((j : ℝ) / N) X ^ s / N) * e (-((j : ℝ) / N * n)) := by
  have hN0' : 0 < N := by omega
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN0'.ne'
  have h := rs_fourier s X N hN n hn
  rw [← sum_sdiff hM] at h
  have : (rs s X n : ℂ) = (1 / (N : ℂ)) * ((N : ℂ) * rs s X n) := by field_simp
  rw [this, h, RM, mul_add, add_sub_cancel_right, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- **Variance identity** (Parseval): `∑_{n<N} |r_s(n) − R_M(n)|² = (1/N)·∑_{j∉M} |f(j/N)|^{2s}`. -/
theorem variance (s X N : ℕ) (hN : s * X ^ 3 < N) (M : Finset ℕ) (hM : M ⊆ range N) :
    ∑ n ∈ range N, ‖(rs s X n : ℂ) - RM s X N M n‖ ^ 2 =
      (1 / (N : ℝ)) * ∑ j ∈ range N \ M, ‖fQ ((j : ℝ) / N) X‖ ^ (2 * s) := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [sum_congr rfl fun n hn => by rw [rs_sub_RM s X N hN M hM n (mem_range.mp hn)]]
  rw [parseval N hN0 (range N \ M) sdiff_subset]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [norm_div, div_pow, norm_pow, ← pow_mul, Complex.norm_natCast]
  field_simp
  ring

/-- **Chebyshev.** The numbers `n < N` with `r_s(n) = 0` but `|R_M(n)| ≥ T` number at most
`(1/T²)·∑_n |r_s(n) − R_M(n)|²`. -/
lemma chebyshev (s X N : ℕ) (M : Finset ℕ) (T : ℝ) (hT : 0 < T) :
    (#{n ∈ range N | rs s X (n : ℕ) = 0 ∧ T ≤ ‖RM s X N M (n : ℕ)‖} : ℝ) * T ^ 2 ≤
      ∑ n ∈ range N, ‖(rs s X n : ℂ) - RM s X N M n‖ ^ 2 := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
  refine sum_le_sum fun n _ => ?_
  split_ifs with h
  · rw [h.1]; push_cast
    rw [zero_sub, norm_neg, one_mul]
    exact pow_le_pow_left₀ hT.le h.2 2
  · positivity

/-! ### Minor arcs through Hua's lemma -/

/-- `∑_{j<N} |f(j/N)|⁸ = N·J₄(X)` for `N > 4X³`. -/
lemma eighth_moment (X N : ℕ) (hN : 4 * X ^ 3 < N) :
    ∑ j ∈ range N, ‖fQ ((j : ℝ) / N) X‖ ^ 8 = (N : ℝ) * J4 X := by
  have hN0 : 0 < N := by omega
  apply Complex.ofReal_injective
  push_cast
  have hpt : ∀ j : ℕ, ((‖fQ ((j : ℝ) / N) X‖ : ℂ)) ^ 8 =
      ∑ z ∈ V X, ∑ z' ∈ V X, e ((j : ℝ) / N * ((W z - W z' : ℤ) : ℝ)) := by
    intro j
    have h4 := norm_four_eq ((j : ℝ) / N) X
    have h4c : ((‖fQ ((j : ℝ) / N) X‖ ^ 4 : ℝ) : ℂ) =
        ∑ z' ∈ V X, e (-((j : ℝ) / N * (W z' : ℝ))) := by
      rw [← Complex.conj_ofReal, h4, map_sum]
      exact sum_congr rfl fun z _ => (e_neg _).symm
    have hprod : ((‖fQ ((j : ℝ) / N) X‖ : ℂ)) ^ 8 =
        (∑ z ∈ V X, e ((j : ℝ) / N * (W z : ℝ))) * ∑ z' ∈ V X, e (-((j : ℝ) / N * (W z' : ℝ))) := by
      rw [← h4, ← h4c]; push_cast; ring
    rw [hprod, sum_mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
    rw [← e_add]; congr 1; push_cast; ring
  simp only [hpt]
  rw [sum_comm]
  simp only [J4, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z' hz' => ?_
  have hb : |W z - W z'| < N := by
    have h1 := W_bound X z hz; have h2 := W_bound X z' hz'
    rw [abs_le] at h1 h2; rw [abs_lt]
    have : (4 : ℤ) * X ^ 3 < N := by exact_mod_cast hN
    constructor <;> linarith
  rw [orth_zero N hN0 _ hb]
  split_ifs with h1 h2 h2 <;> first | omega | simp

/-- **Minor-arc bound.** If `|f(j/N)|² ≤ U` at every minor frequency and `s ≥ 4`, then
`(1/N)·∑_{j∉M} |f(j/N)|^{2s} ≤ U^{s−4}·J₄(X)`. -/
lemma minor_bound (s X N : ℕ) (hs : 4 ≤ s) (hN : s * X ^ 3 < N) (M : Finset ℕ) (U : ℝ)
    (hU0 : 0 ≤ U) (hU : ∀ j ∈ range N \ M, ‖fQ ((j : ℝ) / N) X‖ ^ 2 ≤ U) :
    (1 / (N : ℝ)) * ∑ j ∈ range N \ M, ‖fQ ((j : ℝ) / N) X‖ ^ (2 * s) ≤ U ^ (s - 4) * J4 X := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h4N : 4 * X ^ 3 < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) hN
  have hstep : ∀ j ∈ range N \ M, ‖fQ ((j : ℝ) / N) X‖ ^ (2 * s) ≤
      U ^ (s - 4) * ‖fQ ((j : ℝ) / N) X‖ ^ 8 := by
    intro j hj
    have hsplit : ‖fQ ((j : ℝ) / N) X‖ ^ (2 * s) =
        (‖fQ ((j : ℝ) / N) X‖ ^ 2) ^ (s - 4) * ‖fQ ((j : ℝ) / N) X‖ ^ 8 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hU j hj) _)
      (by positivity)
  have hsum : ∑ j ∈ range N \ M, ‖fQ ((j : ℝ) / N) X‖ ^ (2 * s) ≤
      U ^ (s - 4) * ∑ j ∈ range N, ‖fQ ((j : ℝ) / N) X‖ ^ 8 := by
    rw [mul_sum]
    calc ∑ j ∈ range N \ M, ‖fQ ((j : ℝ) / N) X‖ ^ (2 * s)
        ≤ ∑ j ∈ range N \ M, U ^ (s - 4) * ‖fQ ((j : ℝ) / N) X‖ ^ 8 := sum_le_sum hstep
      _ ≤ ∑ j ∈ range N, U ^ (s - 4) * ‖fQ ((j : ℝ) / N) X‖ ^ 8 :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
  rw [eighth_moment X N h4N] at hsum
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hNr]
  linarith

/-- **The variance argument.** At most `U^{s−4}·J₄(X)/T²` numbers `n < N` have `r_s(n) = 0` while
the major-arc part satisfies `|R_M(n)| ≥ T`. -/
theorem few_exceptions (s X N : ℕ) (hs : 4 ≤ s) (hN : s * X ^ 3 < N) (M : Finset ℕ)
    (hM : M ⊆ range N) (U : ℝ) (hU0 : 0 ≤ U)
    (hU : ∀ j ∈ range N \ M, ‖fQ ((j : ℝ) / N) X‖ ^ 2 ≤ U) (T : ℝ) (hT : 0 < T) :
    (#{n ∈ range N | rs s X (n : ℕ) = 0 ∧ T ≤ ‖RM s X N M (n : ℕ)‖} : ℝ) ≤ U ^ (s - 4) * J4 X / T ^ 2 := by
  have h1 := chebyshev s X N M T hT
  rw [variance s X N hN M hM] at h1
  have h2 := minor_bound s X N hs hN M U hU0 hU
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### Major and minor arcs -/

/-- **Major frequencies:** `j < N` with `|j/N − a/q| ≤ 1/(qK)` for some `q ≤ P`. -/
noncomputable def Maj (N P K : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun j => ∃ q : ℕ, 1 ≤ q ∧ q ≤ P ∧ ∃ a : ℤ,
    |(j : ℝ) / N - a / q| ≤ 1 / (q * K)

lemma Maj_subset (N P K : ℕ) : Maj N P K ⊆ range N := by
  classical
  unfold Maj; exact filter_subset _ _

/-- **Dirichlet on the minor arcs.** Every minor frequency is within `1/q²` of a reduced fraction
`a/q` with `P < q ≤ K`. -/
lemma minor_approx (N P K : ℕ) (hK : 0 < K) (j : ℕ) (hj : j ∈ range N \ Maj N P K) :
    ∃ a : ℤ, ∃ q : ℕ, P < q ∧ q ≤ K ∧ IsCoprime a (q : ℤ) ∧
      |(j : ℝ) / N - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
  set α : ℝ := (j : ℝ) / N
  obtain ⟨p, k, hk0, hkK, hpk⟩ := Real.exists_int_int_abs_mul_sub_le α hK
  set g := GCDMonoid.gcd p k with hg
  have hk0' : k ≠ 0 := hk0.ne'
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hk0'
  have hgp : g ∣ p := GCDMonoid.gcd_dvd_left p k
  have hgk : g ∣ k := GCDMonoid.gcd_dvd_right p k
  have hgpos : 0 < g := by
    have : 0 ≤ g := by rw [hg, ← Int.coe_gcd]; positivity
    omega
  set a := p / g
  set q' := k / g
  have hpa : p = g * a := (Int.mul_ediv_cancel' hgp).symm
  have hkq : k = g * q' := (Int.mul_ediv_cancel' hgk).symm
  have hq'pos : 0 < q' := by
    rcases lt_trichotomy q' 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hkq; omega
    · exact h
  have hq'k : q' ≤ k := by nlinarith
  have hcop : IsCoprime a q' := isCoprime_div_gcd_div_gcd hk0'
  set q : ℕ := q'.toNat
  have hqq : (q : ℤ) = q' := Int.toNat_of_nonneg hq'pos.le
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hfrac : (a : ℝ) / q = (p : ℝ) / k := by
    rw [hpa, hkq]
    have : ((q : ℤ) : ℝ) = (q' : ℝ) := by rw [hqq]
    push_cast at this ⊢
    rw [this]
    have hg0r : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
    field_simp
  have hclose : |α - a / q| ≤ 1 / (k * (K + 1)) := by
    rw [hfrac, show α - (p : ℝ) / k = (k * α - p) / k by field_simp, abs_div, abs_of_pos hkr,
      div_le_iff₀ hkr]
    calc |(k : ℝ) * α - p| ≤ 1 / (K + 1) := hpk
      _ = 1 / (k * (K + 1)) * k := by field_simp
  have hqk : (q : ℝ) ≤ k := by rw [show ((q : ℕ) : ℝ) = ((q : ℤ) : ℝ) from rfl, hqq]; exact_mod_cast hq'k
  have hKr : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨a, q, ?_, ?_, by rw [hqq]; exact hcop, ?_⟩
  · -- q > P, otherwise j would be major
    by_contra hqP
    push Not at hqP
    have : j ∈ Maj N P K := by
      simp only [Maj, mem_filter]
      refine ⟨(mem_sdiff.mp hj).1, q, by omega, hqP, a, ?_⟩
      calc |α - a / q| ≤ 1 / (k * (K + 1)) := hclose
        _ ≤ 1 / (q * K) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
    exact (mem_sdiff.mp hj).2 this
  · have : (q : ℝ) ≤ K := le_trans hqk hKr
    exact_mod_cast this
  · calc |α - a / q| ≤ 1 / (k * (K + 1)) := hclose
      _ ≤ 1 / (q : ℝ) ^ 2 := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (q : ℝ) ≤ K := le_trans hqk hKr
          nlinarith

lemma f_eq_fQ (α : ℝ) (X : ℕ) : f α X = fQ α X := by
  unfold f fQ; exact sum_congr rfl fun x _ => by rw [P_eq_Q]

/-- Weyl's bound, uniform over the minor arcs `P < q ≤ K`. -/
noncomputable def Bminor (X P K : ℕ) (D : ℝ) : ℝ :=
  (2 * X + 1) * ((4 * X + 2) * X + 4 * D * (6 * (X : ℝ) ^ 3 / P + (X : ℝ) ^ 2 * (1 + Real.log K) +
    6 * X + K * (1 + Real.log K)))

lemma minor_weyl (N X P K : ℕ) (hP : 0 < P) (hK : 0 < K) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) (j : ℕ)
    (hj : j ∈ range N \ Maj N P K) : ‖fQ ((j : ℝ) / N) X‖ ^ 4 ≤ Bminor X P K D := by
  obtain ⟨a, q, hPq, hqK, hcop, happ⟩ := minor_approx N P K hK j hj
  have hq : 0 < q := by omega
  have hw := weyl_inequality ((j : ℝ) / N) X q a hq hcop happ D hD0 hD
  rw [f_eq_fQ] at hw
  refine le_trans hw ?_
  unfold Bminor
  have hX : (0 : ℝ) ≤ 2 * X + 1 := by positivity
  apply mul_le_mul_of_nonneg_left _ hX
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hPq' : (P : ℝ) ≤ q := by exact_mod_cast hPq.le
  have hqK' : (q : ℝ) ≤ K := by exact_mod_cast hqK
  have hlog : Real.log q ≤ Real.log K := Real.log_le_log hqr hqK'
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hexp : ((X : ℝ) ^ 2 / q + 1) * (6 * X + q * (1 + Real.log q)) =
      6 * (X : ℝ) ^ 3 / q + (X : ℝ) ^ 2 * (1 + Real.log q) + 6 * X + q * (1 + Real.log q) := by
    field_simp; ring
  rw [hexp]
  have h1 : 6 * (X : ℝ) ^ 3 / q ≤ 6 * (X : ℝ) ^ 3 / P :=
    div_le_div_of_nonneg_left (by positivity) hPr hPq'
  have h2 : (X : ℝ) ^ 2 * (1 + Real.log q) ≤ (X : ℝ) ^ 2 * (1 + Real.log K) := by gcongr
  have h3 : (q : ℝ) * (1 + Real.log q) ≤ K * (1 + Real.log K) := by
    apply mul_le_mul hqK' (by linarith) (by linarith) (by positivity)
  linarith

/-- **Milestone (c): the conditional almost-all theorem.** Take `s ≥ 4`, `N > s·X³`, major arcs
`q ≤ P` (Dirichlet parameter `K ≥ P`), and a threshold `T > 0`. Then the numbers `n < N` with
`r_s(n) = 0` although the major-arc main term has `|R_M(n)| ≥ T` number at most

  `√(Bminor)^{s−4} · J₄(X) / T²`,

where `Bminor ≈ 56·D·X⁴·log K / P` is Weyl's bound and `J₄(X) = O(X⁵·(D + D₂))` is Hua's.
Once the major arcs are shown to give `|R_M(n)| ≥ c·X^{s−3}` (milestone (d)), this proves that
almost all `n` are sums of `s = 5` tetrahedral numbers. -/
theorem few_exceptions_weyl (s X N P K : ℕ) (hs : 4 ≤ s) (hN : s * X ^ 3 < N) (hP : 0 < P)
    (hPK : P ≤ K) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) (T : ℝ) (hT : 0 < T) :
    (#{n ∈ range N | rs s X (n : ℕ) = 0 ∧ T ≤ ‖RM s X N (Maj N P K) (n : ℕ)‖} : ℝ) ≤
      Real.sqrt (Bminor X P K D) ^ (s - 4) * J4 X / T ^ 2 := by
  have hK : 0 < K := lt_of_lt_of_le hP hPK
  apply few_exceptions s X N hs hN (Maj N P K) (Maj_subset N P K) _ (Real.sqrt_nonneg _) _ T hT
  intro j hj
  have h4 := minor_weyl N X P K hP hK D hD0 hD j hj
  rw [Real.le_sqrt (by positivity) (le_trans (by positivity) h4)]
  calc (‖fQ ((j : ℝ) / N) X‖ ^ 2) ^ 2 = ‖fQ ((j : ℝ) / N) X‖ ^ 4 := by ring
    _ ≤ Bminor X P K D := h4

/-- The same with Hua's bound for `J₄` inserted. -/
theorem few_exceptions_explicit (s X N P K D' D₂ : ℕ) (hs : 4 ≤ s) (hN : s * X ^ 3 < N)
    (hP : 0 < P) (hPK : P ≤ K) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D)
    (hD' : ∀ n, 1 ≤ n → n ≤ X ^ 3 → n.divisors.card ≤ D')
    (hD₂ : ∀ n, 1 ≤ n → n ≤ 4 * X ^ 3 → E n ≤ D₂) (T : ℝ) (hT : 0 < T) :
    (#{n ∈ range N | rs s X (n : ℕ) = 0 ∧ T ≤ ‖RM s X N (Maj N P K) (n : ℕ)‖} : ℝ) ≤
      Real.sqrt (Bminor X P K D) ^ (s - 4) *
        ((2 * X + 1) * ((4 * X + 2) * X * (X * X + X * X * (2 * D')) + 4 * X ^ 4 * D₂)) /
          T ^ 2 := by
  refine le_trans (few_exceptions_weyl s X N P K hs hN hP hPK D hD0 hD T hT) ?_
  have hH := hua X D' D₂ hD' hD₂
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hH (by positivity)

end Weyl

#print axioms Weyl.few_exceptions_explicit
