import Proofs.Major

/-!
# Major arcs: the singular integral, via a Fejér kernel

The main term of the major arcs at `q = 1` is a smoothed count of representations. With
Fejér weights `w(m) = #{(k, k') ∈ [0, L)² : k − k' = m} / L` it becomes a sum of squares:

  J(n) = (1/N) ∑_{|m|<L} w(m)·f(m/N)⁵·e(−mn/N) = ∑_{x ∈ [1,X]⁵} (1/(NL))·|∑_{k<L} e(k·(ΣQ(x) − n)/N)|²,

so every term is `≥ 0`, and the terms with `|ΣQ(x) − n| ≤ N/(6L)` are `≥ L/(4N)`. Counting those
`x` gives the lower bound.
-/

namespace Weyl

open Complex Finset

/-! ### Fejér weights -/

/-- `cnt L m = #{(k, k') ∈ [0, L)² : k − k' = m}` (this is `L − |m|`). -/
def cnt (L : ℕ) (m : ℤ) : ℕ := #{p ∈ range L ×ˢ range L | (p.1 : ℤ) - p.2 = m}

/-- **Fejér identity.** `|∑_{k<L} e(θk)|² = ∑_{|m|<L} cnt(L, m)·e(θm)`. -/
lemma fejer (L : ℕ) (θ : ℝ) :
    ((‖∑ k ∈ range L, e (θ * k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Ioo (-(L : ℤ)) L, (cnt L m : ℂ) * e (θ * m) := by
  rw [norm_sq_eq, map_sum, sum_mul_sum, ← sum_product']
  have hconj : ∀ p : ℕ × ℕ, e (θ * p.1) * (starRingEnd ℂ) (e (θ * p.2)) =
      e (θ * (((p.1 : ℤ) - p.2 : ℤ) : ℝ)) := by
    intro p; rw [← e_neg, ← e_add]; congr 1; push_cast; ring
  simp only [hconj]
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => ((p.1 : ℤ) - p.2)) (t := Ioo (-(L : ℤ)) L)]
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2], sum_const, nsmul_eq_mul]
    rfl
  · intro p hp
    simp only [mem_product, mem_range] at hp
    simp only [mem_Ioo]; omega

lemma cnt_le (L : ℕ) (m : ℤ) : cnt L m ≤ L := by
  unfold cnt
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2)
      (↑({p ∈ range L ×ˢ range L | (p.1 : ℤ) - p.2 = m} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp p' hp' he
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp hp'
    have he' : p.2 = p'.2 := he
    exact Prod.ext (by omega) he'
  have hmaps : ∀ p ∈ ({p ∈ range L ×ˢ range L | (p.1 : ℤ) - p.2 = m} : Finset (ℕ × ℕ)),
      p.2 ∈ range L := fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
  have := card_le_card_of_injOn (fun p : ℕ × ℕ => p.2) hmaps hinj
  simpa using this

/-! ### The kernel is large near `0` -/

/-- If `|θ|·L ≤ 1/6` then `|∑_{k<L} e(θk)| ≥ L/2`. -/
lemma fejer_lower (L : ℕ) (θ : ℝ) (h : |θ| * L ≤ 1 / 6) :
    (L : ℝ) / 2 ≤ ‖∑ k ∈ range L, e (θ * k)‖ := by
  have hre : ∀ k ∈ range L, (1 : ℝ) / 2 ≤ (e (θ * k)).re := by
    intro k hk
    have hkL : (k : ℝ) ≤ L := by exact_mod_cast (mem_range.mp hk).le
    rw [e, Complex.exp_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, Real.exp_zero, one_mul, Complex.mul_im]
    simp only [zero_add, one_mul, Complex.ofReal_re]
    have hb : |2 * Real.pi * (θ * k)| ≤ Real.pi / 3 := by
      rw [abs_mul (2 * Real.pi), abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_mul, Nat.abs_cast]
      have : |θ| * k ≤ 1 / 6 := le_trans (mul_le_mul_of_nonneg_left hkL (abs_nonneg θ)) h
      nlinarith [Real.pi_pos]
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hb
  calc (L : ℝ) / 2 = ∑ _k ∈ range L, (1 : ℝ) / 2 := by simp; ring
    _ ≤ ∑ k ∈ range L, (e (θ * k)).re := sum_le_sum hre
    _ = (∑ k ∈ range L, e (θ * k)).re := by rw [Complex.re_sum]
    _ ≤ ‖∑ k ∈ range L, e (θ * k)‖ := Complex.re_le_norm _

/-! ### The weighted `q = 1` term -/

/-- The Fejér-weighted `q = 1` major-arc term. -/
noncomputable def Jw (s X N L : ℕ) (n : ℕ) : ℂ :=
  (1 / ((N : ℂ) * L)) * ∑ m ∈ Ioo (-(L : ℤ)) L,
    (cnt L m : ℂ) * fQ ((m : ℝ) / N) X ^ s * e (-((m : ℝ) / N * n))

/-- `J(n) = ∑_x (1/(NL))·|∑_{k<L} e(k(ΣQ(x) − n)/N)|²`: a sum of nonnegative terms. -/
lemma Jw_eq (s X N L n : ℕ) :
    Jw s X N L n = ∑ x ∈ Box s X, (((1 / ((N : ℝ) * L)) *
      ‖∑ k ∈ range L, e ((((∑ i, Q (x i) : ℤ) : ℝ) - n) / N * k)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Jw, mul_sum]
  simp only [fQ_pow, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_mul, fejer, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_assoc (cnt L m : ℂ), show e ((m : ℝ) / N * ((∑ i, Q (x i) : ℤ) : ℝ)) *
      e (-((m : ℝ) / N * n)) = e ((((∑ i, Q (x i) : ℤ) : ℝ) - n) / N * m) by
    rw [← e_add]; congr 1; ring]
  push_cast; ring

/-- **Lower bound.** `Re J(n) ≥ (L/(4N))·#{x : |ΣQ(x) − n| ≤ N/(6L)}`. -/
lemma Jw_lower (s X N L n : ℕ) (hN : 0 < N) (hL : 0 < L) :
    (L : ℝ) / (4 * N) * #{x ∈ Box s X | |(((∑ i, Q (x i) : ℤ) : ℝ) - n)| * (6 * L) ≤ N} ≤
      (Jw s X N L n).re := by
  rw [Jw_eq, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
  refine sum_le_sum fun x _ => ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hnn : 0 ≤ (1 / ((N : ℝ) * L)) *
      ‖∑ k ∈ range L, e ((((∑ i, Q (x i) : ℤ) : ℝ) - n) / N * k)‖ ^ 2 := by positivity
  split_ifs with h
  · have hθ : |(((∑ i, Q (x i) : ℤ) : ℝ) - n) / N| * L ≤ 1 / 6 := by
      rw [abs_div, abs_of_pos hNr, div_mul_eq_mul_div, div_le_div_iff₀ hNr (by norm_num)]
      linarith
    have hl := fejer_lower L _ hθ
    have h2 : ((L : ℝ) / 2) ^ 2 ≤
        ‖∑ k ∈ range L, e ((((∑ i, Q (x i) : ℤ) : ℝ) - n) / N * k)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hl 2
    calc (L : ℝ) / (4 * N) * 1 = (1 / ((N : ℝ) * L)) * ((L : ℝ) / 2) ^ 2 := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · simpa using hnn

/-! ### Counting lattice points with `ΣQ(x)` near `n` -/

lemma Q_mono (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) : Q a ≤ Q b := by
  have e := six_Q_sub b a
  have h1 : 0 ≤ b - a := by omega
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · have h2 : 0 ≤ b ^ 2 + b * a + a ^ 2 - 1 := by nlinarith
    have := mul_nonneg h1 h2
    omega

lemma Q_step (y : ℤ) (X : ℕ) (hy : 0 ≤ y) (hyX : y + 1 ≤ X) : Q (y + 1) ≤ Q y + (X : ℤ) ^ 2 := by
  have e := six_Q_sub (y + 1) y
  have h : (y + 1 - y) * ((y + 1) ^ 2 + (y + 1) * y + y ^ 2 - 1) ≤ 6 * (X : ℤ) ^ 2 := by
    have : y ≤ X := by omega
    nlinarith
  omega

/-- **One variable.** If `0 ≤ u` and `u + 2R ≤ Q(X)`, some run of `⌊R/X²⌋` consecutive `x ∈ [1, X]`
has `u ≤ Q(x) ≤ u + 2R`. -/
lemma hit (X R : ℕ) (hX : 1 ≤ X) (u : ℤ) : ∃ x₀ : ℤ, 0 ≤ u → u + 2 * R ≤ Q X →
    ∀ i : ℕ, i < R / X ^ 2 → x₀ + i ∈ I X ∧ u ≤ Q (x₀ + i) ∧ Q (x₀ + i) ≤ u + 2 * R := by
  classical
  by_cases hu : 0 ≤ u ∧ u + 2 * R ≤ Q X
  swap
  · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hu⟩
  obtain ⟨hu0, huX⟩ := hu
  have hex : ∃ x : ℕ, 1 ≤ x ∧ u ≤ Q x := ⟨X, hX, by omega⟩
  set x₀ := Nat.find hex
  have hx₀ := Nat.find_spec hex
  have hx₀X : x₀ ≤ X := Nat.find_min' hex ⟨hX, by omega⟩
  -- Q(x₀) ≤ u + X²
  have hQx₀ : Q x₀ ≤ u + (X : ℤ) ^ 2 := by
    by_cases h1 : x₀ = 1
    · rw [h1]; have : Q ((1 : ℕ) : ℤ) = 0 := by decide
      rw [this]; positivity
    · have h2 : 2 ≤ x₀ := by have := hx₀.1; omega
      have hmin := Nat.find_min hex (show x₀ - 1 < x₀ by omega)
      have hlt : Q ((x₀ - 1 : ℕ) : ℤ) < u := by
        by_contra hc; exact hmin ⟨by omega, by push Not at hc; exact hc⟩
      have hs := Q_step ((x₀ - 1 : ℕ) : ℤ) X (by positivity) (by push_cast [show 1 ≤ x₀ by omega]; omega)
      have : ((x₀ - 1 : ℕ) : ℤ) + 1 = x₀ := by push_cast [show 1 ≤ x₀ by omega]; ring
      rw [this] at hs; linarith
  -- growth: Q(x₀ + i) ≤ Q(x₀) + i·X² while x₀ + i ≤ X
  have hgrow : ∀ i : ℕ, x₀ + i ≤ X → Q ((x₀ + i : ℕ) : ℤ) ≤ Q x₀ + i * (X : ℤ) ^ 2 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := Q_step ((x₀ + i : ℕ) : ℤ) X (by positivity) (by push_cast; omega)
      have : ((x₀ + i : ℕ) : ℤ) + 1 = ((x₀ + (i + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this] at h2; push_cast at h1 h2 ⊢; linarith
  refine ⟨x₀, fun _ _ i hi => ?_⟩
  have hX2 : 0 < X ^ 2 := by positivity
  have hiR : (i + 1) * X ^ 2 ≤ R := by
    have := Nat.lt_div_iff_mul_lt hX2 |>.mp hi
    nlinarith [Nat.div_mul_le_self R (X ^ 2)]
  have hiR' : ((i + 1 : ℕ) : ℤ) * (X : ℤ) ^ 2 ≤ R := by exact_mod_cast hiR
  have hR1 : (1 : ℤ) ≤ R := by
    have : 1 * 1 ≤ (i + 1) * X ^ 2 := Nat.mul_le_mul (by omega) (Nat.one_le_iff_ne_zero.mpr hX2.ne')
    have : 1 ≤ R := by omega
    exact_mod_cast this
  -- x₀ + i ≤ X
  have hle : x₀ + i ≤ X := by
    by_contra hc
    push Not at hc
    have h1 := hgrow (X - x₀) (by omega)
    rw [show x₀ + (X - x₀) = X by omega] at h1
    have h3 : ((X - x₀ : ℕ) : ℤ) ≤ i := by push_cast [hx₀X]; omega
    have h4 : ((X - x₀ : ℕ) : ℤ) * (X : ℤ) ^ 2 ≤ i * (X : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    push_cast at hiR' h4
    nlinarith
  have hg := hgrow i hle
  have hmono := Q_mono x₀ ((x₀ + i : ℕ) : ℤ) (by positivity) (by push_cast; omega)
  push_cast at hg hmono hiR'
  refine ⟨?_, by linarith [hx₀.2], by nlinarith⟩
  simp only [mem_Icc]; constructor <;> push_cast <;> omega

/-- **Lattice points.** If `4·Q(A) + R ≤ n` and `n + R ≤ Q(X)` with `A ≤ X`, then at least
`A⁴·⌊R/X²⌋` points `x ∈ [1, X]⁵` have `|ΣQ(x) − n| ≤ R`. -/
lemma count5 (X A R : ℕ) (hX : 1 ≤ X) (hA : A ≤ X) (n : ℤ) (hlo : 4 * Q A + R ≤ n)
    (hhi : n + R ≤ Q X) :
    A ^ 4 * (R / X ^ 2) ≤ #{x ∈ Box 5 X | |(∑ i, Q (x i)) - n| ≤ R} := by
  classical
  choose x₀ hx₀ using hit X R hX
  set B : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => I A
  have hB : #B = A ^ 4 := by
    simp only [B, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
    congr 1; omega
  set φ : (Fin 4 → ℤ) × ℕ → (Fin 5 → ℤ) := fun p =>
    Fin.cons (x₀ (n - ∑ j, Q (p.1 j) - R) + p.2) p.1
  have hyB : ∀ y ∈ B, 0 ≤ ∑ j, Q (y j) ∧ ∑ j, Q (y j) ≤ 4 * Q A := by
    intro y hy
    rw [Fintype.mem_piFinset] at hy
    constructor
    · exact sum_nonneg fun j _ => Q_nonneg _ (by have := mem_Icc.mp (hy j); omega)
    · calc ∑ j, Q (y j) ≤ ∑ _j : Fin 4, Q A :=
            sum_le_sum fun j _ => Q_mono _ _ (by have := mem_Icc.mp (hy j); omega)
              (mem_Icc.mp (hy j)).2
        _ = 4 * Q A := by simp
  have hmaps : ∀ p ∈ B ×ˢ range (R / X ^ 2), φ p ∈ {x ∈ Box 5 X | |(∑ i, Q (x i)) - n| ≤ R} := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    obtain ⟨hs0, hs1⟩ := hyB p.1 hp1
    have h := hx₀ (n - ∑ j, Q (p.1 j) - R) (by omega) (by omega) p.2 (mem_range.mp hp2)
    simp only [mem_filter, φ, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h.1
      · simp only [Fin.cons_succ]
        rw [Fintype.mem_piFinset] at hp1
        have := mem_Icc.mp (hp1 j)
        simp only [mem_Icc]; omega
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [abs_le]; constructor <;> omega
  have hinj : Set.InjOn φ ↑(B ×ˢ range (R / X ^ 2)) := by
    intro p _ p' _ he
    simp only [φ] at he
    obtain ⟨h1, h2⟩ := Fin.cons_inj.mp he
    rw [h2] at h1
    exact Prod.ext h2 (by omega)
  have := card_le_card_of_injOn φ hmaps hinj
  rw [card_product, card_range, hB] at this
  exact this

/-- **Singular integral, lower bound.** If `6LR ≤ N`, `A ≤ X`, `4·Q(A) + R ≤ n` and
`n + R ≤ Q(X)`, then `Re J(n) ≥ (L/(4N))·A⁴·⌊R/X²⌋`.

With `N/L ≈ 2X³/P`, `R ≈ X³/(12P)` and `A = X/4` this is `≍ X²`, the true order of the main term. -/
theorem J_lower (X N L R A n : ℕ) (hX : 1 ≤ X) (hN : 0 < N) (hL : 0 < L) (hR : 6 * L * R ≤ N)
    (hA : A ≤ X) (hlo : 4 * Q A + R ≤ n) (hhi : (n : ℤ) + R ≤ Q X) :
    (L : ℝ) / (4 * N) * (A ^ 4 * (R / X ^ 2) : ℕ) ≤ (Jw 5 X N L n).re := by
  have hc := count5 X A R hX hA n hlo hhi
  have hsub : {x ∈ Box 5 X | |(∑ i, Q (x i)) - (n : ℤ)| ≤ R} ⊆
      {x ∈ Box 5 X | |(((∑ i, Q (x i) : ℤ) : ℝ) - n)| * (6 * L) ≤ N} := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h1 : |(((∑ i, Q (x i) : ℤ) : ℝ) - n)| ≤ R := by
      have := hx.2
      have : ((|(∑ i, Q (x i)) - (n : ℤ)| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; exact this
    have h2 : (6 * L * R : ℝ) ≤ N := by exact_mod_cast hR
    have hLr : (0 : ℝ) ≤ 6 * L := by positivity
    nlinarith [abs_nonneg ((((∑ i, Q (x i) : ℤ) : ℝ) - n))]
  have h3 := card_le_card hsub
  have h4 := Jw_lower 5 X N L n hN hL
  have h5 : ((A ^ 4 * (R / X ^ 2) : ℕ) : ℝ) ≤
      #{x ∈ Box 5 X | |(((∑ i, Q (x i) : ℤ) : ℝ) - n)| * (6 * L) ≤ N} := by
    exact_mod_cast le_trans hc h3
  calc (L : ℝ) / (4 * N) * (A ^ 4 * (R / X ^ 2) : ℕ)
      ≤ (L : ℝ) / (4 * N) * #{x ∈ Box 5 X | |(((∑ i, Q (x i) : ℤ) : ℝ) - n)| * (6 * L) ≤ N} :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ ≤ _ := h4

end Weyl

#print axioms Weyl.J_lower
