import Proofs.Weyl

/-!
# Hua's lemma for tetrahedral numbers

Milestone (b) of the circle method. With `Q(x) = (x³ − x)/6` (so `Q(x+1)` is the `x`-th tetrahedral
number), let `J₄(X)` be the number of solutions of

  Q(x₁) + Q(x₂) + Q(x₃) + Q(x₄) = Q(y₁) + Q(y₂) + Q(y₃) + Q(y₄),   1 ≤ xᵢ, yᵢ ≤ X.

This equals the eighth moment `∫₀¹ |f(α)|⁸ dα` of the Weyl sum. **Hua's lemma** says
`J₄(X) ≪ X⁵·(divisor bounds)`, i.e. `≪ X^{5+ε}`.

We work with finite Fourier sums `∑_{j<N} e(jm/N)` in place of integrals; they detect `m = 0`
exactly once `|m| < N`.
-/

namespace Weyl

open Complex Finset

/-! ### Integer-valued `Q` -/

/-- `Q(x) = (x³ − x)/6`, an integer. -/
def Q (x : ℤ) : ℤ := (x ^ 3 - x) / 6

lemma six_dvd (x : ℤ) : (6 : ℤ) ∣ x ^ 3 - x := by
  have h : ((x ^ 3 - x : ℤ) : ZMod 6) = 0 := by
    push_cast
    generalize (x : ZMod 6) = z
    revert z; decide
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp h

lemma six_Q (x : ℤ) : 6 * Q x = x ^ 3 - x := by
  unfold Q; exact Int.mul_ediv_cancel' (six_dvd x)

lemma P_eq_Q (x : ℤ) : P x = (Q x : ℝ) := by
  have h : ((6 * Q x : ℤ) : ℝ) = ((x ^ 3 - x : ℤ) : ℝ) := by rw [six_Q]
  push_cast at h
  unfold P; linarith

/-- `6·(Q a − Q b) = (a − b)·(a² + ab + b² − 1)`. -/
lemma six_Q_sub (a b : ℤ) : 6 * (Q a - Q b) = (a - b) * (a ^ 2 + a * b + b ^ 2 - 1) := by
  have := six_Q a; have := six_Q b; linear_combination (six_Q a) - (six_Q b)

/-- The second difference: `2·(Q(y+k+h) − Q(y+k) − Q(y+h) + Q(y)) = h·k·(2y + h + k)`. -/
lemma two_Q_second_diff (h k y : ℤ) :
    2 * (Q (y + k + h) - Q (y + k) - (Q (y + h) - Q y)) = h * k * (2 * y + h + k) := by
  have e1 := six_Q (y + k + h); have e2 := six_Q (y + k)
  have e3 := six_Q (y + h); have e4 := six_Q y
  have : 6 * (2 * (Q (y + k + h) - Q (y + k) - (Q (y + h) - Q y))) =
      6 * (h * k * (2 * y + h + k)) := by linear_combination 2 * e1 - 2 * e2 - 2 * e3 + 2 * e4
  linarith

lemma Q_nonneg (x : ℤ) (hx : 0 ≤ x) : 0 ≤ Q x := by
  have h6 := six_Q x
  have : 0 ≤ x ^ 3 - x := by
    rcases eq_or_lt_of_le hx with h | h
    · rw [← h]; norm_num
    · have h1 : 0 ≤ x - 1 := by omega
      have := mul_nonneg (mul_nonneg hx h1) (by omega : (0 : ℤ) ≤ x + 1)
      nlinarith
  omega

lemma Q_le (x : ℤ) (X : ℕ) (hx : 0 ≤ x) (hX : x ≤ X) : Q x ≤ (X : ℤ) ^ 3 := by
  have := six_Q x
  have h3 : x ^ 3 ≤ (X : ℤ) ^ 3 := pow_le_pow_left₀ hx hX 3
  have hX3 : (0 : ℤ) ≤ (X : ℤ) ^ 3 := by positivity
  linarith

/-- `Q` is injective on the positive integers. -/
lemma Q_inj (a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Q a = Q b) : a = b := by
  have := six_Q_sub a b
  rw [h, sub_self, mul_zero] at this
  rcases mul_eq_zero.mp this.symm with h1 | h1
  · linarith
  · nlinarith

/-! ### Detecting zero with `∑_{j<N} e(jm/N)` -/

lemma e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    have hpi := Real.pi_pos
    nlinarith [h]
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- `∑_{j<N} e(j·m/N) = N` if `N ∣ m`, and `0` otherwise. -/
lemma orth (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ j ∈ range N, e ((j : ℝ) / N * m) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hpow : ∀ j : ℕ, e ((j : ℝ) / N * m) = e ((m : ℝ) / N) ^ j := by
    intro j; rw [← e_natCast_mul]; congr 1; ring
  simp only [hpow]
  split_ifs with hd
  · obtain ⟨t, rfl⟩ := hd
    have : e (((N * t : ℤ) : ℝ) / N) = 1 := by
      rw [e_eq_one_iff]; exact ⟨t, by push_cast; field_simp⟩
    rw [this]; simp
  · have hr : e ((m : ℝ) / N) ≠ 1 := by
      rw [Ne, e_eq_one_iff]
      rintro ⟨n, hn⟩
      apply hd
      refine ⟨n, ?_⟩
      have : (m : ℝ) = N * n := by field_simp at hn; linarith
      exact_mod_cast this
    have hN' : e ((m : ℝ) / N) ^ N = 1 := by
      rw [← e_natCast_mul, e_eq_one_iff]; exact ⟨m, by field_simp⟩
    rw [geom_sum_eq hr, hN', sub_self, zero_div]

/-- Averaging detects `m = 0` once `|m| < N`. -/
lemma orth_zero (N : ℕ) (hN : 0 < N) (m : ℤ) (hm : |m| < N) :
    ∑ j ∈ range N, e ((j : ℝ) / N * m) = if m = 0 then (N : ℂ) else 0 := by
  rw [orth N hN m]
  by_cases h0 : m = 0
  · simp [h0]
  · have : ¬ (N : ℤ) ∣ m := fun hd => h0 (Int.eq_zero_of_abs_lt_dvd hd hm)
    simp [this, h0]

/-! ### The fourth moment `J₂` -/

/-- `[1, X]` as a finset of integers. -/
abbrev I (X : ℕ) : Finset ℤ := Icc 1 (X : ℤ)

/-- `R(m)`: the number of `(b, d) ∈ [1,X]²` with `Q(d) − Q(b) = m`. -/
def R (X : ℕ) (m : ℤ) : ℕ := ∑ b ∈ I X, ∑ d ∈ I X, if Q d - Q b = m then 1 else 0

lemma R_zero (X : ℕ) : R X 0 ≤ X := by
  unfold R
  have : ∀ b ∈ I X, ∑ d ∈ I X, (if Q d - Q b = 0 then 1 else 0) ≤ 1 := by
    intro b hb
    rw [sum_boole]
    have hsub : {d ∈ I X | Q d - Q b = 0} ⊆ {b} := by
      intro d hd
      simp only [mem_filter, mem_Icc] at hd hb
      rw [mem_singleton]
      exact Q_inj d b hd.1.1 hb.1 (by linarith [hd.2])
    simpa using card_le_card hsub
  calc ∑ b ∈ I X, ∑ d ∈ I X, (if Q d - Q b = 0 then 1 else 0) ≤ ∑ b ∈ I X, 1 :=
        sum_le_sum this
    _ = X := by simp

/-- For `m ≠ 0`: `R(m) ≤ 2·τ(6|m|)`. A pair is fixed by `h = d − b`, and `h ∣ 6m`. -/
lemma R_ne_zero (X : ℕ) (m : ℤ) (hm : m ≠ 0) : R X m ≤ 2 * (6 * m.natAbs).divisors.card := by
  unfold R
  rw [← sum_product' (f := fun b d => if Q d - Q b = m then 1 else 0), sum_boole]
  set T := {p ∈ I X ×ˢ I X | Q p.2 - Q p.1 = m}
  have hinj : Set.InjOn (fun p : ℤ × ℤ => ((p.2 - p.1).natAbs, decide (p.2 - p.1 < 0))) T := by
    intro p hp p' hp' he
    simp only [T, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp hp'
    simp only [Prod.mk.injEq, decide_eq_decide] at he
    have hh : p.2 - p.1 = p'.2 - p'.1 := by omega
    set h := p.2 - p.1 with hhd
    have hh0 : h ≠ 0 := by
      intro h0
      have : p.2 = p.1 := by omega
      rw [this, sub_self] at hp; exact hm hp.2.symm
    have e1 := six_Q_sub p.2 p.1
    have e2 := six_Q_sub p'.2 p'.1
    rw [hp.2] at e1; rw [hp'.2] at e2
    have hd1 : p.2 = p.1 + h := by omega
    have hd2 : p'.2 = p'.1 + h := by omega
    rw [hd1, show p.1 + h - p.1 = h by ring] at e1
    rw [hd2, show p'.1 + h - p'.1 = h by ring] at e2
    have key : 3 * h * ((p.1 - p'.1) * (p.1 + p'.1 + h)) = 0 := by
      linear_combination e2 - e1
    have hpos : p.1 + p'.1 + h ≠ 0 := by omega
    have : p.1 - p'.1 = 0 := by
      rcases mul_eq_zero.mp key with h1 | h1
      · exfalso; omega
      · exact (mul_eq_zero.mp h1).resolve_right hpos
    exact Prod.ext (by omega) (by omega)
  have hmaps : ∀ p ∈ T, ((p.2 - p.1).natAbs, decide (p.2 - p.1 < 0)) ∈
      (6 * m.natAbs).divisors ×ˢ (univ : Finset Bool) := by
    intro p hp
    simp only [T, mem_filter] at hp
    simp only [mem_product, Nat.mem_divisors, mem_univ, and_true]
    refine ⟨?_, by have := Int.natAbs_pos.mpr hm; omega⟩
    have e := six_Q_sub p.2 p.1
    rw [hp.2] at e
    have : (p.2 - p.1) ∣ 6 * m := ⟨_, e⟩
    have := Int.natAbs_dvd_natAbs.mpr this
    rwa [Int.natAbs_mul] at this
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_univ, Fintype.card_bool] at this
  simp only [Nat.cast_id]
  omega

/-- The number of solutions of `Q(x₁) + Q(x₂) = Q(y₁) + Q(y₂)` in `[1, X]`. -/
def J2 (X : ℕ) : ℕ :=
  ∑ a ∈ I X, ∑ b ∈ I X, ∑ c ∈ I X, ∑ d ∈ I X, if Q a + Q b - Q c - Q d = 0 then 1 else 0

/-- **Fourth moment.** If every `n ≤ X³` has at most `D` divisors, `J₂(X) ≤ X² + 2D·X²`. -/
theorem J2_le (X D : ℕ) (hD : ∀ n, 1 ≤ n → n ≤ X ^ 3 → n.divisors.card ≤ D) :
    J2 X ≤ X * X + X * X * (2 * D) := by
  unfold J2
  have hre : ∀ a ∈ I X, ∑ b ∈ I X, ∑ c ∈ I X, ∑ d ∈ I X,
      (if Q a + Q b - Q c - Q d = 0 then 1 else 0) = ∑ c ∈ I X, R X (Q a - Q c) := by
    intro a _
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
    split_ifs with h1 h2 h2 <;> omega
  rw [sum_congr rfl hre]
  have hbound : ∀ a ∈ I X, ∀ c ∈ I X, R X (Q a - Q c) ≤ if a = c then X else 2 * D := by
    intro a ha c hc
    simp only [mem_Icc] at ha hc
    split_ifs with hac
    · rw [hac, sub_self]; exact R_zero X
    · have hne : Q a - Q c ≠ 0 := fun h => hac (Q_inj a c ha.1 hc.1 (by linarith))
      refine le_trans (R_ne_zero X _ hne) ?_
      have h6 : 6 * (Q a - Q c).natAbs ≤ X ^ 3 := by
        have ea := six_Q a
        have ec := six_Q c
        have ha3 : a ^ 3 ≤ (X : ℤ) ^ 3 := pow_le_pow_left₀ (by omega) ha.2 3
        have hc3 : c ^ 3 ≤ (X : ℤ) ^ 3 := pow_le_pow_left₀ (by omega) hc.2 3
        have hqa := Q_nonneg a (by omega)
        have hqc := Q_nonneg c (by omega)
        have h5 : |6 * (Q a - Q c)| ≤ (X : ℤ) ^ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        have : ((6 * (Q a - Q c).natAbs : ℕ) : ℤ) ≤ ((X ^ 3 : ℕ) : ℤ) := by
          push_cast
          rw [abs_mul] at h5
          simpa using h5
        exact_mod_cast this
      have := hD (6 * (Q a - Q c).natAbs) (by have := Int.natAbs_pos.mpr hne; omega) h6
      omega
  calc ∑ a ∈ I X, ∑ c ∈ I X, R X (Q a - Q c)
      ≤ ∑ a ∈ I X, ∑ c ∈ I X, ((if a = c then X else 0) + 2 * D) := by
        refine sum_le_sum fun a ha => sum_le_sum fun c hc => ?_
        have := hbound a ha c hc
        split_ifs at this ⊢ <;> omega
    _ = ∑ a ∈ I X, (X + X * (2 * D)) := by
        refine sum_congr rfl fun a ha => ?_
        rw [sum_add_distrib, sum_ite_eq, if_pos ha]
        simp
    _ = X * X + X * X * (2 * D) := by simp; ring

/-! ### Exact differencing and the expansion of `|f|⁴` -/

/-- Differencing as an identity: `S·S̄ = ∑_h ∑_y e(φ(y+h) − φ(y))`. -/
lemma diff_eq (φ : ℤ → ℝ) (A B : ℤ) (L : ℕ) (hL : B - A ≤ L) :
    (∑ x ∈ Icc A B, e (φ x)) * (starRingEnd ℂ) (∑ x ∈ Icc A B, e (φ x)) =
      ∑ h ∈ Icc (-(L : ℤ)) L, ∑ y ∈ Icc (max A (A - h)) (min B (B - h)), e (φ (y + h) - φ y) := by
  set I' := Icc A B
  have hprod : (∑ x ∈ I', e (φ x)) * (starRingEnd ℂ) (∑ x ∈ I', e (φ x)) =
      ∑ p ∈ I' ×ˢ I', e (φ p.1 - φ p.2) := by
    rw [map_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← e_neg, ← e_add, sub_eq_add_neg]
  rw [hprod, ← sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 - p.2) (t := Icc (-(L : ℤ)) L)]
  · refine sum_congr rfl fun h _ => ?_
    refine sum_nbij' (fun p => p.2) (fun y => (y + h, y)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [I', mem_filter, mem_product, mem_Icc] at hp
      simp only [mem_Icc]; omega
    · intro y hy
      simp only [mem_Icc] at hy
      simp only [I', mem_filter, mem_product, mem_Icc]; omega
    · intro p hp
      simp only [I', mem_filter, mem_product, mem_Icc] at hp
      ext <;> simp <;> omega
    · intro y _; rfl
    · intro p hp
      simp only [I', mem_filter, mem_product, mem_Icc] at hp
      have : p.1 = p.2 + h := by omega
      rw [this]
  · intro p hp
    simp only [I', mem_product, mem_Icc] at hp
    simp only [mem_Icc]; omega

/-- 4-tuples `(a, b, c, d) ∈ [1, X]⁴`. -/
abbrev V (X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) := I X ×ˢ I X ×ˢ I X ×ˢ I X

/-- `W(a, b, c, d) = Q(a) + Q(b) − Q(c) − Q(d)`. -/
def W (z : ℤ × ℤ × ℤ × ℤ) : ℤ := Q z.1 + Q z.2.1 - Q z.2.2.1 - Q z.2.2.2

/-- The Weyl sum with integer phases. -/
noncomputable def fQ (α : ℝ) (X : ℕ) : ℂ := ∑ x ∈ I X, e (α * (Q x : ℝ))

lemma norm_sq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `|f(α)|⁴ = ∑_{(a,b,c,d)} e(α·W)`. -/
lemma norm_four_eq (α : ℝ) (X : ℕ) :
    ((‖fQ α X‖ ^ 4 : ℝ) : ℂ) = ∑ z ∈ V X, e (α * (W z : ℝ)) := by
  have h2 := norm_sq_eq (fQ α X)
  have hconj : (starRingEnd ℂ) (fQ α X) = ∑ x ∈ I X, e (-(α * (Q x : ℝ))) := by
    rw [fQ, map_sum]; exact sum_congr rfl fun x _ => (e_neg _).symm
  have : ((‖fQ α X‖ ^ 4 : ℝ) : ℂ) = (starRingEnd ℂ) (fQ α X) * (starRingEnd ℂ) (fQ α X) *
      (fQ α X * fQ α X) := by
    rw [show ‖fQ α X‖ ^ 4 = (‖fQ α X‖ ^ 2) ^ 2 by ring]; push_cast at h2 ⊢; rw [h2]; ring
  rw [this, hconj, fQ]
  simp only [sum_mul, mul_sum, sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  rw [← e_add, ← e_add, ← e_add]
  congr 1; unfold W; push_cast; ring

/-! ### The eighth moment -/

/-- Shifts `|h| ≤ X`. -/
abbrev H (X : ℕ) : Finset ℤ := Icc (-(X : ℤ)) X

/-- The `y` with `y, y + h ∈ [1, X]`. -/
abbrev Jh (X : ℕ) (h : ℤ) : Finset ℤ := Icc (max 1 (1 - h)) (min (X : ℤ) (X - h))

/-- The `y` with `y, y + h, y + k, y + h + k ∈ [1, X]`. -/
abbrev Jhk (X : ℕ) (h k : ℤ) : Finset ℤ :=
  Icc (max (max 1 (1 - h)) (max 1 (1 - h) - k)) (min (min (X : ℤ) (X - h)) (min (X : ℤ) (X - h) - k))

/-- The second difference `Δ_{h,k} Q(y)`. -/
def Δ (h k y : ℤ) : ℤ := Q (y + k + h) - Q (y + k) - (Q (y + h) - Q y)

/-- The once-differenced sum `S_h(α) = ∑_y e(α(Q(y+h) − Q(y)))`. -/
noncomputable def S (X : ℕ) (h : ℤ) (α : ℝ) : ℂ :=
  ∑ y ∈ Jh X h, e (α * (Q (y + h) : ℝ) - α * (Q y : ℝ))

/-- Pointwise: `|f|⁴ ≤ (2X+1)·∑_h |S_h|²`. -/
lemma four_le (α : ℝ) (X : ℕ) :
    ‖fQ α X‖ ^ 4 ≤ (2 * X + 1) * ∑ h ∈ H X, ‖S X h α‖ ^ 2 := by
  have h1 := differencing (fun x => α * (Q x : ℝ)) 1 X X (by omega)
  have hcard : ((H X).card : ℝ) = 2 * X + 1 := by
    rw [Int.card_Icc]
    have : ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 := by omega
    rw [this]; push_cast; ring
  have hCS := sq_sum_le_card_mul_sum_sq (s := H X) (f := fun h => ‖S X h α‖)
  calc ‖fQ α X‖ ^ 4 = (‖fQ α X‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ h ∈ H X, ‖S X h α‖) ^ 2 := by
        gcongr
        exact h1
    _ ≤ (2 * X + 1) * ∑ h ∈ H X, ‖S X h α‖ ^ 2 := by rw [← hcard]; exact hCS

/-- `|S_h(α)|² = ∑_k ∑_y e(α·Δ_{h,k}(y))`. -/
lemma S_sq (α : ℝ) (X : ℕ) (h : ℤ) :
    ((‖S X h α‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ H X, ∑ y ∈ Jhk X h k, e (α * (Δ h k y : ℝ)) := by
  rw [norm_sq_eq, S]
  rw [diff_eq (fun y => α * (Q (y + h) : ℝ) - α * (Q y : ℝ)) (max 1 (1 - h)) (min (X : ℤ) (X - h))
    X (by omega)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  congr 1; unfold Δ; push_cast; ring

/-- `J₄(X)`: solutions of `Q(a)+Q(b)−Q(c)−Q(d) = Q(a')+Q(b')−Q(c')−Q(d')`, all in `[1, X]`. -/
def J4 (X : ℕ) : ℕ := ∑ z ∈ V X, ∑ z' ∈ V X, if W z = W z' then 1 else 0

/-- The count for the differenced equation `W(z) + Δ_{h,k}(y) = 0`. -/
def C (X : ℕ) : ℕ :=
  ∑ z ∈ V X, ∑ h ∈ H X, ∑ k ∈ H X, ∑ y ∈ Jhk X h k, if W z + Δ h k y = 0 then 1 else 0

lemma Q_range (x : ℤ) (X : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ X) : 0 ≤ Q x ∧ Q x ≤ (X : ℤ) ^ 3 :=
  ⟨Q_nonneg x (by omega), Q_le x X (by omega) h2⟩

lemma W_bound (X : ℕ) (z : ℤ × ℤ × ℤ × ℤ) (hz : z ∈ V X) : |W z| ≤ 2 * (X : ℤ) ^ 3 := by
  simp only [mem_product, mem_Icc] at hz
  have a := Q_range _ X hz.1.1 hz.1.2
  have b := Q_range _ X hz.2.1.1 hz.2.1.2
  have c := Q_range _ X hz.2.2.1.1 hz.2.2.1.2
  have d := Q_range _ X hz.2.2.2.1 hz.2.2.2.2
  unfold W; rw [abs_le]; constructor <;> linarith

lemma Δ_bound (X : ℕ) (h k y : ℤ) (hy : y ∈ Jhk X h k) : |Δ h k y| ≤ 2 * (X : ℤ) ^ 3 := by
  simp only [mem_Icc] at hy
  have a := Q_range (y + k + h) X (by omega) (by omega)
  have b := Q_range (y + k) X (by omega) (by omega)
  have c := Q_range (y + h) X (by omega) (by omega)
  have d := Q_range y X (by omega) (by omega)
  unfold Δ; rw [abs_le]; constructor <;> linarith

/-- **The eighth moment is controlled by the differenced count:** `J₄(X) ≤ (2X+1)·C(X)`. -/
theorem J4_le_C (X : ℕ) : (J4 X : ℝ) ≤ (2 * X + 1) * (C X : ℝ) := by
  set N := 4 * X ^ 3 + 1
  have hN : 0 < N := by omega
  have hNz : (4 : ℤ) * X ^ 3 < N := by simp only [N]; push_cast; omega
  set α : ℕ → ℝ := fun j => (j : ℝ) / N
  -- (i) the eighth moment
  have hi : ∑ j ∈ range N, ((‖fQ (α j) X‖ ^ 8 : ℝ) : ℂ) = (N : ℂ) * (J4 X : ℂ) := by
    have hpt : ∀ j, ((‖fQ (α j) X‖ ^ 8 : ℝ) : ℂ) =
        ∑ z ∈ V X, ∑ z' ∈ V X, e (α j * ((W z - W z' : ℤ) : ℝ)) := by
      intro j
      have h4 := norm_four_eq (α j) X
      have h4c : ((‖fQ (α j) X‖ ^ 4 : ℝ) : ℂ) = ∑ z' ∈ V X, e (-(α j * (W z' : ℝ))) := by
        rw [← Complex.conj_ofReal, h4, map_sum]
        exact sum_congr rfl fun z _ => (e_neg _).symm
      have hprod : ((‖fQ (α j) X‖ ^ 8 : ℝ) : ℂ) = (∑ z ∈ V X, e (α j * (W z : ℝ))) *
          ∑ z' ∈ V X, e (-(α j * (W z' : ℝ))) := by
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
      have := W_bound X z hz; have := W_bound X z' hz'
      rw [abs_lt]; constructor <;> [skip; skip] <;>
        · rw [abs_le] at *; omega
    have := orth_zero N hN (W z - W z') hb
    simp only [α]
    rw [show ∑ j ∈ range N, e ((j : ℝ) / N * ((W z - W z' : ℤ) : ℝ)) =
      if W z - W z' = 0 then (N : ℂ) else 0 from this]
    split_ifs with h1 h2 h2 <;> first | omega | simp
  -- (ii) the weighted fourth moment
  have hii : ∑ j ∈ range N, ((‖fQ (α j) X‖ ^ 4 * ∑ h ∈ H X, ‖S X h (α j)‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * (C X : ℂ) := by
    have hpt : ∀ j, ((‖fQ (α j) X‖ ^ 4 * ∑ h ∈ H X, ‖S X h (α j)‖ ^ 2 : ℝ) : ℂ) =
        ∑ z ∈ V X, ∑ h ∈ H X, ∑ k ∈ H X, ∑ y ∈ Jhk X h k,
          e (α j * ((W z + Δ h k y : ℤ) : ℝ)) := by
      intro j
      push_cast
      rw [show ((‖fQ (α j) X‖ : ℂ)) ^ 4 = (((‖fQ (α j) X‖ ^ 4 : ℝ)) : ℂ) by push_cast; rfl,
        norm_four_eq, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [show ((‖S X h (α j)‖ : ℂ)) ^ 2 = (((‖S X h (α j)‖ ^ 2 : ℝ)) : ℂ) by push_cast; rfl,
        S_sq, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [← e_add]; congr 1; push_cast; ring
    simp only [hpt]
    simp only [C, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    have hb : |W z + Δ h k y| < N := by
      have := W_bound X z hz; have := Δ_bound X h k y hy
      rw [abs_le] at *; rw [abs_lt]; constructor <;> omega
    have := orth_zero N hN (W z + Δ h k y) hb
    simp only [α]
    rw [this]
    split_ifs <;> simp
  -- combine
  have hreal1 : ∑ j ∈ range N, ‖fQ (α j) X‖ ^ 8 = (N : ℝ) * J4 X := by
    have := hi; push_cast at this ⊢; exact_mod_cast this
  have hreal2 : ∑ j ∈ range N, ‖fQ (α j) X‖ ^ 4 * ∑ h ∈ H X, ‖S X h (α j)‖ ^ 2 = (N : ℝ) * C X := by
    have := hii; push_cast at this ⊢; exact_mod_cast this
  have hle : ∑ j ∈ range N, ‖fQ (α j) X‖ ^ 8 ≤
      (2 * X + 1) * ∑ j ∈ range N, ‖fQ (α j) X‖ ^ 4 * ∑ h ∈ H X, ‖S X h (α j)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := four_le (α j) X
    have h0 : 0 ≤ ‖fQ (α j) X‖ ^ 4 := by positivity
    calc ‖fQ (α j) X‖ ^ 8 = ‖fQ (α j) X‖ ^ 4 * ‖fQ (α j) X‖ ^ 4 := by ring
      _ ≤ ‖fQ (α j) X‖ ^ 4 * ((2 * X + 1) * ∑ h ∈ H X, ‖S X h (α j)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  rw [hreal1, hreal2] at hle
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith

/-! ### Counting the differenced equation -/

lemma Δ_eq (h k y : ℤ) : 2 * Δ h k y = h * k * (2 * y + h + k) := two_Q_second_diff h k y

lemma mem_Jhk (X : ℕ) (h k y : ℤ) (hy : y ∈ Jhk X h k) :
    1 ≤ y ∧ y ≤ X ∧ 1 ≤ y + h ∧ y + h ≤ X ∧ 1 ≤ y + k ∧ y + k ≤ X ∧
      1 ≤ y + h + k ∧ y + h + k ≤ X := by
  simp only [mem_Icc] at hy; omega

lemma card_Jhk (X : ℕ) (h k : ℤ) : (Jhk X h k).card ≤ X := by
  rw [Int.card_Icc]; omega

/-- Pairs `(u, v)` of divisors of `n` with `u·v ∣ n`. -/
def E (n : ℕ) : ℕ := ((n.divisors ×ˢ n.divisors).filter (fun p => p.1 * p.2 ∣ n)).card

/-- For `h·k ≠ 0` there is at most one `y`, and only when `h·k ∣ 2W` and `W ≠ 0`. -/
lemma inner_le (X : ℕ) (w h k : ℤ) (hk : h * k ≠ 0) :
    ∑ y ∈ Jhk X h k, (if w + Δ h k y = 0 then 1 else 0) ≤
      if h * k ∣ 2 * w ∧ w ≠ 0 then 1 else 0 := by
  rw [sum_boole]
  simp only [Nat.cast_id]
  have hle1 : #{y ∈ Jhk X h k | w + Δ h k y = 0} ≤ 1 := by
    rw [card_le_one]
    intro y hy y' hy'
    simp only [mem_filter] at hy hy'
    have e1 := Δ_eq h k y
    have e2 := Δ_eq h k y'
    have : h * k * (2 * y + h + k) = h * k * (2 * y' + h + k) := by linarith [hy.2, hy'.2]
    have := mul_left_cancel₀ hk this
    omega
  split_ifs with hc
  · exact hle1
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro y hy hw
    apply hc
    have e := Δ_eq h k y
    obtain ⟨_, _, _, _, _, _, h7, _⟩ := mem_Jhk X h k y hy
    refine ⟨⟨-(2 * y + h + k), by linarith⟩, ?_⟩
    intro hw0
    rw [hw0, zero_add] at hw
    rw [hw, mul_zero] at e
    rcases mul_eq_zero.mp e.symm with h1 | h1
    · exact hk h1
    · omega

/-- Pairs `(h, k)` with `h·k ≠ 0` and `h·k ∣ m`: at most `4·E(|m|)`. -/
lemma pairs_le (X : ℕ) (m : ℤ) (hm : m ≠ 0) :
    #{p ∈ H X ×ˢ H X | p.1 * p.2 ≠ 0 ∧ p.1 * p.2 ∣ m} ≤ 4 * E m.natAbs := by
  set T := {p ∈ H X ×ˢ H X | p.1 * p.2 ≠ 0 ∧ p.1 * p.2 ∣ m}
  have hinj : Set.InjOn (fun p : ℤ × ℤ => ((p.1.natAbs, p.2.natAbs),
      (decide (p.1 < 0), decide (p.2 < 0)))) T := by
    intro p _ p' _ he
    simp only [Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he
    exact Prod.ext (by omega) (by omega)
  have hmaps : ∀ p ∈ T, ((p.1.natAbs, p.2.natAbs), (decide (p.1 < 0), decide (p.2 < 0))) ∈
      ((m.natAbs.divisors ×ˢ m.natAbs.divisors).filter (fun q => q.1 * q.2 ∣ m.natAbs)) ×ˢ
        (univ : Finset (Bool × Bool)) := by
    intro p hp
    simp only [T, mem_filter] at hp
    obtain ⟨-, hne, hd⟩ := hp
    have hd' : p.1.natAbs * p.2.natAbs ∣ m.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hd
    have hm0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
    simp only [mem_product, mem_filter, Nat.mem_divisors, mem_univ, and_true]
    exact ⟨⟨⟨Dvd.dvd.trans (dvd_mul_right _ _) hd', hm0⟩,
      ⟨Dvd.dvd.trans (dvd_mul_left _ _) hd', hm0⟩⟩, hd'⟩
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_univ] at this
  simp only [Fintype.card_prod, Fintype.card_bool] at this
  unfold E; omega

lemma zero_pairs_le (X : ℕ) : #{p ∈ H X ×ˢ H X | p.1 * p.2 = 0} ≤ 4 * X + 2 := by
  have hsub : {p ∈ H X ×ˢ H X | p.1 * p.2 = 0} ⊆ ({0} ×ˢ H X) ∪ (H X ×ˢ {0}) := by
    intro p hp
    simp only [mem_filter, mem_product, mul_eq_zero] at hp
    simp only [mem_union, mem_product, mem_singleton]
    rcases hp.2 with h | h
    · left; exact ⟨h, hp.1.2⟩
    · right; exact ⟨hp.1.1, h⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le ({0} ×ˢ H X) (H X ×ˢ {0})
  rw [card_product, card_product, card_singleton, Int.card_Icc] at h2
  omega

/-- For each `z`: the number of `(h, k, y)` is at most
`[W(z) = 0]·(4X+2)·X + 4·E(2|W(z)|)` (the last only when `W(z) ≠ 0`). -/
lemma per_z (X : ℕ) (w : ℤ) :
    ∑ h ∈ H X, ∑ k ∈ H X, ∑ y ∈ Jhk X h k, (if w + Δ h k y = 0 then 1 else 0) ≤
      (if w = 0 then (4 * X + 2) * X else 0) + (if w ≠ 0 then 4 * E (2 * w).natAbs else 0) := by
  rw [← sum_product' (f := fun h k => ∑ y ∈ Jhk X h k, (if w + Δ h k y = 0 then 1 else 0))]
  have hsplit : ∀ p ∈ H X ×ˢ H X, ∑ y ∈ Jhk X p.1 p.2, (if w + Δ p.1 p.2 y = 0 then 1 else 0) ≤
      (if p.1 * p.2 = 0 then (if w = 0 then X else 0) else 0) +
      (if p.1 * p.2 ≠ 0 ∧ p.1 * p.2 ∣ 2 * w ∧ w ≠ 0 then 1 else 0) := by
    intro p _
    by_cases hk : p.1 * p.2 = 0
    · have hΔ : ∀ y, Δ p.1 p.2 y = 0 := fun y => by
        have := Δ_eq p.1 p.2 y; rw [hk, zero_mul] at this; omega
      simp only [hΔ, add_zero, hk, if_true, ne_eq, not_true_eq_false, false_and, if_false,
        add_zero]
      split_ifs with hw
      · simp only [if_true, sum_const, smul_eq_mul, mul_one]; exact card_Jhk X _ _
      · simp [hw]
    · have := inner_le X w p.1 p.2 hk
      simp only [hk, if_false, zero_add, ne_eq, not_false_eq_true, true_and]
      exact this
  refine le_trans (sum_le_sum hsplit) ?_
  rw [sum_add_distrib]
  apply add_le_add
  · split_ifs with hw
    · rw [← sum_filter]
      simp only [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (zero_pairs_le X)
    · simp
  · split_ifs with hw
    · rw [sum_boole]; simp only [Nat.cast_id]
      have hsub : {p ∈ H X ×ˢ H X | p.1 * p.2 ≠ 0 ∧ p.1 * p.2 ∣ 2 * w ∧ w ≠ 0} ⊆
          {p ∈ H X ×ˢ H X | p.1 * p.2 ≠ 0 ∧ p.1 * p.2 ∣ 2 * w} := by
        intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      exact le_trans (card_le_card hsub) (pairs_le X (2 * w) (by omega))
    · rw [Nat.le_zero, sum_eq_zero]
      intro p _; simp [hw]

lemma J2_eq (X : ℕ) : ∑ z ∈ V X, (if W z = 0 then 1 else 0) = J2 X := by
  simp only [V, sum_product, J2, W]; rfl

/-- **Bound for the differenced count:** `C(X) ≤ (4X+2)·X·J₂(X) + 4X⁴·D₂`, where `D₂` bounds
`E(n)` for `n ≤ 4X³`. -/
theorem C_le (X D₂ : ℕ) (hD₂ : ∀ n, 1 ≤ n → n ≤ 4 * X ^ 3 → E n ≤ D₂) :
    C X ≤ (4 * X + 2) * X * J2 X + 4 * X ^ 4 * D₂ := by
  unfold C
  calc ∑ z ∈ V X, ∑ h ∈ H X, ∑ k ∈ H X, ∑ y ∈ Jhk X h k,
        (if W z + Δ h k y = 0 then 1 else 0)
      ≤ ∑ z ∈ V X, ((if W z = 0 then (4 * X + 2) * X else 0) + 4 * D₂) := by
        refine sum_le_sum fun z hz => le_trans (per_z X (W z)) ?_
        apply add_le_add le_rfl
        split_ifs with hw
        · have hb := W_bound X z hz
          have : (2 * W z).natAbs ≤ 4 * X ^ 3 := by
            have h5 : |2 * W z| ≤ 4 * (X : ℤ) ^ 3 := by rw [abs_mul]; norm_num; linarith
            have : (((2 * W z).natAbs : ℕ) : ℤ) ≤ ((4 * X ^ 3 : ℕ) : ℤ) := by
              rw [Int.natCast_natAbs]; push_cast; exact h5
            exact_mod_cast this
          have := hD₂ _ (by have := Int.natAbs_pos.mpr (show 2 * W z ≠ 0 by omega); omega) this
          omega
        · omega
    _ = (4 * X + 2) * X * ∑ z ∈ V X, (if W z = 0 then 1 else 0) + (V X).card * (4 * D₂) := by
        rw [sum_add_distrib, mul_sum]
        congr 1
        · refine sum_congr rfl fun z _ => by split_ifs <;> simp
        · simp
    _ = (4 * X + 2) * X * J2 X + 4 * X ^ 4 * D₂ := by
        rw [J2_eq]
        simp only [V, card_product, Int.card_Icc]
        have : ((X : ℤ) + 1 - 1).toNat = X := by omega
        rw [this]; ring

/-- **Hua's lemma for tetrahedral numbers.** Let `D` bound the number of divisors of every
`n ≤ X³`, and `D₂` bound `E(n)` (pairs of divisors `u, v` of `n` with `uv ∣ n`) for `n ≤ 4X³`.
Then the number of solutions of `Q(x₁)+Q(x₂)+Q(x₃)+Q(x₄) = Q(y₁)+Q(y₂)+Q(y₃)+Q(y₄)` with all
variables in `[1, X]` is at most

  `(2X+1)·[(4X+2)·X·(X² + 2D·X²) + 4X⁴·D₂]  =  O(X⁵·(D + D₂))`. -/
theorem hua (X D D₂ : ℕ) (hD : ∀ n, 1 ≤ n → n ≤ X ^ 3 → n.divisors.card ≤ D)
    (hD₂ : ∀ n, 1 ≤ n → n ≤ 4 * X ^ 3 → E n ≤ D₂) :
    (J4 X : ℝ) ≤ (2 * X + 1) * ((4 * X + 2) * X * (X * X + X * X * (2 * D)) + 4 * X ^ 4 * D₂) := by
  have h1 := J4_le_C X
  have h2 := C_le X D₂ hD₂
  have h3 := J2_le X D hD
  have h4 : C X ≤ (4 * X + 2) * X * (X * X + X * X * (2 * D)) + 4 * X ^ 4 * D₂ :=
    le_trans h2 (by gcongr)
  have h5 : (C X : ℝ) ≤ (4 * X + 2) * X * (X * X + X * X * (2 * D)) + 4 * X ^ 4 * D₂ := by
    exact_mod_cast h4
  calc (J4 X : ℝ) ≤ (2 * X + 1) * C X := h1
    _ ≤ _ := by gcongr

end Weyl

#print axioms Weyl.hua
