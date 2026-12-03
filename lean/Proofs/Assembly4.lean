import Proofs.Assembly3

/-! # Assembly, step 4: the mean square of the error term -/

namespace Weyl

open Complex Finset

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 100000 in
lemma hKL_aux (q f : ℝ) (hq : 0 < q) (hf : 0 < f) :
    2 * (12 * q ^ 48) ^ 3 * f / (6912 * q ^ 136) < q ^ 8 * f := by
  rw [div_lt_iff₀ (by positivity)]
  have hpos : 0 < q ^ 144 * f := by positivity
  have e1 : 2 * (12 * q ^ 48) ^ 3 * f = 3456 * (q ^ 144 * f) := by ring
  have e2 : q ^ 8 * f * (6912 * q ^ 136) = 6912 * (q ^ 144 * f) := by ring
  rw [e1, e2]
  generalize q ^ 144 * f = y at hpos ⊢
  linarith

section
variable (Q : ℕ) (hQ : 10 ≤ Q)
include hQ

lemma P_lt_X : PP Q < XX Q := by
  unfold PP XX
  have : Q ^ 8 ≤ Q ^ 48 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have : 0 < Q ^ 8 := by positivity
  omega

lemma fac_ge : 3 ≤ (PP Q).factorial := by
  have h : 3 ≤ PP Q := by
    unfold PP; have : Q ≤ Q ^ 8 := Nat.le_self_pow (by norm_num) Q; omega
  exact le_trans h (Nat.self_le_factorial _)

lemma hN5' : 5 * XX Q ^ 3 < NN Q := by
  unfold NN
  have h := fac_ge Q hQ
  have : 0 < XX Q ^ 3 := by unfold XX; positivity
  nlinarith

lemma hdiv' : ∀ q, 1 ≤ q → q ≤ PP Q → q ∣ NN Q := fun q hq hqP =>
  dvd_mul_of_dvd_right (Nat.dvd_factorial hq hqP) _

lemma hsep' : 2 * LL Q * PP Q ^ 2 < NN Q := by
  unfold LL NN
  have h := P_lt_X Q hQ
  have h3 : PP Q ^ 3 < XX Q ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
  have hf := Nat.factorial_pos (PP Q)
  have : 2 * (PP Q * (PP Q).factorial) * PP Q ^ 2 = 2 * PP Q ^ 3 * (PP Q).factorial := by ring
  rw [this]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hf

lemma hLX' : LL Q * (2 * XX Q ^ 2) ≤ NN Q := by
  unfold LL NN
  have h := (P_lt_X Q hQ).le
  have : PP Q * (PP Q).factorial * (2 * XX Q ^ 2) ≤ XX Q * (PP Q).factorial * (2 * XX Q ^ 2) := by
    gcongr
  calc _ ≤ _ := this
    _ = 2 * XX Q ^ 3 * (PP Q).factorial := by ring

lemma hPK' : PP Q ≤ KK Q := by
  unfold PP KK
  have : Q ^ 8 ≤ Q ^ 136 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

set_option maxRecDepth 100000 in
lemma hKL' : ((NN Q : ℕ) : ℝ) / (KK Q : ℕ) < (LL Q : ℕ) := by
  have hf := fac_pos' Q hQ
  have hq : (0 : ℝ) < Q := by have : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
                              linarith
  have hN : ((NN Q : ℕ) : ℝ) = 2 * (12 * (Q : ℝ) ^ 48) ^ 3 * ((PP Q).factorial : ℝ) := by
    simp only [NN, XX, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hK : ((KK Q : ℕ) : ℝ) = 6912 * (Q : ℝ) ^ 136 := by
    simp only [KK, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hL : ((LL Q : ℕ) : ℝ) = (Q : ℝ) ^ 8 * ((PP Q).factorial : ℝ) := by
    have hP : ((PP Q : ℕ) : ℝ) = (Q : ℝ) ^ 8 := by unfold PP; push_cast; rfl
    simp only [LL, Nat.cast_mul]; rw [hP]
  rw [hN, hK, hL]
  exact hKL_aux (Q : ℝ) ((PP Q).factorial : ℝ) hq hf

lemma J4_le (hτ : ∀ n, 1 ≤ n → n ≤ 6912 * Q ^ 144 → n.divisors.card ≤ Q) :
    (J4 (XX Q) : ℝ) ≤ 16422912 * (Q : ℝ) ^ 242 := by
  have hX3 : XX Q ^ 3 = 1728 * Q ^ 144 := by unfold XX; ring
  have hD : ∀ n, 1 ≤ n → n ≤ XX Q ^ 3 → n.divisors.card ≤ Q := fun n h1 h2 =>
    hτ n h1 (by rw [hX3] at h2; omega)
  have hD₂ : ∀ n, 1 ≤ n → n ≤ 4 * XX Q ^ 3 → E n ≤ Q ^ 2 := fun n h1 h2 =>
    le_trans (E_le_sq n) (Nat.pow_le_pow_left (hτ n h1 (by rw [hX3] at h2; omega)) 2)
  refine le_trans (hua (XX Q) Q (Q ^ 2) hD hD₂) ?_
  have hq : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX : ((XX Q : ℕ) : ℝ) = 12 * (Q : ℝ) ^ 48 := by unfold XX; push_cast; rfl
  push_cast
  rw [hX]
  set q : ℝ := (Q : ℝ)
  set x : ℝ := 12 * q ^ 48 with hx
  have hq1 : 1 ≤ q := by linarith
  have hx1 : 1 ≤ x := by have := one_le_pow₀ hq1 (n := 48); linarith
  have hx0 : 0 ≤ x := by linarith
  have a1 : 2 * x + 1 ≤ 3 * x := by linarith
  have a2 : (4 * x + 2) * x ≤ 6 * x ^ 2 := by nlinarith
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have a3 : x * x + x * x * (2 * q) ≤ 3 * x ^ 2 * q ^ 2 := by
    have : x * x * (1 + 2 * q) ≤ x * x * (3 * q ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  calc (2 * x + 1) * ((4 * x + 2) * x * (x * x + x * x * (2 * q)) + 4 * x ^ 4 * q ^ 2)
      ≤ (3 * x) * ((6 * x ^ 2) * (3 * x ^ 2 * q ^ 2) + 4 * x ^ 4 * q ^ 2) := by
        apply mul_le_mul a1 _ (by positivity) (by positivity)
        have := mul_le_mul a2 a3 (by positivity) (by positivity)
        linarith
    _ = 66 * x ^ 5 * q ^ 2 := by ring
    _ = 16422912 * q ^ 242 := by rw [hx]; ring

end

end Weyl

#print axioms Weyl.J4_le
#print axioms Weyl.hKL'
