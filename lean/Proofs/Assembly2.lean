import Proofs.Assembly

/-!
# Assembly, step 2: explicit parameters and size estimates

Parameters, all powers of a single `Q`:
`P = Q⁸`, `X = 12Q⁴⁸`, `N = 2X³·P!`, `L = P·P!`, `K = 4X³/P = 6912Q¹³⁶`,
`R = X³/(3P) = 576Q¹³⁶`, `A = X/4 = 3Q⁴⁸`.
-/

namespace Weyl

open Complex Finset

def PP (Q : ℕ) : ℕ := Q ^ 8
def XX (Q : ℕ) : ℕ := 12 * Q ^ 48
def NN (Q : ℕ) : ℕ := 2 * XX Q ^ 3 * (PP Q).factorial
def LL (Q : ℕ) : ℕ := PP Q * (PP Q).factorial
def KK (Q : ℕ) : ℕ := 6912 * Q ^ 136
def RR (Q : ℕ) : ℕ := 576 * Q ^ 136
def AA (Q : ℕ) : ℕ := 3 * Q ^ 48

section
variable (Q : ℕ) (hQ : 10 ≤ Q)
include hQ

lemma fac_pos' : (0 : ℝ) < (PP Q).factorial := by exact_mod_cast Nat.factorial_pos _

lemma LN_ratio : ((LL Q : ℕ) : ℝ) / (NN Q : ℕ) = (Q : ℝ) ^ 8 / (2 * (12 * (Q : ℝ) ^ 48) ^ 3) := by
  have hf := fac_pos' Q hQ
  have hq : (0 : ℝ) < Q := by have : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
                              linarith
  unfold LL NN XX PP; push_cast
  field_simp

lemma errB_le : errB (XX Q) (NN Q) (PP Q) (LL Q) ≤ 100 * ((Q : ℝ) ^ 8) ^ 2 := by
  have hq : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
  set q : ℝ := (Q : ℝ) with hqd
  unfold errB
  rw [LN_ratio Q hQ]
  have hXc : ((XX Q : ℕ) : ℝ) = 12 * q ^ 48 := by unfold XX; push_cast; rfl
  have hPc : ((PP Q : ℕ) : ℝ) = q ^ 8 := by unfold PP; push_cast; rfl
  rw [hXc, hPc]
  set p := q ^ 8 with hp
  set x := 12 * q ^ 48 with hx
  have hp3 : 3 ≤ p := by
    have : (10 : ℝ) ≤ q ^ 8 := le_trans hq (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have h6 : 6 * p ≤ x := by
    have : q ^ 8 ≤ q ^ 48 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hx0 : 0 < x := by positivity
  have hcube : (x + 6 * p) ^ 3 ≤ 8 * x ^ 3 := by
    have : x + 6 * p ≤ 2 * x := by linarith
    calc (x + 6 * p) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * x ^ 3 := by ring
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have h1 : Real.pi * (p / (2 * x ^ 3)) * (6 * p) * (x + 6 * p) ^ 3 ≤ 96 * p ^ 2 := by
    calc Real.pi * (p / (2 * x ^ 3)) * (6 * p) * (x + 6 * p) ^ 3
        ≤ Real.pi * (p / (2 * x ^ 3)) * (6 * p) * (8 * x ^ 3) := by gcongr
      _ = 24 * Real.pi * p ^ 2 := by field_simp; ring
      _ ≤ 96 * p ^ 2 := by nlinarith [sq_nonneg p]
  nlinarith

lemma ER_le : ((Fr (PP Q)).card : ℝ) * (2 * ((LL Q : ℕ) : ℝ) / (NN Q : ℕ)) *
    (5 * ((XX Q : ℕ) : ℝ) ^ 4 * errB (XX Q) (NN Q) (PP Q) (LL Q)) ≤ 6000 * (Q : ℝ) ^ 88 := by
  have hq : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hE := errB_le Q hQ
  have hE0 : 0 ≤ errB (XX Q) (NN Q) (PP Q) (LL Q) := by
    unfold errB; have := Real.pi_pos; positivity
  have hFr : ((Fr (PP Q)).card : ℝ) ≤ ((Q : ℝ) ^ 8) ^ 2 := by
    have := Fr_card (PP Q); unfold PP at this ⊢; exact_mod_cast this
  rw [mul_div_assoc, LN_ratio Q hQ]
  have hXc : ((XX Q : ℕ) : ℝ) = 12 * (Q : ℝ) ^ 48 := by unfold XX; push_cast; rfl
  rw [hXc]
  set q : ℝ := (Q : ℝ) with hqd
  have hq0 : 0 < q := by linarith
  calc ((Fr (PP Q)).card : ℝ) * (2 * (q ^ 8 / (2 * (12 * q ^ 48) ^ 3))) *
        (5 * (12 * q ^ 48) ^ 4 * errB (XX Q) (NN Q) (PP Q) (LL Q))
      ≤ (q ^ 8) ^ 2 * (2 * (q ^ 8 / (2 * (12 * q ^ 48) ^ 3))) *
        (5 * (12 * q ^ 48) ^ 4 * (100 * (q ^ 8) ^ 2)) := by gcongr
    _ = 6000 * q ^ 88 := by field_simp; ring

lemma Jl_eq : ((LL Q : ℕ) : ℝ) / (4 * (NN Q : ℕ)) *
    ((AA Q ^ 4 * (RR Q / XX Q ^ 2) : ℕ) : ℝ) = 3 * (Q : ℝ) ^ 96 / 128 := by
  have hdiv : RR Q / XX Q ^ 2 = 4 * Q ^ 40 := by
    unfold RR XX
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    ring
  rw [hdiv, show ((LL Q : ℕ) : ℝ) / (4 * (NN Q : ℕ)) =
    (((LL Q : ℕ) : ℝ) / (NN Q : ℕ)) / 4 by ring, LN_ratio Q hQ]
  have hq : (0 : ℝ) < Q := by have : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
                              linarith
  unfold AA; push_cast
  field_simp; ring

end

end Weyl

#print axioms Weyl.Jl_eq
#print axioms Weyl.ER_le
