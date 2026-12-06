import Proofs.Uniform.CheckRules
import Proofs.Uniform.DyadicSelect
import Mathlib.Tactic.ReduceModChar

/-!
# Box soundness for the band checker

`D = 2^l` (`l ≥ 14`), `g = 4D`, `n = tet(2t) + D·S`.  Box: strip `q` (`(200+q)·16D³ ≤ n < (201+q)·16D³`, i.e.
`p ∈ [50 + q/4, 50 + (q+1)/4)`), θ-bin `τ` (`τD ≤ 16t < (τ+1)D`).  Witness: rule `rid`, scale `H = 2^dd·D`, index `j`
(`k = 2(t + jD)`).  Integer window tests `WL`, `WU` and the residue test `resOK` on `(t mod 1024, S mod 1024)` imply
that `n` is a sum of at most seven tetrahedral numbers.
-/

namespace Tetrahedral

open Simplex

def WL (q τ j dd rid : ℕ) : Bool :=
  Nat.ble (4096 * rSum3 rid * 8 ^ dd + 4 * (τ + 1 + 16 * j) ^ 3) (3 * 4096 * 16 * (200 + q))

def WU (q τ j dd rid : ℕ) : Bool :=
  Nat.ble (3 * 4096 * 16 * (201 + q) + 1) (3 * 4096 * rCap rid * 8 ^ dd + 4 * (τ + 16 * j) ^ 3 + 4096 * rSum3 rid * 8 ^ dd)

def resC (j dd rid a b : ℕ) : ℕ :=
  (b + 683 * rSum1 rid * 2 ^ dd + 1023 * 683 * j * (12 * a ^ 2 + 1023)) % 1024

def resOK (j dd rid a b : ℕ) : Bool :=
  resC j dd rid a b % 2 ^ dd == 0 && rCls rid ((resC j dd rid a b / 2 ^ dd) % 64)

lemma win_lo_aux (n T x D A P s3h3 R3 : ℤ) (hD : 0 ≤ D) (hT : 3 * T ≤ 4 * x ^ 3) (hR : R3 ≤ s3h3 * D ^ 3)
    (hc : (16 * x) ^ 3 ≤ (A * D) ^ 3) (hL : 4096 * s3h3 + 4 * A ^ 3 ≤ 3 * 4096 * 16 * P) (hn : P * 16 * D ^ 3 ≤ n) :
    3 * T + R3 ≤ 3 * n := by
  have h1 := mul_le_mul_of_nonneg_right hL (pow_nonneg hD 3)
  have e1 : (16 * x) ^ 3 = 4096 * x ^ 3 := by ring
  have e2 : (A * D) ^ 3 = A ^ 3 * D ^ 3 := by ring
  rw [e1, e2] at hc
  nlinarith

lemma win_hi_aux (n T x D B P s3h3 capH R3 small : ℤ) (hD : 0 ≤ D) (hT : 4 * x ^ 3 - small ≤ 3 * T)
    (hR : s3h3 * D ^ 3 - small ≤ R3) (hc : (B * D) ^ 3 ≤ (16 * x) ^ 3)
    (hU : 3 * 4096 * 16 * (P + 1) + 1 ≤ 3 * 4096 * capH + 4 * B ^ 3 + 4096 * s3h3) (hn : n < (P + 1) * 16 * D ^ 3)
    (hsmall : 4096 * 2 * small ≤ D ^ 3) :
    3 * n < 3 * T + R3 + 3 * capH * D ^ 3 := by
  have h1 := mul_le_mul_of_nonneg_right hU (pow_nonneg hD 3)
  have e1 : (16 * x) ^ 3 = 4096 * x ^ 3 := by ring
  have e2 : (B * D) ^ 3 = B ^ 3 * D ^ 3 := by ring
  rw [e1, e2] at hc
  nlinarith

lemma zmod1024_three : (3 : ZMod 1024) * 683 = 1 := by decide

lemma zid1024 (a b j s : ZMod 1024) :
    683 * (3 * b - j * (12 * a ^ 2 - 1) + s) = b + 683 * s + 1023 * 683 * j * (12 * a ^ 2 + 1023) := by
  have h : (1024 : ZMod 1024) = 0 := by decide
  linear_combination (2 * b - 683 * j * (12 * a ^ 2 + 1022)) * h

lemma rSum_mod3 (rid : ℕ) : (3 : ℤ) ∣ (rSum3 rid : ℤ) - rSum1 rid := by
  unfold rSum3 rSum1; split <;> norm_num

lemma h_mod (dd c Z' : ℕ) (hdd : dd ≤ 4) (hZ : Z' % 1024 = c) (hc : c % 2 ^ dd = 0) :
    2 ^ dd ∣ Z' ∧ (Z' / 2 ^ dd) % 64 = (c / 2 ^ dd) % 64 := by
  interval_cases dd <;> simp at hc ⊢ <;> omega

/-- **Box soundness.** -/
theorem box_sound (l q τ j dd rid a b t S : ℕ) (hl : 14 ≤ l) (hdd : dd ≤ 4) (hj : j < 64) (hτ : τ < 16)
    (hL : WL q τ j dd rid = true) (hU : WU q τ j dd rid = true) (hR : resOK j dd rid a b = true)
    (ht1 : τ * 2 ^ l ≤ 16 * t) (ht2 : 16 * t < (τ + 1) * 2 ^ l) (hta : t % 1024 = a) (hSb : S % 1024 = b)
    (hn1 : (200 + q) * 16 * (2 ^ l) ^ 3 ≤ tet (2 * t) + 2 ^ l * S)
    (hn2 : tet (2 * t) + 2 ^ l * S < (201 + q) * 16 * (2 ^ l) ^ 3) :
    SumOfAtMost 3 7 (tet (2 * t) + 2 ^ l * S) := by
  set D := 2 ^ l with hDdef
  have hD14 : 2 ^ 14 ≤ D := Nat.pow_le_pow_right (by norm_num) hl
  have hDz : (16384 : ℤ) ≤ D := by exact_mod_cast hD14
  set h := 2 ^ dd with hhdef
  have hh1 : 1 ≤ h := Nat.one_le_two_pow
  have hh16 : h ≤ 16 := by
    rw [hhdef]; exact (Nat.pow_le_pow_right (by norm_num) hdd).trans (by norm_num)
  have h8 : 8 ^ dd = h ^ 3 := by rw [hhdef, ← pow_mul, mul_comm, pow_mul]; norm_num
  set H := h * D with hHdef
  set x := t + j * D with hxdef
  set n := tet (2 * t) + D * S with hndef
  have hx16 : (τ + 16 * j) * D ≤ 16 * x := by rw [hxdef]; nlinarith
  have hx16' : 16 * x < (τ + 1 + 16 * j) * D := by rw [hxdef]; nlinarith
  have hx64 : x < 64 * D := by nlinarith
  -- integer facts
  have t6k := six_mul_tet_int (2 * x)
  have t6H : (3 : ℤ) * (rSum3 rid * H ^ 3 - rSum1 rid * H) = 3 * (rSum3 rid * H ^ 3 - rSum1 rid * H) := rfl
  have hS1 : rSum1 rid ≤ 15 := by unfold rSum1; split <;> norm_num
  have hL' := Nat.le_of_ble_eq_true hL
  have hU' := Nat.le_of_ble_eq_true hU
  rw [h8] at hL' hU'
  have hxz : ((τ + 16 * j : ℕ) : ℤ) * D ≤ 16 * (x : ℤ) := by exact_mod_cast hx16
  have hxz' : 16 * (x : ℤ) < ((τ + 1 + 16 * j : ℕ) : ℤ) * D := by exact_mod_cast hx16'
  have hLz : (4096 * rSum3 rid * h ^ 3 + 4 * (τ + 1 + 16 * j) ^ 3 : ℤ) ≤ 3 * 4096 * 16 * (200 + q) := by
    exact_mod_cast hL'
  have hUz : (3 * 4096 * 16 * (201 + q) + 1 : ℤ) ≤ 3 * 4096 * rCap rid * h ^ 3 + 4 * (τ + 16 * j) ^ 3 + 4096 * rSum3 rid * h ^ 3 := by
    exact_mod_cast hU'
  have hn1z : ((200 + q) * 16 : ℤ) * (D : ℤ) ^ 3 ≤ n := by exact_mod_cast hn1
  have hn2z : (n : ℤ) < ((201 + q) * 16 : ℤ) * (D : ℤ) ^ 3 := by exact_mod_cast hn2
  -- cubes of the x-bounds
  have c1 : (((τ + 16 * j : ℕ) : ℤ) * D) ^ 3 ≤ (16 * (x : ℤ)) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity) hxz
  have c2 : (16 * (x : ℤ)) ^ 3 ≤ (((τ + 1 + 16 * j : ℕ) : ℤ) * D) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity) hxz'.le
  -- R0 and the window
  set R3 : ℤ := (rSum3 rid : ℤ) * (H : ℤ) ^ 3 - (rSum1 rid : ℤ) * H with hR3
  have hHz : (H : ℤ) = (h : ℤ) * D := by rw [hHdef]; push_cast; ring
  have hxD : (x : ℤ) < 64 * D := by exact_mod_cast hx64
  have e3 : 3 * (tet (2 * x) : ℤ) = 4 * (x : ℤ) ^ 3 - x := by push_cast at t6k; linarith
  have hx0 : (0 : ℤ) ≤ x := by positivity
  have hT1 : 3 * (tet (2 * x) : ℤ) ≤ 4 * (x : ℤ) ^ 3 := by linarith
  have hT2 : 4 * (x : ℤ) ^ 3 - 64 * D ≤ 3 * (tet (2 * x) : ℤ) := by linarith
  have hS1z : (rSum1 rid : ℤ) ≤ 15 := by exact_mod_cast hS1
  have hhz : (h : ℤ) ≤ 16 := by exact_mod_cast hh16
  have hh0 : (0 : ℤ) ≤ h := by positivity
  have eH3 : (H : ℤ) ^ 3 = (h : ℤ) ^ 3 * (D : ℤ) ^ 3 := by rw [hHz]; ring
  have hs1H0 : 0 ≤ (rSum1 rid : ℤ) * (H : ℤ) := by positivity
  have hs1h : (rSum1 rid : ℤ) * (h : ℤ) ≤ 256 := by
    have := mul_le_mul hS1z hhz hh0 (by norm_num); linarith
  have hs1H : (rSum1 rid : ℤ) * (H : ℤ) ≤ 256 * D := by
    rw [hHz, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hs1h (by positivity)
  have hR3lo : R3 ≤ ((rSum3 rid : ℤ) * (h : ℤ) ^ 3) * (D : ℤ) ^ 3 := by
    rw [hR3, eH3]; linarith
  have hR3hi : ((rSum3 rid : ℤ) * (h : ℤ) ^ 3) * (D : ℤ) ^ 3 - 256 * D ≤ R3 := by
    rw [hR3, eH3]; linarith
  have hT2' : 4 * (x : ℤ) ^ 3 - 256 * D ≤ 3 * (tet (2 * x) : ℤ) := by linarith
  have hwin_lo : 3 * (tet (2 * x) : ℤ) + R3 ≤ 3 * (n : ℤ) := by
    push_cast at c2 hLz hn1z
    exact win_lo_aux n (tet (2 * x)) x D ((τ : ℤ) + 1 + 16 * j) ((200 : ℤ) + q) ((rSum3 rid : ℤ) * (h : ℤ) ^ 3) R3
      (by positivity) hT1 hR3lo c2 (by linarith) (by linarith)
  have hsm : 4096 * 2 * (256 * (D : ℤ)) ≤ (D : ℤ) ^ 3 := by
    have h2 : (16384 : ℤ) * 16384 ≤ (D : ℤ) * D := mul_le_mul hDz hDz (by norm_num) (by positivity)
    have h3 : (D : ℤ) * (16384 * 16384) ≤ (D : ℤ) * ((D : ℤ) * D) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : (D : ℤ) ^ 3 = (D : ℤ) * ((D : ℤ) * D) := by ring
    rw [e]; linarith
  have hwin_hi : 3 * (n : ℤ) < 3 * (tet (2 * x) : ℤ) + R3 + 3 * ((rCap rid : ℤ) * (h : ℤ) ^ 3) * (D : ℤ) ^ 3 := by
    push_cast at c1 hUz hn2z
    exact win_hi_aux n (tet (2 * x)) x D ((τ : ℤ) + 16 * j) ((200 : ℤ) + q) ((rSum3 rid : ℤ) * (h : ℤ) ^ 3)
      ((rCap rid : ℤ) * (h : ℤ) ^ 3) R3 (256 * D) (by positivity) hT2' hR3hi c1
      (by linarith) (by linarith) hsm
  -- r and the residue
  have hS3pos : (1 : ℤ) ≤ (rSum3 rid : ℤ) * (h : ℤ) ^ 3 := by
    have a0 : 1 ≤ rSum3 rid := by unfold rSum3; split <;> norm_num
    have a1 : (1 : ℤ) ≤ rSum3 rid := by exact_mod_cast a0
    have a3 : (1 : ℤ) ≤ h := by exact_mod_cast hh1
    have a2 : (1 : ℤ) ≤ (h : ℤ) ^ 3 := one_le_pow₀ a3
    have := mul_le_mul a1 a2 (by norm_num) (by linarith)
    linarith
  have hR30 : 0 ≤ R3 := by
    have := mul_le_mul_of_nonneg_right hS3pos (by positivity : (0 : ℤ) ≤ (D : ℤ) ^ 3)
    linarith
  have htle : tet (2 * x) ≤ n := by
    have : (tet (2 * x) : ℤ) ≤ n := by linarith
    exact_mod_cast this
  set r := n - tet (2 * x) with hrdef
  have hrz : (r : ℤ) = n - tet (2 * x) := by rw [hrdef]; push_cast [htle]; ring
  have hshift := tet_two_shift t D j
  have hxk : 2 * (t + j * D) = 2 * x := by rw [hxdef]
  rw [hxk] at hshift
  set Z : ℤ := 3 * S - j * (12 * (t : ℤ) ^ 2 + 12 * j * D * t + 4 * (j : ℤ) ^ 2 * (D : ℤ) ^ 2 - 1)
    - (rSum3 rid : ℤ) * (h : ℤ) ^ 3 * (D : ℤ) ^ 2 + (rSum1 rid : ℤ) * h with hZdef
  have hnz : (n : ℤ) = tet (2 * t) + D * S := by rw [hndef]; push_cast; ring
  have hY : 3 * (r : ℤ) - R3 = D * Z := by
    rw [hrz, hnz, hR3, hHz, hZdef]; push_cast at hshift; linear_combination -hshift
  have h3R : (3 : ℤ) ∣ R3 := by
    obtain ⟨c, hc⟩ := rSum_mod3 rid
    have : R3 = (rSum3 rid : ℤ) * ((H : ℤ) ^ 3 - H) + ((rSum3 rid : ℤ) - rSum1 rid) * H := by rw [hR3]; ring
    rw [this, hc]
    have h3 : (3 : ℤ) ∣ (H : ℤ) ^ 3 - H := by
      have := six_mul_tet_int H; exact ⟨2 * tet H, by linarith⟩
    exact dvd_add (dvd_mul_of_dvd_right h3 _) ⟨c * H, by ring⟩
  have h3DZ : (3 : ℤ) ∣ (D : ℤ) * Z := by rw [← hY]; exact dvd_sub (dvd_mul_right 3 _) h3R
  have hcop : IsCoprime (3 : ℤ) (D : ℤ) := by
    rw [hDdef]; push_cast; exact IsCoprime.pow_right ⟨1, -1, by norm_num⟩
  obtain ⟨Z', hZ'⟩ := hcop.dvd_of_dvd_mul_left h3DZ
  -- Z' mod 1024
  have hD0 : ((D : ℤ) : ZMod 1024) = 0 := by
    rw [hDdef]; push_cast
    obtain ⟨e, rfl⟩ : ∃ e, l = e + 10 := ⟨l - 10, by omega⟩
    rw [pow_add, show (2 : ZMod 1024) ^ 10 = 0 by decide, mul_zero]
  have hta' : ((t : ℤ) : ZMod 1024) = (a : ZMod 1024) := by
    push_cast; rw [← hta, ZMod.natCast_mod]
  have hSb' : ((S : ℤ) : ZMod 1024) = (b : ZMod 1024) := by
    push_cast; rw [← hSb, ZMod.natCast_mod]
  have hZ1024 : ((Z' : ℤ) : ZMod 1024) = ((resC j dd rid a b : ℕ) : ZMod 1024) := by
    have e1 := congrArg (Int.cast : ℤ → ZMod 1024) hZ'
    rw [hZdef] at e1; push_cast at e1 hD0 hta' hSb'
    rw [hD0, hta', hSb'] at e1
    simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at e1
    unfold resC; rw [ZMod.natCast_mod]; push_cast
    have e3 := zmod1024_three
    have : ((Z' : ℤ) : ZMod 1024) = 683 * (3 * (Z' : ZMod 1024)) := by
      rw [← mul_assoc, mul_comm (683 : ZMod 1024) 3, e3, one_mul]
    rw [this, ← e1, zid1024]; rw [hhdef]; push_cast; ring
  have hDpos : (0 : ℤ) < D := by positivity
  have hr3 : R3 ≤ 3 * (r : ℤ) := by linarith
  have hZ'0 : 0 ≤ Z' := by
    have h0 : 0 ≤ (D : ℤ) * (3 * Z') := by rw [← hZ', ← hY]; linarith
    have := (mul_nonneg_iff_of_pos_left hDpos).mp h0
    linarith
  obtain ⟨Zn, hZn⟩ : ∃ Zn : ℕ, (Zn : ℤ) = Z' := ⟨Z'.toNat, Int.toNat_of_nonneg hZ'0⟩
  have hc1024 : resC j dd rid a b < 1024 := Nat.mod_lt _ (by norm_num)
  have hZmod : Zn % 1024 = resC j dd rid a b := by
    have := (ZMod.intCast_eq_intCast_iff' Z' (resC j dd rid a b : ℤ) 1024).mp (by push_cast; exact hZ1024)
    rw [← hZn] at this
    have h3 : ((Zn % 1024 : ℕ) : ℤ) = ((resC j dd rid a b % 1024 : ℕ) : ℤ) := by push_cast; exact_mod_cast this
    have h4 := Nat.cast_injective (R := ℤ) h3
    rw [Nat.mod_eq_of_lt hc1024] at h4; exact h4
  simp only [resOK, Bool.and_eq_true, beq_iff_eq] at hR
  obtain ⟨hdv, hm64⟩ := h_mod dd _ Zn hdd hZmod hR.1
  obtain ⟨m, hm⟩ := hdv
  have hmdiv : Zn / 2 ^ dd = m := by rw [hm, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hmdiv] at hm64
  have hcls : rCls rid (m % 64) = true := by rw [hm64]; exact hR.2
  -- the identity for rule_six
  have hHm : 3 * (r : ℤ) - R3 = 3 * (H : ℤ) * m := by
    rw [hY, hZ', ← hZn, hm, hHz]; push_cast; rw [hhdef]; push_cast; ring
  have hr' : 3 * r + rSum1 rid * H = rSum3 rid * H ^ 3 + 3 * H * m := by
    have : (3 * r + rSum1 rid * H : ℤ) = rSum3 rid * H ^ 3 + 3 * H * m := by rw [hR3] at hHm; linarith
    exact_mod_cast this
  have hcap : m ≤ rCap rid * H ^ 2 := by
    have h1 : 3 * (H : ℤ) * m < 3 * ((rCap rid : ℤ) * (h : ℤ) ^ 3) * (D : ℤ) ^ 3 := by rw [← hHm]; linarith
    have h2 : 3 * ((rCap rid : ℤ) * (h : ℤ) ^ 3) * (D : ℤ) ^ 3 = 3 * (H : ℤ) * ((rCap rid : ℤ) * (H : ℤ) ^ 2) := by
      rw [hHz]; ring
    rw [h2] at h1
    have hH0 : (0 : ℤ) < 3 * (H : ℤ) := by rw [hHz]; positivity
    have := lt_of_mul_lt_mul_left h1 hH0.le
    have : (m : ℤ) ≤ (rCap rid : ℤ) * (H : ℤ) ^ 2 := this.le
    exact_mod_cast this
  have h6 := rule_six rid H m r hr' hcap hcls
  have h7 := seven_of_six_add r (2 * x) h6
  rwa [hrdef, Nat.add_sub_cancel' htle] at h7
