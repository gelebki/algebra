import Proofs.Uniform.BoxSound4
import Proofs.Uniform.Ternary445

/-!
# Box soundness for rule 445 mod 12 (`m ≡ 1 mod 12`, `m > 1`), residues mod 4096 and mod 3

As `box_sound4` for the (4,4,5) window (`rid = 6`), with `μ ≡ 1 (mod 4)`, `μ ≢ 1 (mod 256)` (so `m ≠ 1`) read from
`t, S mod 4096` and `m ≡ 1 (mod 3)` read from `Z mod 9`, i.e. `t mod 3`, `S mod 3`, `D mod 9`:
`Z = 3S − j(12t² + 12jDt + 4j²D² − 1) − 253h³D² + 13h = 3hm`.
-/

namespace Tetrahedral

open Simplex

def resO12 (j dd a b : ℕ) : Bool :=
  resC4 j dd 6 a b % 2 ^ dd == 0 && (resC4 j dd 6 a b / 2 ^ dd) % 4 == 1 && (resC4 j dd 6 a b / 2 ^ dd) % 256 != 1

def Z9 (j dd t3 s3 d9 : ℕ) : ℕ :=
  (3 * s3 + 8 * j * (12 * t3 ^ 2 + 12 * j * d9 * t3 + 4 * j ^ 2 * d9 ^ 2 + 8) + 8 * 253 * (2 ^ dd) ^ 3 * d9 ^ 2
    + 13 * 2 ^ dd) % 9

set_option maxHeartbeats 2000000 in
theorem box_sound12 (l q τ j dd rid a b t S t3 s3 d9 : ℕ) (hrid : rid = 6) (hl : 14 ≤ l) (hdd : dd ≤ 4) (hj : j < 64) (hτ : τ < 16)
    (hL : WL q τ j dd rid = true) (hU : WU q τ j dd rid = true) (hR : resO12 j dd a b = true)
    (ht1 : τ * 2 ^ l ≤ 16 * t) (ht2 : 16 * t < (τ + 1) * 2 ^ l) (hta : t % 4096 = a) (hSb : S % 4096 = b)
    (ht3 : t % 3 = t3) (hS3 : S % 3 = s3) (hD9 : 2 ^ l % 9 = d9) (hz9 : Z9 j dd t3 s3 d9 = (3 * 2 ^ dd) % 9)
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
  have hD0 : ((D : ℤ) : ZMod 4096) = 0 := by
    rw [hDdef]; push_cast
    obtain ⟨e, rfl⟩ : ∃ e, l = e + 12 := ⟨l - 12, by omega⟩
    rw [pow_add, show (2 : ZMod 4096) ^ 12 = 0 by decide, mul_zero]
  have hta' : ((t : ℤ) : ZMod 4096) = (a : ZMod 4096) := by
    push_cast; rw [← hta, ZMod.natCast_mod]
  have hSb' : ((S : ℤ) : ZMod 4096) = (b : ZMod 4096) := by
    push_cast; rw [← hSb, ZMod.natCast_mod]
  have hZ4096 : ((Z' : ℤ) : ZMod 4096) = ((resC4 j dd rid a b : ℕ) : ZMod 4096) := by
    have e1 := congrArg (Int.cast : ℤ → ZMod 4096) hZ'
    rw [hZdef] at e1; push_cast at e1 hD0 hta' hSb'
    rw [hD0, hta', hSb'] at e1
    simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at e1
    unfold resC4; rw [ZMod.natCast_mod]; push_cast
    have e3 := zmod4096_three
    have : ((Z' : ℤ) : ZMod 4096) = 2731 * (3 * (Z' : ZMod 4096)) := by
      rw [← mul_assoc, mul_comm (2731 : ZMod 4096) 3, e3, one_mul]
    rw [this, ← e1, zid4096]; rw [hhdef]; push_cast; ring
  have hDpos : (0 : ℤ) < D := by positivity
  have hr3 : R3 ≤ 3 * (r : ℤ) := by linarith
  have hZ'0 : 0 ≤ Z' := by
    have h0 : 0 ≤ (D : ℤ) * (3 * Z') := by rw [← hZ', ← hY]; linarith
    have := (mul_nonneg_iff_of_pos_left hDpos).mp h0
    linarith
  obtain ⟨Zn, hZn⟩ : ∃ Zn : ℕ, (Zn : ℤ) = Z' := ⟨Z'.toNat, Int.toNat_of_nonneg hZ'0⟩
  have hc4096 : resC4 j dd rid a b < 4096 := Nat.mod_lt _ (by norm_num)
  have hZmod : Zn % 4096 = resC4 j dd rid a b := by
    have := (ZMod.intCast_eq_intCast_iff' Z' (resC4 j dd rid a b : ℤ) 4096).mp (by push_cast; exact hZ4096)
    rw [← hZn] at this
    have h3 : ((Zn % 4096 : ℕ) : ℤ) = ((resC4 j dd rid a b % 4096 : ℕ) : ℤ) := by push_cast; exact_mod_cast this
    have h4 := Nat.cast_injective (R := ℤ) h3
    rw [Nat.mod_eq_of_lt hc4096] at h4; exact h4
  have hR' : resC4 j dd rid a b % 2 ^ dd = 0 ∧ (resC4 j dd rid a b / 2 ^ dd) % 4 = 1 ∧
      (resC4 j dd rid a b / 2 ^ dd) % 256 ≠ 1 := by
    subst hrid; simpa [resO12, and_assoc] using hR
  clear hR
  have hR := hR'
  obtain ⟨hdv, hm64⟩ := h_mod4 dd _ Zn hdd hZmod hR.1
  obtain ⟨m, hm⟩ := hdv
  have hmdiv : Zn / 2 ^ dd = m := by rw [hm, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hmdiv] at hm64
  have hm4 : m % 4 = 1 := by have := hR.2.1; omega
  have hm256 : m % 256 ≠ 1 := by have := hR.2.2; omega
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
  -- m ≡ 1 (mod 3)
  have eZ : Z = 3 * 2 ^ dd * (m : ℤ) := by rw [hZ', ← hZn, hm]; push_cast; ring
  have ht3' : (t : ZMod 9) = (t3 : ZMod 9) + 3 * ((t / 3 : ℕ) : ZMod 9) := by
    rw [← ht3]; conv_lhs => rw [← Nat.mod_add_div t 3]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hS3' : (S : ZMod 9) = (s3 : ZMod 9) + 3 * ((S / 3 : ℕ) : ZMod 9) := by
    rw [← hS3]; conv_lhs => rw [← Nat.mod_add_div S 3]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hD9' : ((D : ℤ) : ZMod 9) = (d9 : ZMod 9) := by push_cast; rw [← hD9, hDdef, ZMod.natCast_mod]
  subst hrid
  have c := congrArg (Int.cast : ℤ → ZMod 9) eZ
  rw [hZdef] at c
  push_cast at c hD9'
  rw [ht3', hS3', hD9'] at c
  simp only [rSum3, rSum1] at c
  have hz : ((Z9 j dd t3 s3 d9 : ℕ) : ZMod 9) = (((3 * 2 ^ dd) % 9 : ℕ) : ZMod 9) := by rw [hz9]
  unfold Z9 at hz; rw [ZMod.natCast_mod, ZMod.natCast_mod] at hz; push_cast at hz
  have h9 : (9 : ZMod 9) = 0 := by decide
  rw [hhdef] at c
  push_cast at c
  set T := ((t / 3 : ℕ) : ZMod 9); set U := ((S / 3 : ℕ) : ZMod 9)
  have hm0 : (3 * 2 ^ dd * ((m : ZMod 9) - 1)) = 0 := by
    linear_combination -c + hz - ((j : ZMod 9) * (12 * (t3 : ZMod 9) ^ 2 + 12 * j * d9 * t3 + 4 * (j : ZMod 9) ^ 2 *
      (d9 : ZMod 9) ^ 2) + 7 * j + 253 * ((2 : ZMod 9) ^ dd) ^ 3 * (d9 : ZMod 9) ^ 2
      - (U - j * (4 * T * (2 * t3 + 3 * T) + 4 * j * d9 * T))) * h9
  have h9d : (9 : ℤ) ∣ 3 * 2 ^ dd * ((m : ℤ) - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact hm0)
  have h3d : (3 : ℤ) ∣ 2 ^ dd * ((m : ℤ) - 1) := by
    obtain ⟨w, hw⟩ := h9d; exact ⟨w, by linarith⟩
  have hcop : IsCoprime (3 : ℤ) (2 ^ dd) := IsCoprime.pow_right ⟨1, -1, by norm_num⟩
  have h3m : (3 : ℤ) ∣ (m : ℤ) - 1 := hcop.dvd_of_dvd_mul_left h3d
  have hm3 : m % 3 = 1 := by omega
  have hm1 : 1 < m := by omega
  have h6 := six_rule_445_mod12 H m r (by simpa [rSum1, rSum3] using hr') (by simpa [rCap] using hcap) hm1 (by omega)
  have h7 := seven_of_six_add r (2 * x) h6
  rwa [hrdef, Nat.add_sub_cancel' htle] at h7

end Tetrahedral

#print axioms Tetrahedral.box_sound12
