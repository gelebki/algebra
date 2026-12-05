import Proofs.Uniform.Window
import Proofs.Uniform.LeafCheck
import Proofs.Uniform.Comb

/-!
# Leaf glue: integer checks ⟹ size facts about `m`
-/

namespace Tetrahedral

open LeafCheck

/-- `m ≥ 0` at a leaf: `tet w + C ≤ n`. -/
theorem leaf_upper (H j S3 Sc C n w T1 eT nh B eF : ℕ) (hH : 0 < H)
    (hC : 3 * C + Sc * (j * H) = S3 * (j * H) ^ 3)
    (hn : T1 * H ^ 3 ≤ 2 ^ eT * n)
    (hw : 2 ^ eF * w ≤ (nh + B * 2 ^ eF) * H)
    (hup : upperOK nh B eF T1 eT S3 (j ^ 3) = true) :
    tet w + C ≤ n := by
  have hs := upperOK_sound nh B eF T1 eT S3 (j ^ 3) hup
  have hHq : (0 : ℚ) < H := by exact_mod_cast hH
  have hCq : 3 * (C : ℚ) = S3 * ((j : ℚ) * H) ^ 3 - Sc * ((j : ℚ) * H) := by
    have : ((3 * C + Sc * (j * H) : ℕ) : ℚ) = ((S3 * (j * H) ^ 3 : ℕ) : ℚ) := by rw [hC]
    push_cast at this; linarith
  have hnq : (T1 : ℚ) / 2 ^ eT * H ^ 3 ≤ n := by
    have : ((T1 * H ^ 3 : ℕ) : ℚ) ≤ ((2 ^ eT * n : ℕ) : ℚ) := by exact_mod_cast hn
    push_cast at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hwq : (w : ℚ) ≤ ((nh + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF * H := by
    have : ((2 ^ eF * w : ℕ) : ℚ) ≤ (((nh + B * 2 ^ eF) * H : ℕ) : ℚ) := by exact_mod_cast hw
    push_cast at this ⊢
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hcond : (((nh + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF) ^ 3 / 6 ≤ (T1 : ℚ) / 2 ^ eT - S3 * (j : ℚ) ^ 3 / 3 := by
    have := hs; push_cast at this ⊢; linarith
  have key := window_upper (H : ℚ) j S3 Sc C n w ((T1 : ℚ) / 2 ^ eT)
    (((nh + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF) hHq (by positivity) (by positivity) hCq hnq
    (by positivity) hwq hcond
  have h6 := six_mul_tet_int w
  have h6q : 6 * (tet w : ℚ) = (w : ℚ) ^ 3 - w := by exact_mod_cast h6
  have : (tet w : ℚ) + C ≤ n := by linarith
  exact_mod_cast this

/-- `m ≤ (ln/ld)·h²` at a leaf, in the form `ld·n ≤ ld·(C + tet w) + ln·(jH)³`. -/
theorem leaf_lower (H j S3 Sc C n w T2 eT nl nh B eF ln ld : ℕ) (hH : 0 < H) (hld : 0 < ld)
    (hC : 3 * C + Sc * (j * H) = S3 * (j * H) ^ 3)
    (hn : 2 ^ eT * n ≤ T2 * H ^ 3)
    (hwl : (nl + B * 2 ^ eF) * H ≤ 2 ^ eF * w)
    (hwh : 2 ^ eF * w ≤ (nh + B * 2 ^ eF) * H)
    (heps : (2 * Sc * j * 2 ^ eF + (nh + B * 2 ^ eF)) * 2 ^ 40 ≤ 6 * 2 ^ eF * H ^ 2)
    (hlo : lowerOK nl B eF T2 eT S3 (j ^ 3) ln ld = true) :
    ld * n ≤ ld * (C + tet w) + ln * (j * H) ^ 3 := by
  have hs := lowerOK_sound nl B eF T2 eT S3 (j ^ 3) ln ld hld hlo
  have hHq : (0 : ℚ) < H := by exact_mod_cast hH
  have hLq : (0 : ℚ) < ld := by exact_mod_cast hld
  have hF : (0 : ℚ) < 2 ^ eF := by positivity
  have hCq : 3 * (C : ℚ) = S3 * ((j : ℚ) * H) ^ 3 - Sc * ((j : ℚ) * H) := by
    have : ((3 * C + Sc * (j * H) : ℕ) : ℚ) = ((S3 * (j * H) ^ 3 : ℕ) : ℚ) := by rw [hC]
    push_cast at this; linarith
  have hnq : (n : ℚ) ≤ (T2 : ℚ) / 2 ^ eT * H ^ 3 := by
    have : ((2 ^ eT * n : ℕ) : ℚ) ≤ ((T2 * H ^ 3 : ℕ) : ℚ) := by exact_mod_cast hn
    push_cast at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hwlq : ((nl + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF * H ≤ w := by
    have : (((nl + B * 2 ^ eF) * H : ℕ) : ℚ) ≤ ((2 ^ eF * w : ℕ) : ℚ) := by exact_mod_cast hwl
    push_cast at this ⊢
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hwhq : (w : ℚ) ≤ ((nh + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF * H := by
    have : ((2 ^ eF * w : ℕ) : ℚ) ≤ (((nh + B * 2 ^ eF) * H : ℕ) : ℚ) := by exact_mod_cast hwh
    push_cast at this ⊢
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hεq : 2 * (Sc : ℚ) * j + ((nh + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF ≤ 6 * (1 / 2 ^ 40) * (H : ℚ) ^ 2 := by
    have : (((2 * Sc * j * 2 ^ eF + (nh + B * 2 ^ eF)) * 2 ^ 40 : ℕ) : ℚ) ≤ ((6 * 2 ^ eF * H ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast heps
    push_cast at this ⊢
    have h40 : (0 : ℚ) < 2 ^ 40 := by positivity
    rw [show 2 * (Sc : ℚ) * j + ((nh : ℚ) + B * 2 ^ eF) / 2 ^ eF
        = (2 * Sc * j * 2 ^ eF + (nh + B * 2 ^ eF)) / 2 ^ eF by field_simp]
    rw [show 6 * (1 / (2 : ℚ) ^ 40) * (H : ℚ) ^ 2 = 6 * H ^ 2 / 2 ^ 40 by ring]
    rw [div_le_div_iff₀ hF h40]; linarith
  have hcond : (((nl + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF) ^ 3 / 6
      ≥ (T2 : ℚ) / 2 ^ eT - (S3 / 3 + (ln : ℚ) / ld) * (j : ℚ) ^ 3 + 1 / 2 ^ 40 := by
    have := hs; push_cast at this ⊢; linarith
  have hW0 : (0 : ℚ) ≤ ((nl + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF := by positivity
  have key := window_lower (H : ℚ) j S3 Sc C n w ((T2 : ℚ) / 2 ^ eT)
    (((nl + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF) (((nh + B * 2 ^ eF : ℕ) : ℚ) / 2 ^ eF)
    ((ln : ℚ) / ld) (1 / 2 ^ 40) hHq hCq hnq hwlq hwhq hW0 hcond hεq
  have h6 := six_mul_tet_int w
  have h6q : 6 * (tet w : ℚ) = (w : ℚ) ^ 3 - w := by exact_mod_cast h6
  have k2 : (n : ℚ) - C - tet w ≤ (ln : ℚ) / ld * ((j : ℚ) * H) ^ 3 := by linarith
  have k3 : (ld : ℚ) * n ≤ ld * (C + tet w) + ln * ((j : ℚ) * H) ^ 3 := by
    have := mul_le_mul_of_nonneg_left k2 hLq.le
    rw [show (ld : ℚ) * ((ln : ℚ) / ld * ((j : ℚ) * H) ^ 3) = ln * ((j : ℚ) * H) ^ 3 by
      field_simp] at this
    linarith
  exact_mod_cast k3

end Tetrahedral
