import Proofs.Uniform.Window
import Proofs.Uniform.LeafCheck
import Proofs.Uniform.Comb
import Proofs.Uniform.Apply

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

namespace Tetrahedral

open LeafCheck

lemma three_C_111 (h : ℕ) : 3 * (6 * tet h) + 3 * h = 3 * h ^ 3 := by
  have := six_mul_tet_int h
  have : ((3 * (6 * tet h) + 3 * h : ℕ) : ℤ) = ((3 * h ^ 3 : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

/-- **A complete leaf, form (1,1,1), rule A111, centre `h = 2^b`.**
From: `m ≥ 0` (`hup`), `m ≤ h²` (`hlow`, λ = 1), divisibility `2^b ∣ n − 6 tet h − tet w`,
and the residue facts (`hres`, `hom`, checker `residueOK2`-type data with rule code 0),
conclude that `n` is a sum of at most seven tetrahedral numbers. -/
theorem leaf_A111 (n w b s Sc0 : ℕ) (U : ℤ) (om ω : ℕ)
    (hup : tet w + 6 * tet (2 ^ b) ≤ n)
    (hlow : n ≤ 6 * tet (2 ^ b) + tet w + (2 ^ b) ^ 3)
    (hdiv : (2 : ℤ) ^ b ∣ (n : ℤ) - 6 * tet (2 ^ b) - tet w)
    (hSc : Sc0 = 3)
    (hinv : ((3 : Int) ^ (0 + 1) * (inv3pow (0 + 1) s : Int)) % 2 ^ s = 1)
    (hev : (U * (3 * (om : Int) ^ 2 - 1)) % 2 = 0)
    (hres : ∀ m : ℤ, (2 : ℤ) ^ b * m = n - 6 * tet (2 ^ b) - tet w →
      (2 : Int) ^ (s + 1) ∣ 6 * 3 ^ 0 * m - (2 * 3 ^ 0 * Sc0 - U * (3 * (ω : Int) ^ 2 - 1)))
    (hom : (2 : Int) ^ (s + 1) ∣ (ω : Int) - om)
    (hrule : ruleRes 0 (mres 0 Sc0 s U om) s = true) :
    Simplex.SumOfAtMost 3 7 n := by
  obtain ⟨mz, hmz⟩ := hdiv
  have hb : (0 : ℤ) < 2 ^ b := by positivity
  have hmz0 : 0 ≤ mz := by
    have : (0 : ℤ) ≤ (n : ℤ) - 6 * tet (2 ^ b) - tet w := by
      have : ((tet w + 6 * tet (2 ^ b) : ℕ) : ℤ) ≤ n := by exact_mod_cast hup
      push_cast at this; linarith
    rw [hmz] at this; exact nonneg_of_mul_nonneg_right (by linarith) hb
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hmz0
  have hn : n = (w + 1).choose 3 + 6 * (2 ^ b + 1).choose 3 + 2 ^ b * m := by
    have : (n : ℤ) = tet w + 6 * tet (2 ^ b) + 2 ^ b * (m : ℤ) := by linarith
    have : n = tet w + 6 * tet (2 ^ b) + 2 ^ b * m := by exact_mod_cast this
    simpa [tet] using this
  have hm2 : m ≤ (2 ^ b) ^ 2 := by
    have h1 : (2 : ℤ) ^ b * m ≤ (2 ^ b) ^ 3 := by
      have : ((n : ℕ) : ℤ) ≤ ((6 * tet (2 ^ b) + tet w + (2 ^ b) ^ 3 : ℕ) : ℤ) := by exact_mod_cast hlow
      push_cast at this; linarith
    have h2 : (2 : ℤ) ^ b * m ≤ 2 ^ b * (2 ^ b) ^ 2 := by nlinarith
    have := le_of_mul_le_mul_left h2 hb
    exact_mod_cast this
  have hr := mres_spec 0 Sc0 s U om ω (m : ℤ) hinv hev (hres m hmz.symm) hom
  have hmod : m % 2 ^ s = mres 0 Sc0 s U om := by
    have : ((m % 2 ^ s : ℕ) : ℤ) = (mres 0 Sc0 s U om : ℤ) := by push_cast; exact hr
    exact_mod_cast this
  have hd : defS3 (mres 0 Sc0 s U om) s = true := goodS3_def 8 _ _ (by simpa [ruleRes] using hrule)
  exact apply_A111 n (2 ^ b) w m s _ hmod hd hm2 hn

end Tetrahedral
