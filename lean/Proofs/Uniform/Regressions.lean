import Proofs.Uniform.Rows

/-!
# Two pinned regressions for the selection route (`H = 2^29`, `Q(k) = tet k = (k³ − k)/6`)

**A.** Take `n = 90H³ + 1 + 32Hj` with `|32j| ≤ H²`.

* `regA_miss`: no `k` and no `h ≥ 28` put `r = n − Q(k)` into rows 0/16 of the old window, i.e.
  `2^h ∣ r` with `12G³ ≤ r + 2G ≤ 16G³`, where `G = 2^h`.
  * Only `h = 28, 29` fit by size.
  * `n ≡ 1 (mod G)`. Odd `k` give `Q(k) ≡ 0 (mod 4)`. For `k = 2u`,
    `3(Q(2u) − 1) = (u − 1)(4u² + 4u + 3)` with the second factor odd, so `u ≡ 1 (mod G)` and `k ≡ 2 (mod 2G)`.
  * The consecutive candidates `8H+2, 9H+2` (for `G = H/2`) and `6H+2, 8H+2` (for `G = H`) jump across the window.
* `regA_seven`: every such `n` is still a sum of seven. Take `k = 2` and `r = n − 1`, with equal centres
  `C = 4H`. Then `m = r/C − C² + 1 = (13/2)H² + 8j + 1 ∈ [0, C²]` and `m ≡ 1 (mod 8)`. This is the complete
  equal-centre rule `six_equal_eight` (`8C ∣ r`, `C³ ≤ r + C ≤ 2C³`).
* `regA_indices`: at `j = 0`, the explicit indices are `13H/2, 3H/2, 9H/2, 7H/2, 4H+1, 4H−1, 2`.

**B.** Take `n = 2809616027319847939844921897` with `H = 2^29` and `P = 2^25`.
* `regB_rows`: `k = 1744546514` lands in row 1, while `k = 1274784466` lands in row 16.
* `regB_seven`: the explicit indices `1274784466, 851006076, 222735748, 1792336450, 355147198, 1610612753,
  1610612719` sum to `n`.
-/

namespace Tetrahedral

open Simplex

/-- **Complete equal-centre rule.** `4 ∣ C`, `8C ∣ r`, `C³ ≤ r + C ≤ 2C³` ⇒ six terms (`m ≡ 1 mod 8`). -/
theorem six_equal_eight (C r : ℕ) (h4 : 4 ∣ C) (h8 : 8 * C ∣ r) (hlo : C ^ 3 ≤ r + C)
    (hhi : r + C ≤ 2 * C ^ 3) : SumOfAtMost 3 6 r := by
  obtain ⟨c, rfl⟩ := h4
  obtain ⟨q, rfl⟩ := h8
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp at hlo hhi ⊢; exact ⟨[], by simp, by simp, by simp⟩
  set C := 4 * c with hCdef
  have hC0 : 0 < C := by omega
  -- M = 8q − C² + 1
  have hq1 : C ^ 2 ≤ 8 * q + 1 := by
    have : C * C ^ 2 ≤ C * (8 * q + 1) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hC0
  have hq2 : 8 * q + 1 ≤ 2 * C ^ 2 := by
    have : C * (8 * q + 1) ≤ C * (2 * C ^ 2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hC0
  set M := 8 * q + 1 - C ^ 2 with hM
  have hC2 : C ^ 2 % 8 = 0 := by rw [hCdef]; ring_nf; omega
  refine six_of_divisor (8 * C * q) C M (by omega) (notExc_of_mod8_G _ (by omega)) ?_
  have h6 := six_mul_tet_int C
  have : ((8 * C * q : ℕ) : ℤ) = 6 * (tet C : ℤ) + C * (M : ℤ) := by
    have hMz : (M : ℤ) = 8 * q + 1 - C ^ 2 := by rw [hM]; push_cast [hq1]; ring
    rw [hMz, h6]; push_cast; ring
  exact_mod_cast this

/-- The regression scale `H = 2^29`. -/
abbrev HA : ℕ := 536870912

lemma tet_odd_mod4 (u : ℕ) : tet (2 * u + 1) % 4 = 0 := by
  have h := six_mul_tet_int (2 * u + 1)
  obtain ⟨w, hw⟩ := Nat.even_mul_succ_self u
  have hw' : (u : ℤ) * (u + 1) = 2 * w := by have := congrArg (Nat.cast : ℕ → ℤ) hw; push_cast at this; linarith
  have e : (6 : ℤ) * tet (2 * u + 1) = 8 * (w * (2 * u + 1) : ℕ) := by
    push_cast at h ⊢; rw [h]; linear_combination (4 * (2 * (u : ℤ) + 1)) * hw'
  have e' : 6 * tet (2 * u + 1) = 8 * (w * (2 * u + 1)) := by exact_mod_cast e
  generalize w * (2 * u + 1) = P at e'
  omega

lemma tet_two_sub_one (u : ℕ) : (3 * ((tet (2 * u) : ℤ) - 1)) = ((u : ℤ) - 1) * (4 * u ^ 2 + 4 * u + 3) := by
  have h := six_mul_tet_int (2 * u)
  push_cast at h
  nlinarith

lemma tet_mono' {a b : ℕ} (h : a ≤ b) : tet a ≤ tet b := by
  unfold tet; exact Nat.choose_le_choose 3 (by omega)

/-- If `2^h ∣ Q(2u) − 1`, then `u ≡ 1 (mod 2^h)`. -/
lemma u_cong_one (h u : ℕ) (hd : ((2 ^ h : ℕ) : ℤ) ∣ (tet (2 * u) : ℤ) - 1) : ((2 ^ h : ℕ) : ℤ) ∣ (u : ℤ) - 1 := by
  have h3 : ((2 ^ h : ℕ) : ℤ) ∣ ((u : ℤ) - 1) * (4 * u ^ 2 + 4 * u + 3) := by
    rw [← tet_two_sub_one]; exact Dvd.dvd.mul_left hd 3
  have hodd : IsCoprime ((2 ^ h : ℕ) : ℤ) (4 * (u : ℤ) ^ 2 + 4 * u + 3) := by
    push_cast
    apply IsCoprime.pow_left
    exact ⟨-(2 * (u : ℤ) ^ 2 + 2 * u + 1), 1, by ring⟩
  exact hodd.dvd_of_dvd_mul_right h3

/-- If `2^h ∣ n − 1` and `2^h ∣ n − Q(k)` with `h ≥ 2`, then `k = 2 + 2·2^h·t`. -/
lemma k_form (h n k : ℕ) (hh : 2 ≤ h) (hn1 : ((2 ^ h : ℕ) : ℤ) ∣ (n : ℤ) - 1) (hk : tet k ≤ n)
    (hdiv : 2 ^ h ∣ n - tet k) : ∃ t, k = 2 + 2 * 2 ^ h * t := by
  have hd : ((2 ^ h : ℕ) : ℤ) ∣ (n : ℤ) - tet k := by
    have := Int.natCast_dvd_natCast.mpr hdiv; push_cast [hk] at this ⊢; exact this
  have hq : ((2 ^ h : ℕ) : ℤ) ∣ (tet k : ℤ) - 1 := by
    have := dvd_sub hn1 hd; rw [show (n : ℤ) - 1 - (n - tet k) = tet k - 1 by ring] at this; exact this
  have h4 : (4 : ℤ) ∣ ((2 ^ h : ℕ) : ℤ) := by
    push_cast; exact ⟨2 ^ (h - 2), by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩
  rcases Nat.even_or_odd' k with ⟨u, rfl | rfl⟩
  · have hu := u_cong_one h u hq
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · subst hu0
      have : (4 : ℤ) ∣ (tet (2 * 0) : ℤ) - 1 := dvd_trans h4 hq
      have h0 : tet (2 * 0) = 0 := by decide
      rw [h0] at this; omega
    · have hu' : ((2 ^ h : ℕ) : ℤ) ∣ ((u - 1 : ℕ) : ℤ) := by push_cast [hu0]; exact hu
      obtain ⟨t, ht⟩ := Int.natCast_dvd_natCast.mp hu'
      exact ⟨t, by rw [mul_assoc]; omega⟩
  · have h1 := tet_odd_mod4 u
    have h2 : (4 : ℤ) ∣ (tet (2 * u + 1) : ℤ) - 1 := dvd_trans h4 hq
    omega

/-- **Regression A, miss.** -/
theorem regA_miss (n : ℕ) (j : ℤ) (hn : (n : ℤ) = 90 * (HA : ℤ) ^ 3 + 1 + 32 * HA * j)
    (hj : |32 * j| ≤ (HA : ℤ) ^ 2) (h k : ℕ) (hh : 28 ≤ h) (hk : tet k ≤ n)
    (hdiv : 2 ^ h ∣ n - tet k) (hlo : 12 * (2 ^ h) ^ 3 ≤ n - tet k + 2 * 2 ^ h)
    (hhi : n - tet k + 2 * 2 ^ h ≤ 16 * (2 ^ h) ^ 3) : False := by
  have hj' := abs_le.mp hj
  have b1 : (13772082937049855558252756993 : ℤ) ≤ n := by rw [hn]; norm_num at hj' ⊢; nlinarith
  have b2 : (n : ℤ) ≤ 14081567946871200626977538049 := by rw [hn]; norm_num at hj' ⊢; nlinarith
  have b1' : 13772082937049855558252756993 ≤ n := by exact_mod_cast b1
  have b2' : n ≤ 14081567946871200626977538049 := by exact_mod_cast b2
  have h34 : (17179869184 : ℤ) ∣ (n : ℤ) - 1 := ⟨810647932926689280 + j, by rw [hn]; norm_num; ring⟩
  -- h ≥ 30 is impossible by size
  have hh2 : h ≤ 29 := by
    by_contra hc; push_neg at hc
    have hG : 2 ^ 30 ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hc
    have hsub : n - tet k ≤ n := Nat.sub_le _ _
    generalize 2 ^ h = G at hG hlo hhi hdiv
    have hG3 : (2 ^ 30) ^ 3 ≤ G ^ 3 := Nat.pow_le_pow_left hG 3
    have hsq : (2 ^ 30) ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hG 2
    have hGG : (2 ^ 30) ^ 2 * G ≤ G ^ 3 := by
      rw [show G ^ 3 = G ^ 2 * G by ring]; exact Nat.mul_le_mul_right _ hsq
    norm_num at hG3 hGG
    omega
  have hn1 : ((2 ^ h : ℕ) : ℤ) ∣ (n : ℤ) - 1 := by
    refine dvd_trans ?_ h34
    push_cast
    exact ⟨2 ^ (34 - h), by rw [← pow_add, show h + (34 - h) = 34 by omega]; norm_num⟩
  obtain ⟨t, rfl⟩ := k_form h n k (by omega) hn1 hk hdiv
  have q6 := tet_val 3221225474 5570730187160504784413261825 (by norm_num)
  have q8 := tet_val 4294967298 13204693770824133680507650049 (by norm_num)
  have q9 := tet_val 4831838210 18801214369993373402177470465 (by norm_num)
  interval_cases h
  · -- G = 2^28 = H/2: k = 2 + Ht
    norm_num at hlo hhi
    rcases Nat.lt_or_ge t 9 with ht | ht
    · have := tet_mono' (show 2 + 536870912 * t ≤ 4294967298 by omega); omega
    · have := tet_mono' (show 4831838210 ≤ 2 + 536870912 * t by omega); omega
  · -- G = 2^29 = H: k = 2 + 2Ht
    norm_num at hlo hhi
    rcases Nat.lt_or_ge t 4 with ht | ht
    · have := tet_mono' (show 2 + 1073741824 * t ≤ 3221225474 by omega); omega
    · have := tet_mono' (show 4294967298 ≤ 2 + 1073741824 * t by omega); omega

/-- **Regression A, seven terms** via `k = 2` and equal centres `C = 4H`. -/
theorem regA_seven (n : ℕ) (j : ℤ) (hn : (n : ℤ) = 90 * (HA : ℤ) ^ 3 + 1 + 32 * HA * j)
    (hj : |32 * j| ≤ (HA : ℤ) ^ 2) : SumOfAtMost 3 7 n := by
  have hj' := abs_le.mp hj
  have b1 : (13772082937049855558252756993 : ℤ) ≤ n := by rw [hn]; norm_num at hj' ⊢; nlinarith
  have b2 : (n : ℤ) ≤ 14081567946871200626977538049 := by rw [hn]; norm_num at hj' ⊢; nlinarith
  have h1 : tet 2 = 1 := by decide
  have h8 : 8 * (4 * HA) ∣ n - tet 2 := by
    rw [h1]
    have hz : ((8 * (4 * HA) : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := by
      have hn1 : 1 ≤ n := by omega
      push_cast [hn1]
      exact ⟨810647932926689280 + j, by rw [hn]; norm_num; ring⟩
    exact Int.natCast_dvd_natCast.mp hz
  have h6 := six_equal_eight (4 * HA) (n - tet 2) ⟨HA, by ring⟩ h8
    (by rw [h1]; norm_num; omega) (by rw [h1]; norm_num; omega)
  have := seven_of_six_add _ 2 h6
  rwa [show tet 2 + (n - tet 2) = n by rw [h1]; omega] at this

/-- **Regression A, `j = 0`, explicit indices** `13H/2, 3H/2, 9H/2, 7H/2, 4H+1, 4H−1, 2`. -/
theorem regA_indices : SumOfAtMost 3 7 (90 * HA ^ 3 + 1) := by
  have e1 := tet_val 3489660928 7082693401848907457630306304 (by norm_num)
  have e2 := tet_val 805306368 87042659012253300444626944 (by norm_num)
  have e3 := tet_val 2415919104 2350151793330839115226152960 (by norm_num)
  have e4 := tet_val 1879048192 1105764149674180818151407616 (by norm_num)
  have e5 := tet_val 2147483649 1650586721353016709795020800 (by norm_num)
  have e6 := tet_val 2147483647 1650586716741330691367632896 (by norm_num)
  have e7 : tet 2 = 1 := by decide
  have h := sumOfAtMost_tets 7 [3489660928, 805306368, 2415919104, 1879048192, 2147483649, 2147483647, 2] (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e3, e4, e5, e6, e7] at h
  norm_num at h ⊢; exact h

/-- **Regression B, row labels.** `P = 2^25`: `k = 1744546514` gives row 1, `k = 1274784466` gives row 16;
both residuals lie in `[12H³ − 2H, 16H³ − 2H]`, `H = 2^29`. -/
theorem regB_rows :
    let n := 2809616027319847939844921897
    (n - tet 1744546514) % 2 ^ 25 = 0 ∧ ((n - tet 1744546514) / 2 ^ 25) % 32 = 1 ∧
    (n - tet 1274784466) % 2 ^ 25 = 0 ∧ ((n - tet 1274784466) / 2 ^ 25) % 32 = 16 ∧
    12 * HA ^ 3 ≤ n - tet 1744546514 + 2 * HA ∧ n - tet 1744546514 + 2 * HA ≤ 16 * HA ^ 3 ∧
    12 * HA ^ 3 ≤ n - tet 1274784466 + 2 * HA ∧ n - tet 1274784466 + 2 * HA ≤ 16 * HA ^ 3 := by
  have e1 := tet_val 1744546514 884904512143449425248049705 (by norm_num)
  have e2 := tet_val 1274784466 345270153383958268149553705 (by norm_num)
  intro n; simp only [n, e1, e2]; norm_num

/-- **Regression B, seven terms** at `k = 1274784466` (row 16): centres `H, 2H, 3H`. -/
theorem regB_seven : SumOfAtMost 3 7 2809616027319847939844921897 := by
  have e1 := tet_val 1274784466 345270153383958268149553705 (by norm_num)
  have e2 := tet_val 851006076 102718041971679884264900150 (by norm_num)
  have e3 := tet_val 222735748 1841698455684077244348874 (by norm_num)
  have e4 := tet_val 1792336450 959637830985362118003131425 (by norm_num)
  have e5 := tet_val 355147198 7465758327110317991263199 (by norm_num)
  have e6 := tet_val 1610612753 696341294147650412701811504 (by norm_num)
  have e7 := tet_val 1610612719 696341250048402861489913040 (by norm_num)
  have h := sumOfAtMost_tets 7 [1274784466, 851006076, 222735748, 1792336450, 355147198, 1610612753, 1610612719] (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e3, e4, e5, e6, e7] at h
  norm_num at h; exact h

end Tetrahedral
