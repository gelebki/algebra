import Proofs.Uniform.SixBand
import Proofs.Uniform.Classify
import Proofs.Uniform.ThreeRoots

/-!
# A depth-2 repair rule: centre `27H/4`, form (1,1,1), comb point `w = λ₀ + 13H`

For `H = 2^a` and a root `ω₀` of `tet ω₀ ≡ n (mod 2H)` with `⌊ω₀/H⌋ ≡ 1 (mod 4)`, put
`λ₀ = ω₀ mod H`, `w = λ₀ + 13H`, `h = 27H/4`. If `a ≡ 5 (mod 54)` (so `H ≡ 32 mod 81`),
`λ₀ ≡ 10 (mod 81)` and `n ≡ 1 (mod 27)`, then `8h = 54H ∣ n − tet w`, so
`m = (n − 6·tet h − tet w)/h ≡ 1 (mod 8)`, and on the whole window `935 ≤ n/H³ ≤ 1873/2` the
size bounds `0 ≤ m ≤ h²` hold because `13H ≤ w < 14H`. `seven_A` then gives seven terms.
-/

namespace Tetrahedral

open Simplex

lemma two_pow_mod81 (a : ℕ) (ha : a % 54 = 5) : 2 ^ a % 81 = 32 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 54 * k + 5 := ⟨a / 54, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- **Rule 27H/4.** -/
theorem seven_rule_27_4 (a n ω₀ : ℕ) (ha : 26 ≤ a) (ha54 : a % 54 = 5)
    (hroot : (2 : ℤ) ^ (a + 1) ∣ (tet ω₀ : ℤ) - n)
    (hdig : (ω₀ / 2 ^ a) % 4 = 1) (hlam : (ω₀ % 2 ^ a) % 81 = 10) (hn27 : n % 27 = 1)
    (hlo : 935 * 8 ^ a ≤ n) (hhi : 2 * n ≤ 1873 * 8 ^ a) : SumOfAtMost 3 7 n := by
  set H := 2 ^ a with hH
  obtain ⟨c, hc⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
  set Hq := 2 ^ c with hHq
  have hH4 : H = 4 * Hq := by rw [hH, hc, pow_add]; ring
  set h := 27 * Hq with hh
  set lam := ω₀ % H
  set w := lam + 13 * H with hw
  have hlamlt : lam < H := Nat.mod_lt _ (by positivity)
  -- (1) dyadic: 2^(a+2) ∣ w − ω₀, hence 2^(a+1) ∣ tet w − n
  have hdecomp := Nat.mod_add_div ω₀ H
  obtain ⟨t, ht⟩ : ∃ t, ω₀ / H = 4 * t + 1 := ⟨ω₀ / H / 4, by omega⟩
  have hwω : (2 : ℤ) ^ (a + 1 + 1) ∣ (w : ℤ) - ω₀ := by
    refine ⟨3 - t, ?_⟩
    have e : (ω₀ : ℤ) = lam + H * (4 * t + 1) := by
      rw [ht] at hdecomp
      have : ((lam + H * (4 * t + 1) : ℕ) : ℤ) = ω₀ := by exact_mod_cast hdecomp
      rw [← this]; push_cast; ring
    rw [e, hw]; push_cast; rw [pow_add, pow_add]; push_cast [hH]; ring
  have h2 : (2 : ℤ) ^ (a + 1) ∣ (tet w : ℤ) - n := by
    have := dvd_add (tet_congr_even w ω₀ (a + 1) hwω) hroot
    simpa using this
  -- (2) 3-adic: w ≡ 21 (mod 81), tet w ≡ 1 ≡ n (mod 27)
  have hH81 : H % 81 = 32 := two_pow_mod81 a ha54
  have hw81 : w % 81 = 21 := by rw [hw]; omega
  have h3 : (27 : ℤ) ∣ (tet w : ℤ) - n := by
    have hw' : (3 : ℤ) ^ (3 + 1) ∣ (w : ℤ) - (21 : ℕ) := by
      have := Nat.mod_add_div w 81
      refine ⟨((w / 81 : ℕ) : ℤ), ?_⟩
      have : (w : ℤ) = 21 + 81 * ((w / 81 : ℕ) : ℤ) := by
        have h' : w = 21 + 81 * (w / 81) := by omega
        exact_mod_cast h'
      rw [this]; norm_num
    have h1 := tet_congr_three w 21 3 hw'
    have ht21 : tet 21 = 1540 := by decide
    rw [ht21] at h1
    have hn : (27 : ℤ) ∣ (1540 : ℤ) - n := by
      have := Nat.mod_add_div n 27
      refine ⟨57 - ((n / 27 : ℕ) : ℤ), ?_⟩
      have : (n : ℤ) = 1 + 27 * ((n / 27 : ℕ) : ℤ) := by
        have h' : n = 1 + 27 * (n / 27) := by omega
        exact_mod_cast h'
      rw [this]; ring
    have := dvd_add h1 hn
    simpa using this
  -- (3) CRT: 8h = 27·2^(a+1) ∣ tet w − n
  have h8h : (8 * (h : ℤ)) ∣ (tet w : ℤ) - n := by
    have hcop : IsCoprime ((2 : ℤ) ^ (a + 1)) 27 := by
      apply IsCoprime.pow_left; exact ⟨-13, 1, by norm_num⟩
    have := hcop.mul_dvd h2 h3
    have e : (2 : ℤ) ^ (a + 1) * 27 = 8 * h := by
      rw [hh, hc, pow_add, pow_add, hHq]; push_cast; ring
    rwa [e] at this
  obtain ⟨s, hs⟩ := h8h
  -- (4) m = 8(−s) − h² + 1  with  n − 6 tet h − tet w = h·m
  have h6h := six_mul_tet_int h
  set m : ℤ := -8 * s - (h : ℤ) ^ 2 + 1 with hm
  have hmeq : (n : ℤ) - 6 * tet h - tet w = h * m := by
    rw [hm]; linear_combination -hs - h6h
  -- (5) size: 0 ≤ m ≤ h²
  have hHpos : (1 : ℤ) ≤ Hq := by
    have : 1 ≤ Hq := Nat.one_le_two_pow
    exact_mod_cast this
  have hX : (8 : ℤ) ^ a = (4 * Hq) ^ 3 := by
    have : (8 : ℕ) ^ a = H ^ 3 := by rw [hH, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hH4] at this; exact_mod_cast this
  have hlo' : 935 * ((4 : ℤ) * Hq) ^ 3 ≤ n := by
    have : ((935 * 8 ^ a : ℕ) : ℤ) ≤ n := by exact_mod_cast hlo
    push_cast at this; rw [hX] at this; exact this
  have hhi' : 2 * (n : ℤ) ≤ 1873 * ((4 : ℤ) * Hq) ^ 3 := by
    have : ((2 * n : ℕ) : ℤ) ≤ ((1873 * 8 ^ a : ℕ) : ℤ) := by exact_mod_cast hhi
    push_cast at this; rw [hX] at this; exact this
  have hwlo : 13 * (4 * (Hq : ℤ)) ≤ w := by
    have : 13 * H ≤ w := by rw [hw]; omega
    rw [hH4] at this; exact_mod_cast this
  have hwhi : (w : ℤ) < 14 * (4 * Hq) := by
    have : w < 14 * H := by rw [hw]; omega
    rw [hH4] at this; exact_mod_cast this
  have h6w := six_mul_tet_int w
  have hhz : (h : ℤ) = 27 * Hq := by rw [hh]; push_cast; ring
  have hhpos : (0 : ℤ) < h := by rw [hhz]; linarith
  have hw0 : (0 : ℤ) ≤ w := by positivity
  have e6 : 6 * ((n : ℤ) - 6 * tet h - tet w)
      = 6 * n - 6 * (19683 * (Hq : ℤ) ^ 3) + 6 * (27 * Hq) - (w : ℤ) ^ 3 + w := by
    rw [hhz] at h6h; linear_combination (-6) * h6h - h6w
  have hHq3 : (0 : ℤ) ≤ (Hq : ℤ) ^ 3 := by positivity
  have hm0 : 0 ≤ m := by
    have hc3 : (w : ℤ) ^ 3 < 175616 * (Hq : ℤ) ^ 3 := by
      have h1 := pow_lt_pow_left₀ hwhi hw0 (by norm_num : (3 : ℕ) ≠ 0)
      have e : ((14 : ℤ) * (4 * Hq)) ^ 3 = 175616 * (Hq : ℤ) ^ 3 := by ring
      linarith
    have hl : 59840 * (Hq : ℤ) ^ 3 ≤ n := by
      have e : (935 : ℤ) * (4 * Hq) ^ 3 = 59840 * (Hq : ℤ) ^ 3 := by ring
      linarith
    have key : 0 < 6 * ((h : ℤ) * m) := by
      rw [← hmeq, e6]; linarith
    have : 0 < (h : ℤ) * m := by linarith
    exact (pos_of_mul_pos_right this hhpos.le).le
  have hmh : m ≤ (h : ℤ) ^ 2 := by
    have hc3 : 140608 * (Hq : ℤ) ^ 3 ≤ (w : ℤ) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hwlo 3
      have e : ((13 : ℤ) * (4 * Hq)) ^ 3 = 140608 * (Hq : ℤ) ^ 3 := by ring
      linarith
    have hu : 2 * (n : ℤ) ≤ 119872 * (Hq : ℤ) ^ 3 := by
      have e : (1873 : ℤ) * (4 * Hq) ^ 3 = 119872 * (Hq : ℤ) ^ 3 := by ring
      linarith
    have hw14 : (w : ℤ) ≤ 56 * Hq := by linarith
    have hh3 : (h : ℤ) * (h : ℤ) ^ 2 = 19683 * (Hq : ℤ) ^ 3 := by rw [hhz]; ring
    have hq3 : (Hq : ℤ) ≤ (Hq : ℤ) ^ 3 := by
      have : (1 : ℤ) ≤ (Hq : ℤ) ^ 2 := by nlinarith
      nlinarith
    have key : 6 * ((h : ℤ) * m) ≤ 6 * ((h : ℤ) * (h : ℤ) ^ 2) := by
      rw [← hmeq, e6, hh3]; linarith
    have k2 : (h : ℤ) * m ≤ h * h ^ 2 := by linarith
    exact le_of_mul_le_mul_left k2 hhpos
  -- (6) m ≡ 1 (mod 8), conclude with seven_A
  have hh8 : (8 : ℤ) ∣ (h : ℤ) ^ 2 := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    refine ⟨(27 : ℤ) ^ 2 * 2 * 2 ^ (2 * c'), ?_⟩
    rw [hhz, hHq]; push_cast; ring
  obtain ⟨mn, hmn⟩ := Int.eq_ofNat_of_zero_le hm0
  clear_value m w lam h Hq H
  have hm8 : mn % 8 = 1 := by
    have : (mn : ℤ) % 8 = 1 := by
      rw [← hmn, hm]; obtain ⟨k8, hk8⟩ := hh8; rw [hk8]; omega
    omega
  have hmnh : mn ≤ h ^ 2 := by
    have : (mn : ℤ) ≤ (h : ℤ) ^ 2 := by rw [← hmn]; exact hmh
    exact_mod_cast this
  have hn : n = (w + 1).choose 3 + 6 * (h + 1).choose 3 + h * mn := by
    have h1 := hmeq
    rw [hmn] at h1
    have h2 : n = tet w + 6 * tet h + h * mn := by
      zify
      linear_combination h1
    unfold tet at h2
    exact h2
  exact seven_A n h w mn (notExc_of_mod4 mn (by omega)) hmnh hn

/-- **Concrete regression** (the realized cell-1853 state, `a = 167`). -/
theorem seven_rule_27_4_regression : SumOfAtMost 3 7 6130368785156504110207059522359082050960635077949983944372380539164875626763398898652646291834995954746105522494146556253453422878912111149231648540727296 := by
  have hroot : (2 : ℤ) ^ (167 + 1) ∣ (tet 4815599368584136856067675858292939257565078565646336 : ℤ) - 6130368785156504110207059522359082050960635077949983944372380539164875626763398898652646291834995954746105522494146556253453422878912111149231648540727296 := by
    refine ⟨33361236867960294809086793416398916580608471306755468236306403296580928478448341244231195481658126914904, ?_⟩
    have h6 := six_mul_tet_int 4815599368584136856067675858292939257565078565646336
    have e : ((4815599368584136856067675858292939257565078565646336 : ℕ) : ℤ) ^ 3 - (4815599368584136856067675858292939257565078565646336 : ℕ) - 6 * 6130368785156504110207059522359082050960635077949983944372380539164875626763398898652646291834995954746105522494146556253453422878912111149231648540727296 = 6 * (2 ^ (167 + 1) * 33361236867960294809086793416398916580608471306755468236306403296580928478448341244231195481658126914904) := by norm_num
    push_cast at h6 e ⊢
    linarith
  exact seven_rule_27_4 167 6130368785156504110207059522359082050960635077949983944372380539164875626763398898652646291834995954746105522494146556253453422878912111149231648540727296 4815599368584136856067675858292939257565078565646336 (by norm_num) (by norm_num) hroot
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Tetrahedral

#print axioms Tetrahedral.seven_rule_27_4
#print axioms Tetrahedral.seven_rule_27_4_regression
