import Proofs.Uniform.Window123Even

/-!
# Global assembly: the 32-row window hypothesis implies seven for every `n`

`RowHyp`: for every `h ≥ 28`, `H = 2^h`, `P = H/16 = 2^(h−4)`, and every `r` with `P ∣ r` and
`12H³ ≤ r + 2H ≤ 16H³`, `r` is a sum of at most six tetrahedral numbers.

**Selection.** Let `n > B = 600034713267865034226469569`.
1. Choose the dyadic `H` with `769H³ ≤ 64n < 8·769H³`. If `h ≤ 27`, then `n < 96.125·8^27 < B`, so `h ≥ 28`.
2. The dyadic selector gives `t < P` with `Q(2t) ≡ n (mod P)`. On `k_j = 2t + 2Pj`, take the last `j` with
   `Q(k_j) ≤ n − 12H³ + 2H`. The initial candidate fits: `Q(2t) < (2P)³/6 ≤ n − 12H³`.
3. Put `r = n − Q(k)`. Then `P ∣ r` and `r + 2H ≥ 12H³`.
4. If `r + 2H > 16H³`, then `Q(k) < 80.125H³ + 2H < Q(126P)`. So `k + 2P < 128P = 8H`, and
   `Q(k+2P) − Q(k) ≤ 2P·(8H)²/2 = 4H³`. This contradicts the choice of the last `k`.

In units of `P` (`H = 16P`): `12H³ = 49152P³`, `16H³ = 65536P³`, `2H = 32P`, `4H³ = 16384P³`.
-/

namespace Tetrahedral

open Simplex

/-- The 32-row sufficient hypothesis (kept visible). -/
def RowHyp : Prop :=
  ∀ h r : ℕ, 28 ≤ h → 2 ^ (h - 4) ∣ r → 12 * (2 ^ h) ^ 3 ≤ r + 2 * 2 ^ h →
    r + 2 * 2 ^ h ≤ 16 * (2 ^ h) ^ 3 → SumOfAtMost 3 6 r

/-- Exact cubic step: `2(Q(a+d) − Q(a)) ≤ d(a+d)²`. -/
lemma tet_step_le (a d : ℕ) : 2 * ((tet (a + d) : ℤ) - tet a) ≤ (d : ℤ) * ((a : ℤ) + d) ^ 2 := by
  have h1 := six_mul_tet_int (a + d)
  have h2 := six_mul_tet_int a
  push_cast at h1
  have ha : (0 : ℤ) ≤ a := by positivity
  have hd : (0 : ℤ) ≤ d := by positivity
  nlinarith [mul_nonneg (mul_nonneg ha hd) hd, mul_nonneg hd (mul_nonneg hd hd), mul_nonneg ha (mul_nonneg ha hd)]

lemma tet_ge_self (x : ℕ) (hx : 3 ≤ x) : x ≤ tet x := by
  have h := six_mul_tet_int x
  have : (x : ℤ) ≤ tet x := by
    have hx' : (3 : ℤ) ≤ x := by exact_mod_cast hx
    have h9 : (9 : ℤ) ≤ (x : ℤ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℤ) ≤ x)]
  exact_mod_cast this

/-- **Selection theorem.** -/
theorem seven_of_rowHyp (hyp : RowHyp) : ∀ n : ℕ, SumOfAtMost 3 7 n := by
  intro n
  by_cases hB : n ≤ 600034713267865034226469569
  · exact seven_upto_B n hB
  push_neg at hB
  -- choose h
  have hex : ∃ h, 64 * n < 6152 * 8 ^ h := ⟨n, by
    have : n < 8 ^ n := Nat.lt_pow_self (by norm_num)
    omega⟩
  classical
  set h := Nat.find hex with hhdef
  have hup : 64 * n < 6152 * 8 ^ h := Nat.find_spec hex
  have h28 : 28 ≤ h := by
    by_contra hc; push_neg at hc
    have : 8 ^ h ≤ 8 ^ 27 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 64 * n < 6152 * 8 ^ 27 := by omega
    norm_num at this; omega
  have hlo : 769 * 8 ^ h ≤ 64 * n := by
    have hmin := Nat.find_min hex (show h - 1 < h by omega)
    push_neg at hmin
    have : 8 ^ h = 8 * 8 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  -- P = 2^(h-4), H = 16 P
  set P := 2 ^ (h - 4) with hP
  have hP0 : 1 ≤ P := Nat.one_le_two_pow
  have hPP : P ≤ P ^ 3 := Nat.le_self_pow (by norm_num) P
  have h8P : 8 ^ h = 4096 * P ^ 3 := by
    rw [hP, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul,
      show 4096 = 2 ^ 12 by norm_num, ← pow_add]; congr 1; omega
  have hHP : 2 ^ h = 16 * P := by
    rw [hP, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hn1 : 49216 * P ^ 3 ≤ n := by rw [h8P] at hlo; omega
  have hn2 : n < 393728 * P ^ 3 := by rw [h8P] at hup; omega
  -- selector
  obtain ⟨t, htP, hsel⟩ := exists_tet_two_mod (h - 4) n
  rw [← hP] at htP hsel
  -- predicate: the next index overshoots the lower window edge
  have hex2 : ∃ j, n + 32 * P < 49152 * P ^ 3 + tet (2 * t + 2 * P * (j + 1)) := ⟨n, by
    have h3 : 3 ≤ 2 * t + 2 * P * (n + 1) := by
      have : 3 ≤ 2 * P * (n + 1) := by nlinarith
      omega
    have := tet_ge_self _ h3
    have : 32 * P ≤ 49152 * P ^ 3 := by nlinarith [Nat.pow_le_pow_left hP0 2]
    nlinarith⟩
  set j := Nat.find hex2 with hjdef
  have hnext : n + 32 * P < 49152 * P ^ 3 + tet (2 * t + 2 * P * (j + 1)) := Nat.find_spec hex2
  have hcur : 49152 * P ^ 3 + tet (2 * t + 2 * P * j) ≤ n + 32 * P := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, mul_zero, add_zero]
      have h6 := six_mul_tet_int (2 * t)
      have : (tet (2 * t) : ℤ) ≤ 64 * (P : ℤ) ^ 3 := by
        have ht : (2 * t : ℤ) < 2 * P := by exact_mod_cast (by omega : 2 * t < 2 * P)
        have ht0 : (0 : ℤ) ≤ 2 * t := by positivity
        push_cast at h6 ht ht0 ⊢
        nlinarith [pow_le_pow_left₀ ht0 ht.le 3]
      have : tet (2 * t) ≤ 64 * P ^ 3 := by exact_mod_cast this
      omega
    · have hmin := Nat.find_min hex2 (show j - 1 < j by omega)
      push_neg at hmin
      rw [show j - 1 + 1 = j by omega] at hmin
      exact hmin
  set k := 2 * t + 2 * P * j with hk
  -- divisibility
  have hdiv : P ∣ n - tet k := by
    obtain ⟨hC, _⟩ := Cj_spec t P (h - 4) j hP
    have hk2 : k = 2 * (t + j * P) := by rw [hk]; ring
    have hmono := tet_two_mono t (t + j * P) (by omega)
    have h1 : P ∣ n - tet (2 * t) := by
      apply Nat.dvd_of_mod_eq_zero; apply Nat.sub_mod_eq_zero_of_mod_eq; exact hsel.symm
    have hkn : tet k ≤ n := by omega
    have : n - tet k = (n - tet (2 * t)) - (tet (2 * (t + j * P)) - tet (2 * t)) := by
      rw [hk2]; omega
    rw [this, ← hC]
    exact Nat.dvd_sub h1 (dvd_mul_right _ _)
  have hkn : tet k ≤ n := by omega
  -- upper bound by contradiction
  have hupper : n - tet k + 32 * P ≤ 65536 * P ^ 3 := by
    by_contra hc; push_neg at hc
    have hQk : tet k + 65536 * P ^ 3 < n + 32 * P := by omega
    have hk126 : k < 126 * P := by
      by_contra hc2; push_neg at hc2
      have h6 := six_mul_tet_int k
      have hkz : (126 * P : ℤ) ≤ k := by exact_mod_cast hc2
      have hQz : (tet k : ℤ) + 65536 * P ^ 3 < n + 32 * P := by exact_mod_cast hQk
      have hnz : (n : ℤ) < 393728 * P ^ 3 := by exact_mod_cast hn2
      have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast hP0
      have hc3 : (126 * (P : ℤ)) ^ 3 ≤ (k : ℤ) ^ 3 := pow_le_pow_left₀ (by positivity) hkz 3
      -- k³ − k ≥ (126P)³ − 126P
      have hk1 : (k : ℤ) ^ 3 - k ≥ (126 * (P : ℤ)) ^ 3 - 126 * P := by
        have hq1 : (1 : ℤ) ≤ (126 * (P : ℤ)) ^ 2 := by nlinarith
        have hq2 : (0 : ℤ) ≤ (k : ℤ) * (126 * P) := by positivity
        have hfac : (0 : ℤ) ≤ (k : ℤ) ^ 2 + k * (126 * P) + (126 * P) ^ 2 - 1 := by nlinarith [sq_nonneg (k : ℤ)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hkz) hfac]
      have e : (126 * (P : ℤ)) ^ 3 = 2000376 * (P : ℤ) ^ 3 := by ring
      rw [e] at hk1
      have hPPz : (P : ℤ) ≤ (P : ℤ) ^ 3 := by exact_mod_cast hPP
      linarith
    have hstep := tet_step_le k (2 * P)
    have hk' : k + 2 * P = 2 * t + 2 * P * (j + 1) := by rw [hk]; ring
    rw [hk'] at hstep
    have hkz : (k : ℤ) + 2 * P < 128 * P := by exact_mod_cast (by omega : k + 2 * P < 128 * P)
    have hk0 : (0 : ℤ) ≤ (k : ℤ) + 2 * P := by positivity
    have hsq : ((k : ℤ) + 2 * P) ^ 2 ≤ (128 * (P : ℤ)) ^ 2 := pow_le_pow_left₀ hk0 hkz.le 2
    have hP0z : (0 : ℤ) ≤ P := by positivity
    have hnextz : (n : ℤ) + 32 * P < 49152 * P ^ 3 + tet (2 * t + 2 * P * (j + 1)) := by exact_mod_cast hnext
    have hQz : (tet k : ℤ) + 65536 * P ^ 3 < n + 32 * P := by exact_mod_cast hQk
    have hb : (2 * P : ℤ) * ((k : ℤ) + 2 * P) ^ 2 ≤ 32768 * (P : ℤ) ^ 3 := by
      calc (2 * P : ℤ) * ((k : ℤ) + 2 * P) ^ 2 ≤ 2 * P * (128 * P) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 32768 * (P : ℤ) ^ 3 := by ring
    push_cast at hstep
    linarith
  -- apply the row hypothesis
  have hr := hyp h (n - tet k) h28 (by rw [← hP]; exact hdiv)
    (by rw [hHP, show (16 * P) ^ 3 = 4096 * P ^ 3 by ring]; omega)
    (by rw [hHP, show (16 * P) ^ 3 = 4096 * P ^ 3 by ring]; omega)
  have := seven_of_six_add _ k hr
  rwa [show tet k + (n - tet k) = n by omega] at this

end Tetrahedral
