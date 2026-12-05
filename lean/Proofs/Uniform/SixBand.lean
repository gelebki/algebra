import Proofs.SevenBridge
import Proofs.Tetrahedral

/-!
# Reduction: a six-term band implies seven tetrahedral numbers for every `n`

**Hypothesis `SixBand`.** For every `a ≥ 26` and every `r` with `4 ∣ r`, `935·8^a ≤ r` and
`2r ≤ 1873·8^a`, `r` is a sum of at most six tetrahedral numbers.

**Theorem `seven_of_sixBand`.** `SixBand → ∀ n, SumOfAtMost 3 7 n`.

Proof: `n ≤ B` is `seven_upto_B`. For `n > B` take `a` maximal with `1873·8^a ≤ n` (then `a ≥ 26`
because `1873·8^26 ≤ B`, and `n < 1873·8^(a+1)`). Choose `k ≡ 2·(n mod 4) (mod 8)` maximal with
`tet k ≤ n − 935·8^a`. Then `tet k ≡ n (mod 4)`, `k < 50·2^a` (from `k³ ≤ 8·tet k`), the comb step
`tet (k+8) − tet k = 4k² + 32k + 84` is at most `(3/2)·8^a`, so `r = n − tet k` lies in the band, and
`n = tet k + r` uses one more term.
-/

namespace Tetrahedral

open Simplex

/-- The six-term band hypothesis. -/
def SixBand : Prop :=
  ∀ a r : ℕ, 26 ≤ a → 4 ∣ r → 935 * 8 ^ a ≤ r → 2 * r ≤ 1873 * 8 ^ a → SumOfAtMost 3 6 r

lemma tet_step8 (k : ℕ) : tet (k + 8) = tet k + (4 * k ^ 2 + 32 * k + 84) := by
  have h1 := six_mul_tet_int (k + 8)
  have h2 := six_mul_tet_int k
  have : (tet (k + 8) : ℤ) = tet k + (4 * k ^ 2 + 32 * k + 84) := by
    push_cast at h1; linarith
  exact_mod_cast this

lemma tet_mod4_class (k0 j : ℕ) : tet (k0 + 8 * j) % 4 = tet k0 % 4 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k0 + 8 * (j + 1) = (k0 + 8 * j) + 8 by ring, tet_step8]
    omega

lemma tet_cube_le (k : ℕ) (hk : 2 ≤ k) : k ^ 3 ≤ 8 * tet k := by
  have h := six_mul_tet_int k
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have : ((k : ℤ)) ^ 3 ≤ 8 * tet k := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ k) (by linarith : (0 : ℤ) ≤ k - 2))
      (by linarith : (0 : ℤ) ≤ k + 2)]
  exact_mod_cast this

lemma le_tet (m : ℕ) (hm : 3 ≤ m) : m ≤ tet m := by
  have h := six_mul_tet_int m
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have : (m : ℤ) ≤ tet m := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m) (by nlinarith : (0 : ℤ) ≤ (m : ℤ) ^ 2 - 7)]
  exact_mod_cast this

lemma tet_le_35 (k0 : ℕ) (h : k0 ≤ 6) : tet k0 ≤ 35 := by
  interval_cases k0 <;> decide

/-- **Selection lemma.** -/
theorem select_k (a n : ℕ) (ha : 26 ≤ a) (hlo : 1873 * 8 ^ a ≤ n) (hhi : n < 1873 * 8 ^ (a + 1)) :
    ∃ k, tet k ≤ n ∧ 4 ∣ n - tet k ∧ 935 * 8 ^ a ≤ n - tet k ∧ 2 * (n - tet k) ≤ 1873 * 8 ^ a := by
  set t := 2 ^ a with ht
  have hX : 8 ^ a = t ^ 3 := by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num
  have ht26 : 2 ^ 26 ≤ t := Nat.pow_le_pow_right (by norm_num) ha
  rw [hX] at hlo ⊢
  rw [pow_succ, hX] at hhi
  set k0 := 2 * (n % 4) with hk0
  have hk0le : k0 ≤ 6 := by omega
  have hk0mod : tet k0 % 4 = n % 4 := by
    have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases h : n % 4 <;> simp [hk0, h] <;> decide
  set U := n - 935 * t ^ 3 with hU
  have hUge : 938 * t ^ 3 ≤ U := by omega
  have ht3 : 2 ^ 78 ≤ t ^ 3 := by
    calc (2 : ℕ) ^ 78 = (2 ^ 26) ^ 3 := by norm_num
      _ ≤ t ^ 3 := Nat.pow_le_pow_left ht26 3
  have hex : ∃ j, U < tet (k0 + 8 * (j + 1)) := by
    refine ⟨U, ?_⟩
    have h1 : 3 ≤ k0 + 8 * (U + 1) := by omega
    have := le_tet _ h1
    omega
  classical
  set j := Nat.find hex with hj
  have hjspec : U < tet (k0 + 8 * (j + 1)) := Nat.find_spec hex
  set k := k0 + 8 * j with hk
  have hkU : tet k ≤ U := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [hk, h0]; simp; have := tet_le_35 k0 hk0le; omega
    · have hmin := Nat.find_min hex (show j - 1 < j by omega)
      push_neg at hmin
      rw [show j - 1 + 1 = j by omega] at hmin
      exact hmin
  have hnext : tet (k + 8) = tet k + (4 * k ^ 2 + 32 * k + 84) := tet_step8 k
  have hk8 : k + 8 = k0 + 8 * (j + 1) := by rw [hk]; ring
  rw [← hk8] at hjspec
  -- k < 50 t
  have hk50 : k < 50 * t := by
    by_contra hc
    push_neg at hc
    have hk2 : 2 ≤ k := by
      have : 2 ^ 26 * 50 ≤ k := by nlinarith
      omega
    have h1 := tet_cube_le k hk2
    have h2 : (50 * t) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hc 3
    have h3 : 8 * tet k ≤ 8 * n := by omega
    have h4 : n < 1873 * (t ^ 3 * 8) := hhi
    have : 125000 * t ^ 3 ≤ 8 * n := by nlinarith
    nlinarith
  -- step bound
  have hstep : 2 * (4 * k ^ 2 + 32 * k + 84) ≤ 3 * t ^ 3 := by
    have hk2 : k ^ 2 ≤ 2500 * t ^ 2 := by nlinarith
    have : 8 * k ^ 2 + 64 * k + 168 ≤ 20000 * t ^ 2 + 3200 * t + 168 := by nlinarith
    have ht2 : 2 ^ 26 * t ^ 2 ≤ t ^ 3 := by
      rw [pow_succ t 2]; nlinarith
    nlinarith
  refine ⟨k, by omega, ?_, by omega, by omega⟩
  have hm := tet_mod4_class k0 j
  rw [← hk] at hm
  have : tet k ≤ n := by omega
  omega

lemma seven_of_six_add (r k : ℕ) (h : SumOfAtMost 3 6 r) : SumOfAtMost 3 7 (tet k + r) := by
  obtain ⟨l, hl, hent, hsum⟩ := h
  by_cases hk : 2 ≤ k
  · refine ⟨tet k :: l, by simp; omega, ?_, by simp [hsum]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k + 1, by omega, rfl⟩
    · exact hent x hx
  · have : tet k = 0 := by
      interval_cases k <;> decide
    rw [this, zero_add]
    exact ⟨l, by omega, hent, hsum⟩

/-- **Reduction theorem.** The six-term band implies seven tetrahedral numbers for every `n`. -/
theorem seven_of_sixBand (hband : SixBand) : ∀ n : ℕ, SumOfAtMost 3 7 n := by
  intro n
  by_cases hB : n ≤ 600034713267865034226469569
  · exact seven_upto_B n hB
  push_neg at hB
  classical
  have hex : ∃ a, n < 1873 * 8 ^ (a + 1) := by
    refine ⟨n, ?_⟩
    have : n < 8 ^ (n + 1) := by
      calc n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ 8 ^ n := Nat.pow_le_pow_left (by norm_num) n
        _ ≤ 8 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set a := Nat.find hex with ha
  have hhi : n < 1873 * 8 ^ (a + 1) := Nat.find_spec hex
  have hB26 : 1873 * 8 ^ 26 ≤ 600034713267865034226469569 := by norm_num
  have ha26 : 26 ≤ a := by
    by_contra hc
    push_neg at hc
    have : 8 ^ (a + 1) ≤ 8 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlo : 1873 * 8 ^ a ≤ n := by
    have hmin := Nat.find_min hex (show a - 1 < a by omega)
    push_neg at hmin
    rwa [show a - 1 + 1 = a by omega] at hmin
  obtain ⟨k, hkn, h4, hr1, hr2⟩ := select_k a n ha26 hlo hhi
  have := seven_of_six_add (n - tet k) k (hband a (n - tet k) ha26 h4 hr1 hr2)
  rwa [show tet k + (n - tet k) = n by omega] at this

end Tetrahedral

#print axioms Tetrahedral.seven_of_sixBand
