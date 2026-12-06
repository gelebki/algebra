import Proofs.Uniform.BroadPrimes

/-!
# One broad-band slice `[a·g³, (a+1)·g³)` at 99%

`g = 2^k`, `k ≥ 19`, `T = 65536`, `E = g/T`, `B` with `8 ∣ B`, `192B³ ≤ aT³`, `(a+1)T³ ≤ 206B³` (so the slice lies in
`[189D³, 207D³ − 5D]`, `D = BE`); pool: the window `(bigP.drop s).take 800` of certified primes, all in
`[19B/4, 21B/4]`; per-row inequality for every `M ≥ 2^51` (each row has `M = 2^45·E² ≥ 2^51` entries).
-/

namespace Tetrahedral

open Simplex Finset

def poolOf (s : ℕ) : List ℕ := (bigP.drop s).take 800

def poolOK (B s : ℕ) : Bool := (poolOf s).length == 800 && (poolOf s).all (fun p => 19 * B ≤ 4 * p && 4 * p ≤ 21 * B)

theorem slice99 (a B s k : ℕ) (hk : 19 ≤ k) (ha : a < 400) (hB : 8 ∣ B) (hB0 : 0 < B) (h1 : 192 * B ^ 3 ≤ a * 65536 ^ 3)
    (h2 : (a + 1) * 65536 ^ 3 ≤ 206 * B ^ 3) (hpool : poolOK B s = true)
    (hnum : ∀ M, 2 ^ 51 ≤ M → 99 * ((M * (800 * (5 * B / 8)) * (21 * B / 4 + 799 * (5 * B / 8)) +
      (21 * B / 4) ^ 2 * (800 * (5 * B / 8) + 800 * 799 * (5 * B / 8) ^ 2)) * (M + 1)) ≤
      100 * (800 * (5 * B / 8) * (M - 21 * B / 4)) ^ 2) :
    99 * (2 ^ k) ^ 3 ≤ 100 * ((Icc (a * (2 ^ k) ^ 3) ((a + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  simp only [poolOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hpool
  obtain ⟨hlen, hall⟩ := hpool
  have hsub : (poolOf s).Sublist bigP := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hnd : (poolOf s).Nodup := ((bigP_pairwise.sublist hsub).imp (fun h => ne_of_lt h))
  set P := (poolOf s).toFinset with hPdef
  have hPc : P.card = 800 := by rw [hPdef, List.toFinset_card_of_nodup hnd, hlen]
  have hPm : ∀ p ∈ P, p.Prime ∧ 19 * B ≤ 4 * p ∧ 4 * p ≤ 21 * B ∧ p ≤ 21 * B / 4 := by
    intro p hp
    rw [hPdef, List.mem_toFinset] at hp
    obtain ⟨h1', h2'⟩ := hall p hp
    exact ⟨bigP_prime p (hsub.subset hp), h1', h2', by omega⟩
  set e := k - 16 with he
  set E := 2 ^ e with hE
  have hg : 2 ^ k = 65536 * E := by rw [hE, show (65536 : ℕ) = 2 ^ 16 by norm_num, ← pow_add]; congr 1; omega
  have hE8 : 8 ∣ E := by rw [hE, show e = 3 + (e - 3) by omega, pow_add]; exact dvd_mul_right _ _
  have hE64 : 64 ≤ E ^ 2 := by
    have : 8 ≤ E := Nat.le_of_dvd (by positivity) hE8
    nlinarith
  rw [hg]
  have hX : 65536 ^ 3 * E ^ 3 = (65536 * E) ^ 3 := by ring
  have hE1 : 1 ≤ E := Nat.one_le_two_pow
  have hBE : 5 * (B * E) ≤ (B * E) ^ 3 := by
    have hb : 8 ≤ B := Nat.le_of_dvd hB0 hB
    have hX8 : 8 ≤ B * E := le_trans hb (Nat.le_mul_of_pos_right B hE1)
    generalize B * E = X at hX8 ⊢
    have : 64 ≤ X ^ 2 := by nlinarith
    have : X ^ 3 = X * X ^ 2 := by ring
    nlinarith
  have hlo : 189 * (B * E) ^ 3 ≤ a * (65536 * E) ^ 3 := by
    rw [← hX, mul_pow]; nlinarith [pow_pos (show 0 < E by omega) 3]
  have hhi3 : (a + 1) * (65536 * E) ^ 3 ≤ 206 * (B * E) ^ 3 := by
    rw [← hX, mul_pow]; nlinarith [pow_pos (show 0 < E by omega) 3]
  have hg3 : 1 ≤ (65536 * E) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hlen' : (a + 1) * (65536 * E) ^ 3 - 1 + 1 - a * (65536 * E) ^ 3 = (65536 * E) ^ 3 := by
    rw [Nat.add_mul, one_mul]; omega
  have hM : (65536 * E) ^ 3 / (8 * E) = 35184372088832 * E ^ 2 := by
    rw [show (65536 * E) ^ 3 = (8 * E) * (35184372088832 * E ^ 2) by ring, Nat.mul_div_cancel_left _ (by omega)]
  have hMb : 2 ^ 51 ≤ 35184372088832 * E ^ 2 := by nlinarith
  have hBsmall : B < 2 ^ 18 := by
    by_contra hc; push_neg at hc
    have : (2 ^ 18) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hc 3
    have : a * 65536 ^ 3 < 400 * 65536 ^ 3 := by
      have : 0 < 65536 ^ 3 := by positivity
      nlinarith
    norm_num at *; omega
  have hUM : 21 * B / 4 ≤ 35184372088832 * E ^ 2 := by omega
  have h := pool99 B E e (a * (65536 * E) ^ 3) ((a + 1) * (65536 * E) ^ 3 - 1) (21 * B / 4) P hB hB0 hE hE8 hlo
    (by omega) (by omega) hPm (by omega) (by rw [hlen', hM]; exact hUM) (by rw [hlen', hM, hPc]; exact hnum _ hMb)
  rw [hlen'] at h; exact h


lemma num_generic (L U c0 c1 c2 : ℕ) (hU : U ≤ 2251799813685248)
    (hid : ∀ x : ℤ, 100 * (800 * (L : ℤ) * (2251799813685248 - U + x)) ^ 2 -
      99 * (((2251799813685248 + x) * (800 * L) * (U + 799 * L) + (U : ℤ) ^ 2 * (800 * L + 800 * 799 * (L : ℤ) ^ 2)) *
        (2251799813685248 + x + 1)) = c2 * x ^ 2 + c1 * x + c0) :
    ∀ M, 2 ^ 51 ≤ M → 99 * ((M * (800 * L) * (U + 799 * L) + U ^ 2 * (800 * L + 800 * 799 * L ^ 2)) * (M + 1)) ≤
      100 * (800 * L * (M - U)) ^ 2 := by
  intro M hM
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h := hid x
  have hnn : (0 : ℤ) ≤ c2 * (x : ℤ) ^ 2 + c1 * x + c0 := by positivity
  zify [show U ≤ 2 ^ 51 + x by norm_num; omega]
  rw [show ((2 : ℤ) ^ 51) = 2251799813685248 by norm_num] at *
  push_cast
  nlinarith [h, hnn]

end Tetrahedral

#print axioms Tetrahedral.slice99
