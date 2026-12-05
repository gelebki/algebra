import Proofs.Tetrahedral

/-!
# 2-adic roots of `tet w ≡ n (mod 2^K)`

`tet w = (w+1).choose 3 = (w³ − w)/6`.

* `odd_root`  : for `4 ∣ n` and every `K ≥ 2` there is `w ≡ r (mod 4)` (`r = 1` or `3`) with
  `2^K ∣ tet w − n`.
* `even_root` : for every `n` and `K` there is an even `w` with `2^K ∣ tet w − n`.

Both by Hensel lifting: for odd `w`, `tet (w + 2^k) − tet w ≡ 2^k (mod 2^(k+1))` (`k ≥ 2`);
for even `w`, `tet (w + 2^(k+1)) − tet w ≡ 2^k (mod 2^(k+1))`.
-/

namespace Tetrahedral

lemma six_tet_shift (w d : ℕ) :
    6 * ((tet (w + d) : ℤ) - tet w) = (d : ℤ) * (3 * (w : ℤ) ^ 2 - 1 + 3 * w * d + (d : ℤ) ^ 2) := by
  have h1 := six_mul_tet_int (w + d)
  have h2 := six_mul_tet_int w
  push_cast at h1
  linear_combination h1 - h2

lemma pow_dvd_of_three_mul (k : ℕ) (x : ℤ) (h : (2 : ℤ) ^ k ∣ 3 * x) : (2 : ℤ) ^ k ∣ x := by
  have hc : IsCoprime ((2 : ℤ) ^ k) 3 := by
    apply IsCoprime.pow_left
    exact ⟨-1, 1, by norm_num⟩
  exact hc.dvd_of_dvd_mul_left h

/-- Odd lifting step. -/
lemma odd_lift (n : ℤ) (k : ℕ) (hk : 2 ≤ k) (w : ℕ) (hw : w % 2 = 1)
    (h : (2 : ℤ) ^ k ∣ (tet w : ℤ) - n) :
    (2 : ℤ) ^ (k + 1) ∣ (tet w : ℤ) - n ∨ (2 : ℤ) ^ (k + 1) ∣ (tet (w + 2 ^ k) : ℤ) - n := by
  obtain ⟨a, ha⟩ := h
  rcases Int.even_or_odd a with ⟨a', ha'⟩ | ⟨a', ha'⟩
  · left; exact ⟨a', by rw [ha, ha', pow_succ]; ring⟩
  · right
    obtain ⟨t, ht⟩ : ∃ t, w = 2 * t + 1 := ⟨w / 2, by omega⟩
    obtain ⟨D, hD⟩ : ∃ D, k = D + 2 := ⟨k - 2, by omega⟩
    have hs := six_tet_shift w (2 ^ k)
    -- 6Δ = 2^(k+1) c with c odd
    set c : ℤ := 6 * (t : ℤ) ^ 2 + 6 * t + 1 + 2 * 2 ^ D * (3 * (2 * t + 1) + 4 * 2 ^ D) with hc
    have key : (3 : ℤ) * ((tet (w + 2 ^ k) : ℤ) - n) = 2 ^ k * (3 * (2 * a' + 1) + c) := by
      have h6 : 6 * ((tet (w + 2 ^ k) : ℤ) - tet w) = 2 ^ k * (2 * c) := by
        rw [hs, hc, ht, hD]; push_cast; ring
      have h3 : 3 * ((tet (w + 2 ^ k) : ℤ) - tet w) = 2 ^ k * c := by linarith
      have : (3 : ℤ) * ((tet (w + 2 ^ k) : ℤ) - n)
          = 3 * ((tet (w + 2 ^ k) : ℤ) - tet w) + 3 * ((tet w : ℤ) - n) := by ring
      rw [this, h3, ha, ha']; ring
    apply pow_dvd_of_three_mul
    rw [key]
    refine ⟨3 * a' + 2 + 3 * (t : ℤ) ^ 2 + 3 * t + 2 ^ D * (3 * (2 * t + 1) + 4 * 2 ^ D), ?_⟩
    rw [hc, pow_succ]; ring

/-- Odd roots: for `4 ∣ n`, `r ∈ {1, 3}`, every `K ≥ 2`. -/
theorem odd_root (n : ℤ) (h4 : (4 : ℤ) ∣ n) (r : ℕ) (hr : r = 1 ∨ r = 3) :
    ∀ K : ℕ, 2 ≤ K → ∃ w : ℕ, w % 4 = r ∧ (2 : ℤ) ^ K ∣ (tet w : ℤ) - n := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    refine ⟨r, by omega, ?_⟩
    have t1 : tet 1 = 0 := by decide
    have t3 : tet 3 = 4 := by decide
    rcases hr with rfl | rfl
    · rw [t1]; simpa using (dvd_neg.mpr h4)
    · rw [t3]; push_cast; exact dvd_sub (by norm_num) h4
  | succ K hK ih =>
    obtain ⟨w, hw4, hw⟩ := ih
    rcases odd_lift n K hK w (by omega) hw with h | h
    · exact ⟨w, hw4, h⟩
    · refine ⟨w + 2 ^ K, ?_, h⟩
      obtain ⟨D, rfl⟩ : ∃ D, K = D + 2 := ⟨K - 2, by omega⟩
      rw [pow_add]; omega

/-- Even lifting step. -/
lemma even_lift (n : ℤ) (k : ℕ) (w : ℕ) (hw : w % 2 = 0)
    (h : (2 : ℤ) ^ k ∣ (tet w : ℤ) - n) :
    (2 : ℤ) ^ (k + 1) ∣ (tet w : ℤ) - n ∨ (2 : ℤ) ^ (k + 1) ∣ (tet (w + 2 ^ (k + 1)) : ℤ) - n := by
  obtain ⟨a, ha⟩ := h
  rcases Int.even_or_odd a with ⟨a', ha'⟩ | ⟨a', ha'⟩
  · left; exact ⟨a', by rw [ha, ha', pow_succ]; ring⟩
  · right
    obtain ⟨t, ht⟩ : ∃ t, w = 2 * t := ⟨w / 2, by omega⟩
    have hs := six_tet_shift w (2 ^ (k + 1))
    -- 3w² − 1 + 3wd + d² = 2c' − 1 with c' = 6t² + 3·2t·2^k + 2·4^k ... odd overall
    set c : ℤ := 12 * (t : ℤ) ^ 2 - 1 + 3 * (2 * t) * 2 ^ (k + 1) + (2 ^ (k + 1)) ^ 2 with hc
    have key : (3 : ℤ) * ((tet (w + 2 ^ (k + 1)) : ℤ) - n) = 2 ^ k * (3 * (2 * a' + 1) + c) := by
      have h6 : 6 * ((tet (w + 2 ^ (k + 1)) : ℤ) - tet w) = 2 ^ k * (2 * c) := by
        rw [hs, hc, ht]; push_cast; ring
      have h3 : 3 * ((tet (w + 2 ^ (k + 1)) : ℤ) - tet w) = 2 ^ k * c := by linarith
      have : (3 : ℤ) * ((tet (w + 2 ^ (k + 1)) : ℤ) - n)
          = 3 * ((tet (w + 2 ^ (k + 1)) : ℤ) - tet w) + 3 * ((tet w : ℤ) - n) := by ring
      rw [this, h3, ha, ha']; ring
    apply pow_dvd_of_three_mul
    rw [key]
    refine ⟨3 * a' + 1 + 6 * (t : ℤ) ^ 2 + 3 * (2 * t) * 2 ^ k + 2 * (2 ^ k) ^ 2, ?_⟩
    rw [hc, pow_succ]; ring

theorem even_root (n : ℤ) : ∀ K : ℕ, ∃ w : ℕ, w % 2 = 0 ∧ (2 : ℤ) ^ K ∣ (tet w : ℤ) - n := by
  intro K
  induction K with
  | zero => exact ⟨0, rfl, by simp⟩
  | succ K ih =>
    obtain ⟨w, hw2, hw⟩ := ih
    rcases even_lift n K w hw2 hw with h | h
    · exact ⟨w, hw2, h⟩
    · refine ⟨w + 2 ^ (K + 1), ?_, h⟩
      rw [pow_succ]; omega

end Tetrahedral

namespace Tetrahedral

lemma tet_congr_even (w ω b : ℕ) (h : (2 : ℤ) ^ (b + 1) ∣ (w : ℤ) - ω) :
    (2 : ℤ) ^ b ∣ (tet w : ℤ) - tet ω := by
  obtain ⟨t, ht⟩ := h
  have h1 := six_mul_tet_int w
  have h2 := six_mul_tet_int ω
  apply pow_dvd_of_three_mul
  refine ⟨t * ((w : ℤ) ^ 2 + w * ω + (ω : ℤ) ^ 2 - 1), ?_⟩
  have : 6 * ((tet w : ℤ) - tet ω) = ((w : ℤ) - ω) * ((w : ℤ) ^ 2 + w * ω + (ω : ℤ) ^ 2 - 1) := by
    linear_combination h1 - h2
  rw [ht, pow_succ] at this
  linarith

lemma tet_congr_odd (w ω b : ℕ) (hw : w % 2 = 1) (ho : ω % 2 = 1)
    (h : (2 : ℤ) ^ b ∣ (w : ℤ) - ω) : (2 : ℤ) ^ b ∣ (tet w : ℤ) - tet ω := by
  obtain ⟨t, ht⟩ := h
  have h1 := six_mul_tet_int w
  have h2 := six_mul_tet_int ω
  obtain ⟨u, hu⟩ : ∃ u, w = 2 * u + 1 := ⟨w / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, ω = 2 * v + 1 := ⟨ω / 2, by omega⟩
  apply pow_dvd_of_three_mul
  refine ⟨t * (2 * (u : ℤ) ^ 2 + 2 * u + 2 * u * v + u + v + 2 * (v : ℤ) ^ 2 + 2 * v + 1), ?_⟩
  have : 6 * ((tet w : ℤ) - tet ω) = ((w : ℤ) - ω) * ((w : ℤ) ^ 2 + w * ω + (ω : ℤ) ^ 2 - 1) := by
    linear_combination h1 - h2
  rw [ht] at this
  have e : ((w : ℤ) ^ 2 + w * ω + (ω : ℤ) ^ 2 - 1)
      = 2 * (2 * (u : ℤ) ^ 2 + 2 * u + 2 * u * v + u + v + 2 * (v : ℤ) ^ 2 + 2 * v + 1) := by
    rw [hu, hv]; push_cast; ring
  rw [e] at this
  linarith

end Tetrahedral

namespace Tetrahedral

/-- `tet w mod 3^r` depends only on `w mod 3^(r+1)`. -/
lemma tet_congr_three (w ω r : ℕ) (h : (3 : ℤ) ^ (r + 1) ∣ (w : ℤ) - ω) :
    (3 : ℤ) ^ r ∣ (tet w : ℤ) - tet ω := by
  obtain ⟨t, ht⟩ := h
  have h1 := six_mul_tet_int w
  have h2 := six_mul_tet_int ω
  have e : 6 * ((tet w : ℤ) - tet ω) = ((w : ℤ) - ω) * ((w : ℤ) ^ 2 + w * ω + (ω : ℤ) ^ 2 - 1) := by
    linear_combination h1 - h2
  rw [ht, pow_succ] at e
  have e2 : 2 * ((tet w : ℤ) - tet ω) = 3 ^ r * (t * ((w : ℤ) ^ 2 + w * ω + (ω : ℤ) ^ 2 - 1)) := by
    linarith
  have hc : IsCoprime ((3 : ℤ) ^ r) 2 := by
    apply IsCoprime.pow_left; exact ⟨1, -1, by norm_num⟩
  exact hc.dvd_of_dvd_mul_left ⟨_, e2⟩

end Tetrahedral
