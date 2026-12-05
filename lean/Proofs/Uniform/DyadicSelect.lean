import Proofs.Uniform.SixScales

/-!
# The dyadic selector `k = 2t`

`3·tet(2x) = 4x³ − x`, so `3(tet(2x) − tet(2y)) = (x − y)(4(x² + xy + y²) − 1)` with an odd second
factor: `t ↦ tet(2t)` permutes residues modulo `g = 2^i`. For `t < g`, `3·tet(2t) < 4g³`.
All even indices with `tet(k) ≡ n (mod g)` are `k_j = 2(t + jg)`, and the quotients
`s_j = (n − tet k_j)/g` satisfy `3(s₀ − s_j) = 12jt² + 12j²gt + 4j³g² − j`, so `s_j ≡ s₀ − j (mod 2)`.
Odd indices have `4 ∣ tet k`; hence for `4 ∤ n` and `4 ∣ g` the even progression exhausts the
indices with `g ∣ n − tet k`.
-/

namespace Tetrahedral

open Simplex

lemma tet_two_mul (x : ℕ) : 3 * (tet (2 * x) : ℤ) = 4 * (x : ℤ) ^ 3 - x := by
  have h := six_mul_tet_int (2 * x)
  push_cast at h
  linarith

lemma tet_two_sub (x y : ℕ) :
    3 * ((tet (2 * x) : ℤ) - tet (2 * y)) = ((x : ℤ) - y) * (4 * ((x : ℤ) ^ 2 + x * y + (y : ℤ) ^ 2) - 1) := by
  rw [mul_sub, tet_two_mul, tet_two_mul]; ring

lemma isCoprime_two_pow (i : ℕ) (q : ℤ) : IsCoprime ((2 : ℤ) ^ i) (4 * q - 1) := by
  apply IsCoprime.pow_left
  exact ⟨2 * q, -1, by ring⟩

/-- `tet(2x) ≡ tet(2y) (mod 2^i)` forces `x ≡ y (mod 2^i)`. -/
theorem tet_two_mod_inj (i x y : ℕ) (h : tet (2 * x) % 2 ^ i = tet (2 * y) % 2 ^ i) :
    x % 2 ^ i = y % 2 ^ i := by
  have hm : Nat.ModEq (2 ^ i) (tet (2 * x)) (tet (2 * y)) := h
  have hd := Nat.modEq_iff_dvd.mp hm
  have h3 : ((2 ^ i : ℕ) : ℤ) ∣ 3 * ((tet (2 * y) : ℤ) - tet (2 * x)) := dvd_mul_of_dvd_right hd 3
  rw [tet_two_sub] at h3
  have hc : IsCoprime (((2 ^ i : ℕ) : ℤ)) (4 * ((y : ℤ) ^ 2 + y * x + (x : ℤ) ^ 2) - 1) := by
    push_cast; exact isCoprime_two_pow i _
  have h2 := hc.dvd_of_dvd_mul_right h3
  have := (Nat.modEq_iff_dvd.mpr h2)
  exact this

/-- **Dyadic selector.** -/
theorem exists_tet_two_mod (i n : ℕ) : ∃ t, t < 2 ^ i ∧ tet (2 * t) % 2 ^ i = n % 2 ^ i := by
  have hD : 0 < 2 ^ i := by positivity
  let f : Fin (2 ^ i) → Fin (2 ^ i) := fun t => ⟨tet (2 * t.val) % 2 ^ i, Nat.mod_lt _ hD⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Fin.mk.injEq] at hxy
    have := tet_two_mod_inj i x.val y.val hxy
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at this)
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective hinj ⟨n % 2 ^ i, Nat.mod_lt _ hD⟩
  exact ⟨t.val, t.isLt, by simpa [f] using congrArg Fin.val ht⟩

theorem tet_two_lt (t g : ℕ) (ht : t < g) : 3 * tet (2 * t) < 4 * g ^ 3 := by
  have h := tet_two_mul t
  have h3 : t ^ 3 < g ^ 3 := Nat.pow_lt_pow_left ht (by norm_num)
  have h3' : (t : ℤ) ^ 3 < (g : ℤ) ^ 3 := by exact_mod_cast h3
  have : (3 * tet (2 * t) : ℤ) < 4 * (g : ℤ) ^ 3 := by
    have : (0 : ℤ) ≤ t := by positivity
    linarith
  exact_mod_cast this

/-- The shift between consecutive even indices of the same scale. -/
theorem tet_two_shift (t g j : ℕ) :
    3 * ((tet (2 * (t + j * g)) : ℤ) - tet (2 * t))
      = (j : ℤ) * g * (12 * (t : ℤ) ^ 2 + 12 * j * g * t + 4 * (j : ℤ) ^ 2 * (g : ℤ) ^ 2 - 1) := by
  rw [tet_two_sub]; push_cast; ring

/-- **Quotient relation.** If `n = tet(2t) + g·s₀ = tet(2(t+jg)) + g·s_j` then
`3(s₀ − s_j) = 12jt² + 12j²gt + 4j³g² − j`, and `s_j ≡ s₀ − j (mod 2)`. -/
theorem quotient_shift (n t g j : ℕ) (s0 sj : ℤ) (hg : 0 < g)
    (h0 : (n : ℤ) = tet (2 * t) + g * s0) (hj : (n : ℤ) = tet (2 * (t + j * g)) + g * sj) :
    3 * (s0 - sj) = 12 * (j : ℤ) * (t : ℤ) ^ 2 + 12 * (j : ℤ) ^ 2 * g * t + 4 * (j : ℤ) ^ 3 * (g : ℤ) ^ 2 - j
    ∧ (s0 - sj - j) % 2 = 0 := by
  have hs := tet_two_shift t g j
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have key : (g : ℤ) * (3 * (s0 - sj)) = (g : ℤ) * (12 * (j : ℤ) * (t : ℤ) ^ 2
      + 12 * (j : ℤ) ^ 2 * g * t + 4 * (j : ℤ) ^ 3 * (g : ℤ) ^ 2 - j) := by
    linear_combination -3 * h0 + 3 * hj + hs
  have e := mul_left_cancel₀ hg' key
  refine ⟨e, ?_⟩
  generalize hE : 6 * (j : ℤ) * (t : ℤ) ^ 2 + 6 * (j : ℤ) ^ 2 * g * t + 2 * (j : ℤ) ^ 3 * (g : ℤ) ^ 2 = E
  have e2 : 3 * (s0 - sj) = 2 * E - j := by rw [← hE]; linear_combination e
  omega

/-- Odd indices: `4 ∣ tet (2m+1)`. -/
lemma four_dvd_tet_odd (m : ℕ) : 4 ∣ tet (2 * m + 1) := by
  have h := six_mul_tet (2 * m + 1)
  obtain ⟨w, hw⟩ := Nat.even_mul_succ_self m
  have e : 6 * tet (2 * m + 1) = 8 * ((2 * m + 1) * w) := by
    rw [h, show 2 * m + 1 - 1 = 2 * m by omega]
    have : (2 * m + 1 + 1) * (2 * m + 1) * (2 * m) = 4 * (2 * m + 1) * (m * (m + 1)) := by ring
    rw [this, hw]; ring
  generalize (2 * m + 1) * w = P at e
  omega

/-- **Even progression exhausts the roots when `4 ∤ n`.** For `i ≥ 2`, if `tet k ≡ n (mod 2^i)` and
`tet(2t) ≡ n`, then `k = 2x` with `x ≡ t (mod 2^i)`, i.e. `k = 2(t' + j·2^i)` with `t' = t mod 2^i`. -/
theorem even_roots_of_not_four_dvd (i n k t : ℕ) (hi : 2 ≤ i) (hn : n % 4 ≠ 0)
    (ht : tet (2 * t) % 2 ^ i = n % 2 ^ i) (hk : tet k % 2 ^ i = n % 2 ^ i) :
    ∃ x, k = 2 * x ∧ x % 2 ^ i = t % 2 ^ i := by
  have h4 : 4 ∣ 2 ^ i := by
    obtain ⟨c, rfl⟩ : ∃ c, i = c + 2 := ⟨i - 2, by omega⟩
    exact ⟨2 ^ c, by rw [pow_add]; ring⟩
  rcases Nat.even_or_odd k with ⟨x, hx⟩ | ⟨m, hm⟩
  · refine ⟨x, by omega, ?_⟩
    have : tet (2 * x) % 2 ^ i = tet (2 * t) % 2 ^ i := by
      rw [show 2 * x = k by omega, hk, ht]
    exact tet_two_mod_inj i x t this
  · exfalso
    have hk4 : tet k % 4 = n % 4 := by
      rw [← Nat.mod_mod_of_dvd (tet k) h4, hk, Nat.mod_mod_of_dvd n h4]
    have := four_dvd_tet_odd m
    rw [show 2 * m + 1 = k by omega] at this
    omega

end Tetrahedral
