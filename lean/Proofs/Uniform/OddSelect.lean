import Proofs.Uniform.DyadicSelect

/-!
# Odd seventh indices for `4 ∣ n`

`3·tet(4u+1) = 4(8u³ + 6u² + u)` and `3·tet(4u+3) = 4(8w³ − 6w² + w)` with `w = u + 1`.
`3(f(u) − f(w)) = (u − w)·(8(u² + uw + w²) ± 6(u + w) + 1)` with an odd second factor, so both
`u ↦ tet(4u+1)/4` and `u ↦ tet(4u+3)/4` permute residues modulo `2^i`: for every `v` there is
`u < 2^i` with `tet(4u+1) ≡ 4v` and one with `tet(4u+3) ≡ 4v (mod 2^(i+2))`.
-/

namespace Tetrahedral

lemma tet_four_plus (u : ℕ) : 3 * (tet (4 * u + 1) : ℤ) = 4 * (8 * (u : ℤ) ^ 3 + 6 * (u : ℤ) ^ 2 + u) := by
  have h := six_mul_tet_int (4 * u + 1); push_cast at h; linarith

lemma tet_four_minus (u : ℕ) :
    3 * (tet (4 * u + 3) : ℤ) = 4 * (8 * ((u : ℤ) + 1) ^ 3 - 6 * ((u : ℤ) + 1) ^ 2 + ((u : ℤ) + 1)) := by
  have h := six_mul_tet_int (4 * u + 3); push_cast at h; linarith

lemma isCoprime_two_pow_odd (i : ℕ) (q : ℤ) : IsCoprime ((2 : ℤ) ^ i) (2 * q + 1) :=
  IsCoprime.pow_left ⟨-q, 1, by ring⟩

lemma four_dvd_tet_4 (u : ℕ) (s : ℕ) (hs : s = 1 ∨ s = 3) : 4 ∣ tet (4 * u + s) := by
  rcases hs with rfl | rfl
  · have := four_dvd_tet_odd (2 * u); rwa [show 2 * (2 * u) + 1 = 4 * u + 1 by ring] at this
  · have := four_dvd_tet_odd (2 * u + 1); rwa [show 2 * (2 * u + 1) + 1 = 4 * u + 3 by ring] at this

/-- Injectivity of the plus branch modulo `2^i`. -/
theorem tet_plus_inj (i u w : ℕ) (h : (tet (4 * u + 1) / 4) % 2 ^ i = (tet (4 * w + 1) / 4) % 2 ^ i) :
    u % 2 ^ i = w % 2 ^ i := by
  obtain ⟨a, ha⟩ := four_dvd_tet_4 u 1 (Or.inl rfl)
  obtain ⟨b, hb⟩ := four_dvd_tet_4 w 1 (Or.inl rfl)
  rw [ha, hb, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at h
  have hd := (Nat.modEq_iff_dvd.mp (show Nat.ModEq (2 ^ i) a b from h))
  have e1 := tet_four_plus u; have e2 := tet_four_plus w
  rw [ha] at e1; rw [hb] at e2; push_cast at e1 e2
  have e1' : 3 * (a : ℤ) = 8 * (u : ℤ) ^ 3 + 6 * (u : ℤ) ^ 2 + u := by linarith
  have e2' : 3 * (b : ℤ) = 8 * (w : ℤ) ^ 3 + 6 * (w : ℤ) ^ 2 + w := by linarith
  have key : 3 * ((b : ℤ) - a) = ((w : ℤ) - u) * (2 * (4 * ((w : ℤ) ^ 2 + w * u + (u : ℤ) ^ 2) + 3 * (w + u)) + 1) := by
    linear_combination e2' - e1'
  have h3 : ((2 ^ i : ℕ) : ℤ) ∣ 3 * ((b : ℤ) - a) := dvd_mul_of_dvd_right hd 3
  rw [key] at h3
  have hc : IsCoprime (((2 ^ i : ℕ) : ℤ)) (2 * (4 * ((w : ℤ) ^ 2 + w * u + (u : ℤ) ^ 2) + 3 * (w + u)) + 1) := by
    push_cast; exact isCoprime_two_pow_odd i _
  have := hc.dvd_of_dvd_mul_right h3
  exact Nat.modEq_iff_dvd.mpr this

/-- Injectivity of the minus branch (`k = 4u + 3 = 4(u+1) − 1`) modulo `2^i`. -/
theorem tet_minus_inj (i u w : ℕ) (h : (tet (4 * u + 3) / 4) % 2 ^ i = (tet (4 * w + 3) / 4) % 2 ^ i) :
    u % 2 ^ i = w % 2 ^ i := by
  obtain ⟨a, ha⟩ := four_dvd_tet_4 u 3 (Or.inr rfl)
  obtain ⟨b, hb⟩ := four_dvd_tet_4 w 3 (Or.inr rfl)
  rw [ha, hb, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at h
  have hd := (Nat.modEq_iff_dvd.mp (show Nat.ModEq (2 ^ i) a b from h))
  have e1 := tet_four_minus u; have e2 := tet_four_minus w
  rw [ha] at e1; rw [hb] at e2; push_cast at e1 e2
  have e1' : 3 * (a : ℤ) = 8 * ((u : ℤ) + 1) ^ 3 - 6 * ((u : ℤ) + 1) ^ 2 + ((u : ℤ) + 1) := by linarith
  have e2' : 3 * (b : ℤ) = 8 * ((w : ℤ) + 1) ^ 3 - 6 * ((w : ℤ) + 1) ^ 2 + ((w : ℤ) + 1) := by linarith
  have key : 3 * ((b : ℤ) - a) = ((w : ℤ) - u) *
      (2 * (4 * (((w : ℤ) + 1) ^ 2 + (w + 1) * (u + 1) + ((u : ℤ) + 1) ^ 2) - 3 * ((w + 1) + (u + 1))) + 1) := by
    linear_combination e2' - e1'
  have h3 : ((2 ^ i : ℕ) : ℤ) ∣ 3 * ((b : ℤ) - a) := dvd_mul_of_dvd_right hd 3
  rw [key] at h3
  have hc : IsCoprime (((2 ^ i : ℕ) : ℤ))
      (2 * (4 * (((w : ℤ) + 1) ^ 2 + (w + 1) * (u + 1) + ((u : ℤ) + 1) ^ 2) - 3 * ((w + 1) + (u + 1))) + 1) := by
    push_cast; exact isCoprime_two_pow_odd i _
  exact Nat.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_right h3)

/-- **Odd selectors.** For `4 ∣ n` both odd branches have a root: `∃ u < 2^i` with
`tet(4u+s) ≡ n (mod 2^(i+2))`, for `s = 1` and for `s = 3`. -/
theorem exists_tet_odd_mod (i n : ℕ) (hn : 4 ∣ n) (s : ℕ) (hs : s = 1 ∨ s = 3) :
    ∃ u, u < 2 ^ i ∧ tet (4 * u + s) % 2 ^ (i + 2) = n % 2 ^ (i + 2) := by
  have hD : 0 < 2 ^ i := by positivity
  let f : Fin (2 ^ i) → Fin (2 ^ i) := fun u => ⟨(tet (4 * u.val + s) / 4) % 2 ^ i, Nat.mod_lt _ hD⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Fin.mk.injEq] at hxy
    have := (by rcases hs with rfl | rfl
                · exact tet_plus_inj i x.val y.val hxy
                · exact tet_minus_inj i x.val y.val hxy : x.val % 2 ^ i = y.val % 2 ^ i)
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at this)
  obtain ⟨v, rfl⟩ := hn
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective hinj ⟨v % 2 ^ i, Nat.mod_lt _ hD⟩
  refine ⟨u.val, u.isLt, ?_⟩
  have hu' : (tet (4 * u.val + s) / 4) % 2 ^ i = v % 2 ^ i := by simpa [f] using congrArg Fin.val hu
  obtain ⟨a, ha⟩ := four_dvd_tet_4 u.val s hs
  rw [ha, Nat.mul_div_cancel_left _ (by norm_num)] at hu'
  rw [ha, pow_add, show 2 ^ 2 = 4 by norm_num, mul_comm (2 ^ i) 4, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hu']

end Tetrahedral
