import Proofs.Uniform.SixScales

/-!
# Three admissible seventh indices at every `{2,3}`-smooth scale

`F_b(t) = Q(6t + 2b)`, `b = 0,1,2`: `F_b(x) − F_b(y) = (x − y)(6q − 1)` with
`q = 6(x² + xy + y²) + 6b(x + y) + 2b²`, prime to `2` and `3`; so each `F_b` permutes residues modulo `D = 2^i 3^j`
and every `n` has three even indices `6t_b + 2b < 6D` with `Q(6t_b + 2b) ≡ n (mod D)`.
-/

namespace Tetrahedral

lemma tet_F_sub (b x y : ℕ) :
    (tet (6 * x + 2 * b) : ℤ) - tet (6 * y + 2 * b) = ((x : ℤ) - y) *
      (6 * (6 * ((x : ℤ) ^ 2 + x * y + (y : ℤ) ^ 2) + 6 * b * (x + y) + 2 * (b : ℤ) ^ 2) - 1) := by
  have hx := six_mul_tet_int (6 * x + 2 * b)
  have hy := six_mul_tet_int (6 * y + 2 * b)
  push_cast at hx hy
  nlinarith [hx, hy]

lemma isCoprime_smooth6 (i j : ℕ) (q : ℤ) : IsCoprime ((2 : ℤ) ^ i * 3 ^ j) (6 * q - 1) := by
  apply IsCoprime.symm
  apply IsCoprime.mul_right
  · apply IsCoprime.pow_right; exact ⟨-1, 3 * q, by ring⟩
  · apply IsCoprime.pow_right; exact ⟨-1, 2 * q, by ring⟩

theorem exists_F_mod (i j b n : ℕ) :
    ∃ t, t < 2 ^ i * 3 ^ j ∧ tet (6 * t + 2 * b) % (2 ^ i * 3 ^ j) = n % (2 ^ i * 3 ^ j) := by
  set D := 2 ^ i * 3 ^ j with hD
  have hD0 : 0 < D := by positivity
  have hcopD : ∀ q : ℤ, IsCoprime (D : ℤ) (6 * q - 1) := fun q => by rw [hD]; push_cast; exact isCoprime_smooth6 i j q
  let f : Fin D → Fin D := fun t => ⟨tet (6 * t.val + 2 * b) % D, Nat.mod_lt _ hD0⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Fin.mk.injEq] at hxy
    have hm : Nat.ModEq D (tet (6 * x.val + 2 * b)) (tet (6 * y.val + 2 * b)) := hxy
    have hdvd := Nat.modEq_iff_dvd.mp hm
    have e := tet_F_sub b y.val x.val
    rw [e] at hdvd
    have h2 := (hcopD (6 * ((y.val : ℤ) ^ 2 + y.val * x.val + (x.val : ℤ) ^ 2) +
      6 * b * (y.val + x.val) + 2 * (b : ℤ) ^ 2)).dvd_of_dvd_mul_right hdvd
    have hx := x.isLt; have hy := y.isLt
    have h0 : (y.val : ℤ) - x.val = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      rw [abs_lt]; constructor <;> omega
    exact Fin.ext (by omega)
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective hinj ⟨n % D, Nat.mod_lt _ hD0⟩
  exact ⟨t.val, t.isLt, by simpa [f] using congrArg Fin.val ht⟩

end Tetrahedral

#print axioms Tetrahedral.exists_F_mod
