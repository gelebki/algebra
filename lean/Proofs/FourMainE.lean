import Proofs.FourError
import Proofs.FourSingular

/-!
# Bridge: `FourMain` in terms of `Fmix`/`Ew4` of `Proofs.FourError`
-/

namespace Weyl

lemma F4m_eq_F4 (a₁ a₂ : ℤ) (R : ℕ) (α : ℝ) : F4m a₁ a₂ R α = Fmix a₁ a₂ R α := rfl

lemma Ew4m_eq_Ew4 (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) :
    Ew4m a₁ a₂ R N Λ₀ L n = Ew4 a₁ a₂ R N Λ₀ L n := rfl

/-- **Decomposition** with the error term `Ew4` of `Proofs.FourError`. -/
theorem r4_eq_Ew4 (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) (ha : 1 ≤ a₁)
    (hN : 2 * a₂ ^ 3 + 2 * (R : ℤ) ^ 3 < N) (hn : n < N) :
    (r4 a₁ a₂ R n : ℂ) = Rw4 a₁ a₂ R N Λ₀ L n + Ew4 a₁ a₂ R N Λ₀ L n :=
  r4_eq a₁ a₂ R N Λ₀ L n ha hN hn

end Weyl

#print axioms Weyl.r4_eq_Ew4
