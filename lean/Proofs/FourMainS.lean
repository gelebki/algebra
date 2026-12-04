import Proofs.LocalDensity4
import Proofs.FourSingular

/-!
# Bridge: `FourMain` in terms of `SS4` of `Proofs.LocalDensity4`
-/

namespace Weyl

lemma SS4m_eq_SS4 (P n : ℕ) : SS4m P n = SS4 P n := rfl

/-- **Main term** with the singular series `SS4` of `Proofs.LocalDensity4`. -/
theorem Rw4_main_SS4 (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) (hN : 0 < N) (hL : 0 < L) (ha : 1 ≤ a₁)
    (h12 : a₁ ≤ a₂ + 1) (hdiv : ∀ q, 1 ≤ q → q ≤ Λ₀ → q ∣ N)
    (hLA : (12 * Λ₀ * L : ℝ) * (a₂ : ℝ) ^ 2 ≤ N) (hLB : (12 * Λ₀ * L : ℝ) * (R : ℝ) ^ 2 ≤ N) :
    ‖Rw4 a₁ a₂ R N Λ₀ L n - SS4 Λ₀ n * J4w a₁ a₂ R N L n‖ ≤
      (Fr Λ₀).card * (2 * (L : ℝ) / N) *
        (2 * ((a₂ - a₁ + 1 : ℤ) : ℝ) * R * (((a₂ - a₁ + 1 : ℤ) : ℝ) + R) * Eapx Λ₀) :=
  Rw4_main_explicit a₁ a₂ R N Λ₀ L n hN hL ha h12 hdiv hLA hLB

end Weyl

#print axioms Weyl.Rw4_main_SS4
