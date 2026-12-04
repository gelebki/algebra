import Proofs.LemmaS
import Proofs.Minor

/-!
# Weyl's inequality, β-aware form

If `|α − a/q| ≤ 1/(2qX²)` with `gcd(a, q) = 1`, then

  ‖f(α)‖⁴ ≤ (2X+1)·[(4X+2)X + 4D·(2(X² + q)(1 + log q) + (1 + log X²)·2X³/(q(1 + 2X³|β|)))].

Compared with `weyl_inequality`, the main term `X⁴/q` becomes `X⁴/(q(1 + X³|β|))`: Weyl sums are
also small when `q` is small but `α` is far (relative to `X⁻³`) from `a/q`. With Dirichlet's
theorem (`dirichlet_coprime`) every `α` has such an approximation with `q ≤ 2X²`.
-/

namespace Weyl

open Finset

/-- **Dirichlet's approximation theorem, reduced form.** -/
lemma dirichlet_coprime (α : ℝ) (K : ℕ) (hK : 0 < K) :
    ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ IsCoprime a (q : ℤ) ∧
      |α - a / q| ≤ 1 / (q * ((K : ℝ) + 1)) := by
  obtain ⟨p, k, hk0, hkK, hpk⟩ := Real.exists_int_int_abs_mul_sub_le α hK
  set g := GCDMonoid.gcd p k with hg
  have hk0' : k ≠ 0 := hk0.ne'
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hk0'
  have hgp : g ∣ p := GCDMonoid.gcd_dvd_left p k
  have hgk : g ∣ k := GCDMonoid.gcd_dvd_right p k
  have hgpos : 0 < g := by
    have : 0 ≤ g := by rw [hg, ← Int.coe_gcd]; positivity
    omega
  set a := p / g
  set q' := k / g
  have hpa : p = g * a := (Int.mul_ediv_cancel' hgp).symm
  have hkq : k = g * q' := (Int.mul_ediv_cancel' hgk).symm
  have hq'pos : 0 < q' := by
    rcases lt_trichotomy q' 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hkq; omega
    · exact h
  have hq'k : q' ≤ k := by nlinarith
  have hcop : IsCoprime a q' := isCoprime_div_gcd_div_gcd hk0'
  set q : ℕ := q'.toNat
  have hqq : (q : ℤ) = q' := Int.toNat_of_nonneg hq'pos.le
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hfrac : (a : ℝ) / q = (p : ℝ) / k := by
    rw [hpa, hkq]
    have : ((q : ℤ) : ℝ) = (q' : ℝ) := by rw [hqq]
    push_cast at this ⊢
    rw [this]
    have hg0r : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
    field_simp
  have hclose : |α - a / q| ≤ 1 / (k * (K + 1)) := by
    rw [hfrac, show α - (p : ℝ) / k = (k * α - p) / k by field_simp, abs_div, abs_of_pos hkr,
      div_le_iff₀ hkr]
    calc |(k : ℝ) * α - p| ≤ 1 / (K + 1) := hpk
      _ = 1 / (k * (K + 1)) * k := by field_simp
  have hqk : (q : ℝ) ≤ k := by
    rw [show ((q : ℕ) : ℝ) = ((q : ℤ) : ℝ) from rfl, hqq]; exact_mod_cast hq'k
  have hKr : (k : ℝ) ≤ K := by exact_mod_cast hkK
  refine ⟨a, q, by omega, ?_, by rw [hqq]; exact hcop, ?_⟩
  · have : (q : ℝ) ≤ K := le_trans hqk hKr
    exact_mod_cast this
  · calc |α - a / q| ≤ 1 / (k * (K + 1)) := hclose
      _ ≤ 1 / (q * ((K : ℝ) + 1)) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul_of_nonneg_right hqk (by positivity)

lemma sum_range_succ_eq_Icc (g : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ range M, g (n + 1) = ∑ m ∈ Icc 1 M, g m := by
  refine sum_nbij' (fun n => n + 1) (fun m => m - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [mem_range, mem_Icc, coe_range, Set.mem_Iio] at hn ⊢; omega
  · intro m hm; simp only [mem_range, mem_Icc, coe_Icc, Set.mem_Icc, coe_range, Set.mem_Iio] at hm ⊢
    omega
  · intro n _; simp
  · intro m hm
    have : m ∈ Icc 1 M := hm
    rw [mem_Icc] at this; show m - 1 + 1 = m; omega
  · intro n _; rfl

/-- **β-aware Weyl inequality.** -/
theorem weyl_beta (α : ℝ) (X q : ℕ) (a : ℤ) (hX : 1 ≤ X) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ)) (hβ : |α - a / q| ≤ 1 / (2 * q * (X ^ 2 : ℕ)))
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    ‖f α X‖ ^ 4 ≤ (2 * X + 1) * ((4 * X + 2) * X + 4 * D * (2 * ((X ^ 2 : ℕ) + q) *
      (1 + Real.log q) + (1 + Real.log (X ^ 2 : ℕ)) * (2 * X * (X ^ 2 : ℕ) /
        (q * (1 + 2 * X * (X ^ 2 : ℕ) * |α - a / q|))))) := by
  have h1 := weyl_diff α X
  have h2 := double_sum_le α X D hD
  have hM : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have h3 := lemmaS α a q (X ^ 2) hq hcop hM hβ X (Nat.cast_nonneg X)
  rw [← sum_range_succ_eq_Icc (fun m => F X (α * m))] at h3
  have hX0 : (0 : ℝ) ≤ 2 * X + 1 := by positivity
  calc ‖f α X‖ ^ 4 ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X,
        F X (α * h * k) := h1
    _ ≤ (2 * X + 1) * ((4 * X + 2) * X +
        4 * D * ∑ n ∈ range (X ^ 2), F X (α * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hX0
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hX0
        have : (0 : ℝ) ≤ 4 * D := by positivity
        have h3' : ∑ n ∈ range (X ^ 2), F X (α * ((n + 1 : ℕ) : ℝ)) ≤
            2 * ((X ^ 2 : ℕ) + q) * (1 + Real.log q) + (1 + Real.log (X ^ 2 : ℕ)) *
              (2 * X * (X ^ 2 : ℕ) / (q * (1 + 2 * X * (X ^ 2 : ℕ) * |α - a / q|))) := by
          convert h3 using 2
        nlinarith [mul_le_mul_of_nonneg_left h3' this]

end Weyl

#print axioms Weyl.weyl_beta
