import Proofs.SingularIntegral

/-!
# Major arcs: bounds for the complete sums `S(q, a)`

`6q·S(q, a)` is exactly the Weyl sum `f(a/q)` over one full period `x ∈ [1, 6q]`, so Weyl's
inequality (milestone a) applies with `X = 6q` and `β = 0`:

  |S(q, a)|⁴ ≤ (12q+1)·[(24q+2)·6q + 4D·(36q + 1)·(36q + q·(1 + log q))] / (6q)⁴  ≪  D·log q / q,

where `D` bounds the number of divisors of every `n ≤ 36q²`. These are the bounds that make the
singular series converge.
-/

namespace Weyl

open Complex Finset

/-- One period of phases: `∑_{r<6q} e(aQ(r)/q) = f(a/q)` over `x ∈ [1, 6q]`. -/
lemma period_sum_eq (q : ℕ) (hq : 0 < q) (a : ℤ) :
    ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ)) = fQ ((a : ℝ) / q) (6 * q) := by
  set M := 6 * q
  have hM : 0 < M := by omega
  have hf : fQ ((a : ℝ) / q) M = ∑ k ∈ range M, e ((a : ℝ) / q * (Q ((k + 1 : ℕ) : ℤ) : ℝ)) := by
    rw [fQ, show I M = Icc (1 : ℤ) M from rfl, Icc_eq_image,
      sum_image (fun a _ b _ h => by simpa using h)]
    have : ((M : ℤ) + 1 - 1).toNat = M := by omega
    rw [this]
    exact sum_congr rfl fun k _ => by push_cast; ring_nf
  rw [hf]
  obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [hm, sum_range_succ', sum_range_succ]
  congr 1
  -- the term at 0 equals the term at M, by periodicity
  have h0 := e_period q hq a ((m + 1 : ℕ) : ℤ)
  have : ((m + 1 : ℕ) : ℤ) % (6 * (q : ℤ)) = 0 := by
    have : ((m + 1 : ℕ) : ℤ) = 6 * (q : ℤ) := by rw [← hm]; simp [M]
    rw [this, Int.emod_self]
  rw [this] at h0
  rw [h0]; simp

/-- **Complete sums.** For `gcd(a, q) = 1`:
`|S(q, a)|⁴ ≤ Weyl(X = 6q) / (6q)⁴`, where `D` bounds the divisors of each `n ≤ 36q²`. -/
theorem Scomp_bound (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) (D : ℝ)
    (hD0 : 0 ≤ D) (hD : ∀ n ∈ range ((6 * q) ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    ‖Scomp q a‖ ^ 4 ≤ (2 * (6 * q : ℕ) + 1) * ((4 * (6 * q : ℕ) + 2) * (6 * q : ℕ) +
      4 * D * ((((6 * q : ℕ) : ℝ) ^ 2 / q + 1) * (6 * (6 * q : ℕ) + q * (1 + Real.log q)))) /
        ((6 * q : ℕ) : ℝ) ^ 4 := by
  have hw := weyl_inequality ((a : ℝ) / q) (6 * q) q a hq hcop (by simp) D hD0 hD
  rw [f_eq_fQ, ← period_sum_eq q hq a] at hw
  have hM : (0 : ℝ) < ((6 * q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 6 * q by omega)
  have hS : (Scomp q a) = (1 / (((6 * q : ℕ) : ℝ) : ℂ)) *
      ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ)) := by
    rw [Scomp]; push_cast; ring
  rw [hS, norm_mul, mul_pow, le_div_iff₀ (by positivity)]
  have hn : ‖(1 / (((6 * q : ℕ) : ℝ) : ℂ))‖ = 1 / ((6 * q : ℕ) : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  rw [hn]
  have : (1 / ((6 * q : ℕ) : ℝ)) ^ 4 * ‖∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ))‖ ^ 4 *
      ((6 * q : ℕ) : ℝ) ^ 4 = ‖∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ))‖ ^ 4 := by
    field_simp
  rw [this]
  exact hw

end Weyl

#print axioms Weyl.Scomp_bound
