import Proofs.SeriesMost

/-!
# Multiplicativity of the complete sums

For `gcd(6q₁, q₂) = 1`:  `S(q₁q₂, a₁q₂ + a₂q₁) = S(q₁, a₁)·S(q₂, a₂)`.

The phase `e(a₁Q(r)/q₁)` has period `6q₁` and, since `6` is invertible mod `q₂`, the phase
`e(a₂Q(r)/q₂)` has period `q₂`; the Chinese remainder theorem splits the sum over `r < 6q₁q₂`.
-/

namespace Weyl

open Complex Finset

/-- For `q` coprime to `6`, `Q(x) mod q` depends only on `x mod q`. -/
lemma Q_mod_q (q : ℕ) (hq : 0 < q) (h6 : Nat.Coprime 6 q) (x : ℤ) : (q : ℤ) ∣ Q x - Q (x % q) := by
  set r := x % (q : ℤ)
  have hx : (q : ℤ) ∣ x - r := Int.ModEq.dvd (Int.mod_modEq x q)
  have e := six_Q_sub x r
  have h1 : (q : ℤ) ∣ 6 * (Q x - Q r) := by rw [e]; exact dvd_mul_of_dvd_left hx _
  have hc : IsCoprime (q : ℤ) 6 := by
    have := Nat.isCoprime_iff_coprime.mpr h6.symm
    exact_mod_cast this
  exact hc.dvd_of_dvd_mul_left h1

lemma e_period_q (q : ℕ) (hq : 0 < q) (h6 : Nat.Coprime 6 q) (a x : ℤ) :
    e ((a : ℝ) / q * (Q x : ℝ)) = e ((a : ℝ) / q * (Q (x % q) : ℝ)) := by
  obtain ⟨m, hm⟩ := Q_mod_q q hq h6 x
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (a : ℝ) / q * (Q x : ℝ) = (a : ℝ) / q * (Q (x % q) : ℝ) + ((a * m : ℤ) : ℝ) := by
    have hm' : (Q x : ℝ) = Q (x % q) + q * m := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hm; push_cast at this; linarith
    rw [hm']; push_cast; field_simp
  rw [this, e_add, (e_eq_one_iff _).mpr ⟨a * m, rfl⟩, mul_one]

/-- Sums of an `M`-periodic function over `M·t` terms. -/
lemma periodic_sum (g : ℕ → ℂ) (M t : ℕ) (hg : ∀ r, g r = g (r % M)) :
    ∑ r ∈ range (M * t), g r = t * ∑ r ∈ range M, g r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have : ∑ r ∈ range M, g (M * t + r) = ∑ r ∈ range M, g r := by
      refine sum_congr rfl fun r hr => ?_
      rw [hg (M * t + r), hg r, Nat.mul_add_mod]
    rw [this]; push_cast; ring

/-- **CRT split.** For coprime `M₁, M₂` and periodic `g₁, g₂`:
`∑_{r < M₁M₂} g₁(r)g₂(r) = (∑_{r<M₁} g₁)(∑_{r<M₂} g₂)`. -/
lemma crt_sum (M₁ M₂ : ℕ) (h1 : 0 < M₁) (h2 : 0 < M₂) (hco : Nat.Coprime M₁ M₂) (g₁ g₂ : ℕ → ℂ)
    (hg₁ : ∀ r, g₁ r = g₁ (r % M₁)) (hg₂ : ∀ r, g₂ r = g₂ (r % M₂)) :
    ∑ r ∈ range (M₁ * M₂), g₁ r * g₂ r = (∑ r ∈ range M₁, g₁ r) * ∑ r ∈ range M₂, g₂ r := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun r => (r % M₁, r % M₂))
    (fun p => (Nat.chineseRemainder hco p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro r _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ h1), mem_range.mpr (Nat.mod_lt _ h2)⟩
  · intro p _
    exact mem_range.mpr (Nat.chineseRemainder_lt_mul hco _ _ h1.ne' h2.ne')
  · intro r hr
    rw [mem_range] at hr
    have hu := Nat.chineseRemainder_modEq_unique hco (z := r) (Nat.mod_modEq r M₁).symm
      (Nat.mod_modEq r M₂).symm
    have h3 := Nat.chineseRemainder_lt_mul hco (r % M₁) (r % M₂) h1.ne' h2.ne'
    exact (Nat.ModEq.eq_of_lt_of_lt hu.symm h3 hr)
  · intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    have hc := (Nat.chineseRemainder hco p.1 p.2).2
    rw [show (Nat.chineseRemainder hco p.1 p.2 : ℕ) % M₁ = p.1 from by
          rw [hc.1]; exact Nat.mod_eq_of_lt hp.1,
        show (Nat.chineseRemainder hco p.1 p.2 : ℕ) % M₂ = p.2 from by
          rw [hc.2]; exact Nat.mod_eq_of_lt hp.2]
  · intro r _
    simp only
    rw [← hg₁, ← hg₂]

set_option maxHeartbeats 1000000 in
/-- **Multiplicativity of complete sums.** For `gcd(6q₁, q₂) = 1`:
`S(q₁q₂, a₁q₂ + a₂q₁) = S(q₁, a₁)·S(q₂, a₂)`. -/
theorem Scomp_mul (q₁ q₂ : ℕ) (h1 : 0 < q₁) (h2 : 0 < q₂) (hco : Nat.Coprime (6 * q₁) q₂)
    (a₁ a₂ : ℤ) :
    Scomp (q₁ * q₂) (a₁ * q₂ + a₂ * q₁) = Scomp q₁ a₁ * Scomp q₂ a₂ := by
  have h6 : Nat.Coprime 6 q₂ := Nat.Coprime.coprime_dvd_left (dvd_mul_right 6 q₁) hco
  have hq1r : (q₁ : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have hq2r : (q₂ : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  set g₁ : ℕ → ℂ := fun r => e ((a₁ : ℝ) / q₁ * (Q r : ℝ))
  set g₂ : ℕ → ℂ := fun r => e ((a₂ : ℝ) / q₂ * (Q r : ℝ))
  have hsplit : ∀ r : ℕ, e (((a₁ * q₂ + a₂ * q₁ : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) * (Q r : ℝ)) =
      g₁ r * g₂ r := by
    intro r
    simp only [g₁, g₂]
    rw [← e_add]; congr 1; push_cast; field_simp
  have hg₁ : ∀ r, g₁ r = g₁ (r % (6 * q₁)) := by
    intro r; simp only [g₁]
    have hc : ((r % (6 * q₁) : ℕ) : ℤ) = (r : ℤ) % (6 * (q₁ : ℤ)) := by simp [Int.natCast_mod]
    rw [e_period q₁ h1 a₁, hc]
  have hg₂ : ∀ r, g₂ r = g₂ (r % q₂) := by
    intro r; simp only [g₂]
    have hc : ((r % q₂ : ℕ) : ℤ) = (r : ℤ) % (q₂ : ℤ) := by simp [Int.natCast_mod]
    rw [e_period_q q₂ h2 h6 a₂, hc]
  have hS2 : Scomp q₂ a₂ = (1 / (q₂ : ℂ)) * ∑ r ∈ range q₂, g₂ r := by
    unfold Scomp
    rw [show 6 * q₂ = q₂ * 6 by ring, periodic_sum g₂ q₂ 6 hg₂]
    have : (6 : ℂ) ≠ 0 := by norm_num
    have : (q₂ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast; field_simp
  rw [hS2]
  unfold Scomp
  simp only [hsplit]
  rw [show 6 * (q₁ * q₂) = (6 * q₁) * q₂ by ring,
    crt_sum (6 * q₁) q₂ (by omega) h2 hco g₁ g₂ hg₁ hg₂]
  push_cast
  have : (q₁ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have : (q₂ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  field_simp
  rw [mul_comm]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  simp only [g₁]; congr 1; ring

end Weyl

#print axioms Weyl.Scomp_mul
