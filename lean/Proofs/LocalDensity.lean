import Proofs.MainTerm
import Proofs.LocalFour

/-!
# Singular series: the local density is positive

For a modulus `Q₀`, the part of the singular series with denominators dividing `Q₀` is an exact
count:

  ∑_{b<Q₀} S(Q₀, b)⁵·e(−bn/Q₀) = Q₀·#{r ∈ [0, 6Q₀)⁵ : Q₀ ∣ ΣQ(r) − n} / (6Q₀)⁵  ≥  Q₀/(6Q₀)⁵,

the inequality because five tetrahedral numbers hit every residue class (`local_four`).
Rewriting `b/Q₀` in lowest terms identifies the left side with the sum over the reduced fractions
`a/q`, `q ∣ Q₀`, that appear in the truncated singular series.
-/

namespace Weyl

open Complex Finset

lemma tet_eq_Q (y : ℕ) : (Tetrahedral.tet y : ℤ) = Q y := by
  have h1 := Tetrahedral.six_mul_tet_int y
  have h2 := six_Q y
  omega

/-- Phases with denominator `q` repeat with period `6q`. -/
lemma block_sum (q t : ℕ) (hq : 0 < q) (a : ℤ) :
    ∑ r ∈ range (6 * q * t), e ((a : ℝ) / q * (Q r : ℝ)) =
      t * ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have : ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q ((6 * q * t + r : ℕ) : ℤ) : ℝ)) =
        ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ)) := by
      refine sum_congr rfl fun r hr => ?_
      rw [e_period q hq a]
      congr 3
      have hr' := mem_range.mp hr
      push_cast
      rw [show (6 * (q : ℤ) * t + r) = r + 6 * q * t by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; push_cast; ring

/-- `S(Q₀, b) = S(q, a)` when `b/Q₀ = a/q`. -/
lemma Scomp_scale (q Q₀ a b : ℕ) (hq : 0 < q) (hdvd : q ∣ Q₀) (hQ : 0 < Q₀)
    (hab : (b : ℝ) / Q₀ = (a : ℝ) / q) : Scomp Q₀ b = Scomp q a := by
  obtain ⟨t, rfl⟩ := hdvd
  have ht : 0 < t := by rcases Nat.eq_zero_or_pos t with h | h
                        · subst h; simp at hQ
                        · exact h
  unfold Scomp
  have hab' : ((b : ℤ) : ℝ) / ((q * t : ℕ) : ℝ) = ((a : ℤ) : ℝ) / q := by push_cast at hab ⊢; exact hab
  rw [show (6 * (q * t)) = 6 * q * t by ring]
  simp only [hab']
  rw [block_sum q t hq a]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

/-- The local density sum `∑_{b<Q₀} S(Q₀, b)⁵·e(−bn/Q₀)`. -/
noncomputable def LD (Q₀ n : ℕ) : ℂ :=
  ∑ b ∈ range Q₀, Scomp Q₀ b ^ 5 * e (-((b : ℝ) / Q₀ * n))

/-- 5-tuples of residues mod `6Q₀`. -/
abbrev Res (Q₀ : ℕ) : Finset (Fin 5 → ℕ) := Fintype.piFinset fun _ => range (6 * Q₀)

/-- **Exact count.** `LD(Q₀, n) = Q₀/(6Q₀)⁵ · #{r : Q₀ ∣ ΣQ(r) − n}`. -/
theorem LD_eq (Q₀ n : ℕ) (hQ : 0 < Q₀) :
    LD Q₀ n = ((Q₀ : ℝ) / (6 * Q₀) ^ 5 *
      #{r ∈ Res Q₀ | (Q₀ : ℤ) ∣ (∑ i, Q (r i)) - n} : ℝ) := by
  have hpow : ∀ b : ℕ, Scomp Q₀ b ^ 5 = (1 / (6 * Q₀ : ℂ)) ^ 5 *
      ∑ r ∈ Res Q₀, e ((b : ℝ) / Q₀ * ((∑ i, Q (r i) : ℤ) : ℝ)) := by
    intro b
    rw [Scomp, mul_pow]
    congr 1
    rw [← Fin.prod_const, prod_univ_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← e_sum]; congr 1; push_cast; rw [mul_sum]
  unfold LD
  simp only [hpow, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  have hinner : ∀ r ∈ Res Q₀, ∑ b ∈ range Q₀, e ((b : ℝ) / Q₀ * ((∑ i, Q (r i) : ℤ) : ℝ)) *
      e (-((b : ℝ) / Q₀ * n)) = if (Q₀ : ℤ) ∣ (∑ i, Q (r i)) - n then (Q₀ : ℂ) else 0 := by
    intro r _
    rw [← orth Q₀ hQ]
    refine sum_congr rfl fun b _ => ?_
    rw [← e_add]; congr 1; push_cast; ring
  rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  push_cast
  field_simp

/-- Five tetrahedral numbers hit `n` mod `Q₀`, so some residue tuple is counted. -/
lemma LD_pos_count (Q₀ n : ℕ) (hQ : 0 < Q₀) :
    1 ≤ #{r ∈ Res Q₀ | (Q₀ : ℤ) ∣ (∑ i, Q (r i)) - n} := by
  obtain ⟨a, b, c, d, h⟩ := Tetrahedral.local_four Q₀ hQ n
  set M := 6 * Q₀
  have hM : 0 < M := by omega
  let r : Fin 5 → ℕ := ![a % M, b % M, c % M, d % M, 0]
  have hr : r ∈ Res Q₀ := by
    rw [Fintype.mem_piFinset]
    intro i; fin_cases i <;> simp [r] <;> first | exact Nat.mod_lt _ hM | omega
  have hmod : ∀ x : ℕ, (Q₀ : ℤ) ∣ Q x - Q ((x % M : ℕ) : ℤ) := by
    intro x
    have := Q_mod_period Q₀ hQ x
    have e : ((x % M : ℕ) : ℤ) = (x : ℤ) % (6 * (Q₀ : ℤ)) := by simp [M]
    rwa [e]
  have hcong : (Q₀ : ℤ) ∣ (∑ i, Q (r i)) - n := by
    have hsum : ∑ i, Q (r i) = Q ((a % M : ℕ) : ℤ) + Q ((b % M : ℕ) : ℤ) + Q ((c % M : ℕ) : ℤ) +
        Q ((d % M : ℕ) : ℤ) + Q 0 := by
      simp [Fin.sum_univ_succ, r]; ring
    have hQ0 : Q 0 = 0 := by decide
    have hn : (Q₀ : ℤ) ∣ (Tetrahedral.tet a + Tetrahedral.tet b + Tetrahedral.tet c +
        Tetrahedral.tet d : ℕ) - (n : ℤ) := by
      have := (Nat.modEq_iff_dvd.mp h.symm)
      exact this
    push_cast at hn
    rw [tet_eq_Q, tet_eq_Q, tet_eq_Q, tet_eq_Q] at hn
    have e : (∑ i, Q (r i)) - n = (Q a + Q b + Q c + Q d - n) -
        (Q a - Q ((a % M : ℕ) : ℤ)) - (Q b - Q ((b % M : ℕ) : ℤ)) -
        (Q c - Q ((c % M : ℕ) : ℤ)) - (Q d - Q ((d % M : ℕ) : ℤ)) := by
      rw [hsum, hQ0]; ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_sub (dvd_sub hn (hmod a)) (hmod b)) (hmod c)) (hmod d)
  exact card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, hcong⟩⟩

/-- **Positivity.** `LD(Q₀, n)` is real and at least `Q₀/(6Q₀)⁵`. -/
theorem LD_lower (Q₀ n : ℕ) (hQ : 0 < Q₀) :
    (LD Q₀ n).im = 0 ∧ (Q₀ : ℝ) / (6 * Q₀) ^ 5 ≤ (LD Q₀ n).re := by
  rw [LD_eq Q₀ n hQ, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have h := LD_pos_count Q₀ n hQ
  have h' : (1 : ℝ) ≤ #{r ∈ Res Q₀ | (Q₀ : ℤ) ∣ (∑ i, Q (r i)) - n} := by exact_mod_cast h
  have : (0 : ℝ) ≤ (Q₀ : ℝ) / (6 * Q₀) ^ 5 := by positivity
  nlinarith

/-- **Lowest terms.** If `Q₀ ≤ P`, then `LD(Q₀, n)` is the part of the truncated singular series
with denominators dividing `Q₀`. -/
theorem LD_eq_SS (P Q₀ n : ℕ) (hQ : 0 < Q₀) (hQP : Q₀ ≤ P) :
    LD Q₀ n = ∑ p ∈ (Fr P).filter (fun p => p.1 ∣ Q₀),
      Scomp p.1 p.2 ^ 5 * e (-((p.2 : ℝ) / p.1 * n)) := by
  unfold LD
  refine sum_nbij' (fun b => (Q₀ / Nat.gcd b Q₀, b / Nat.gcd b Q₀)) (fun p => p.2 * (Q₀ / p.1))
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    have hb' := mem_range.mp hb
    have hg : 0 < Nat.gcd b Q₀ := Nat.gcd_pos_of_pos_right _ hQ
    have hgQ : Nat.gcd b Q₀ ∣ Q₀ := Nat.gcd_dvd_right _ _
    have hgb : Nat.gcd b Q₀ ∣ b := Nat.gcd_dvd_left _ _
    have hq1 : 1 ≤ Q₀ / Nat.gcd b Q₀ := Nat.div_pos (Nat.le_of_dvd hQ hgQ) hg
    have hqle : Q₀ / Nat.gcd b Q₀ ≤ Q₀ := Nat.div_le_self _ _
    have hlt : b / Nat.gcd b Q₀ < Q₀ / Nat.gcd b Q₀ :=
      Nat.div_lt_div_of_lt_of_dvd hgQ hb'
    simp only [coe_filter, Fr, mem_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq]
    refine ⟨⟨⟨⟨hq1, le_trans hqle hQP⟩, by omega⟩, hlt, ?_⟩, Nat.div_dvd_of_dvd hgQ⟩
    exact Nat.coprime_div_gcd_div_gcd hg
  · intro p hp
    simp only [coe_filter, Fr, mem_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨⟨hq1, -⟩, -⟩, hlt, -⟩, hdvd⟩ := hp
    rw [mem_range]
    obtain ⟨u, hu⟩ := hdvd
    rw [hu, Nat.mul_div_cancel_left _ (by omega)]
    have hu0 : 0 < u := by rcases Nat.eq_zero_or_pos u with h | h
                           · subst h; simp at hu; omega
                           · exact h
    exact Nat.mul_lt_mul_of_pos_right hlt hu0
  · intro b hb
    have hg : 0 < Nat.gcd b Q₀ := Nat.gcd_pos_of_pos_right _ hQ
    have hgQ : Nat.gcd b Q₀ ∣ Q₀ := Nat.gcd_dvd_right _ _
    have hgb : Nat.gcd b Q₀ ∣ b := Nat.gcd_dvd_left _ _
    simp only
    rw [Nat.div_div_self hgQ (by omega), Nat.div_mul_cancel hgb]
  · intro p hp
    simp only [coe_filter, Fr, mem_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨⟨hq1, -⟩, -⟩, -, hcop⟩, hdvd⟩ := hp
    obtain ⟨u, hu⟩ := hdvd
    have hu0 : 0 < u := by rcases Nat.eq_zero_or_pos u with h | h
                           · subst h; simp at hu; omega
                           · exact h
    have hQu : Q₀ / p.1 = u := by rw [hu, Nat.mul_div_cancel_left _ (by omega)]
    simp only [hQu]
    have hg : Nat.gcd (p.2 * u) Q₀ = u := by
      rw [hu, mul_comm p.1 u, mul_comm u p.1, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
    rw [hg, hu, Nat.mul_div_cancel _ hu0, Nat.mul_div_cancel _ hu0]
  · intro b hb
    have hb' := mem_range.mp hb
    have hg : 0 < Nat.gcd b Q₀ := Nat.gcd_pos_of_pos_right _ hQ
    have hgQ : Nat.gcd b Q₀ ∣ Q₀ := Nat.gcd_dvd_right _ _
    have hgb : Nat.gcd b Q₀ ∣ b := Nat.gcd_dvd_left _ _
    have hq0 : 0 < Q₀ / Nat.gcd b Q₀ := Nat.div_pos (Nat.le_of_dvd hQ hgQ) hg
    have hfrac : (b : ℝ) / Q₀ = ((b / Nat.gcd b Q₀ : ℕ) : ℝ) / ((Q₀ / Nat.gcd b Q₀ : ℕ) : ℝ) := by
      have hg' : (Nat.gcd b Q₀ : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      rw [Nat.cast_div hgb hg', Nat.cast_div hgQ hg']
      field_simp
    simp only
    rw [Scomp_scale (Q₀ / Nat.gcd b Q₀) Q₀ (b / Nat.gcd b Q₀) b hq0 (Nat.div_dvd_of_dvd hgQ) hQ hfrac,
      hfrac]

end Weyl

#print axioms Weyl.LD_lower
#print axioms Weyl.LD_eq_SS
