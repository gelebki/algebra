import Proofs.Factorize

/-!
# Uniform lower bound for the local density

For `M` whose prime factors `p ≥ 5` all divide a squarefree `m₀` coprime to `6` with `m₀ ∣ M`:

  Re LD(M, n) ≥ 1/(6·m₀⁴)   for every `n`,

independently of the powers of the primes in `M`. One solution with a coordinate that is
nonsingular at every `p ∣ m₀` exists (`locNS_prime_pow` + Chinese remainder theorem); fixing four
coordinates modulo `m₀` and solving for the first one by Hensel lifting gives `(6M/m₀)⁴` solutions.
-/

namespace Weyl

open Complex Finset

open Tetrahedral (cub cub_cong)

/-- Iterated Hensel lifting. -/
lemma hensel_iter (p y : ℕ) (R : ℤ) (hp : p.Prime) (hns : ¬ (p : ℤ) ∣ 3 * (y : ℤ) ^ 2 - 1)
    (h1 : (p : ℤ) ∣ cub y - R) : ∀ e, 1 ≤ e → ∃ y' : ℕ, ((p ^ e : ℕ) : ℤ) ∣ cub y' - R := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact ⟨y, by simpa using h1⟩
  | succ e he ih =>
    -- keep the lift congruent to `y` mod `p` so that it stays nonsingular
    have : ∃ y' : ℕ, y' % p = y % p ∧ ((p ^ e : ℕ) : ℤ) ∣ cub y' - R := by
      clear ih
      induction e, he using Nat.le_induction with
      | base => exact ⟨y, rfl, by simpa using h1⟩
      | succ e he ih2 =>
        obtain ⟨y', hy', hdiv⟩ := ih2
        obtain ⟨y'', hy'', hdiv'⟩ := Tetrahedral.hensel p e y' R hp he
          (Tetrahedral.ns_congr p y y' hy' hns) hdiv
        exact ⟨y'', hy''.trans hy', hdiv'⟩
    obtain ⟨y', hy', hdiv⟩ := this
    obtain ⟨y'', -, hdiv'⟩ := Tetrahedral.hensel p e y' R hp he
      (Tetrahedral.ns_congr p y y' hy' hns) hdiv
    exact ⟨y'', hdiv'⟩

/-- **Solving for one coordinate** modulo any `m`: given `6 ∣ t` and `cub y₁ ≡ t (mod p)` with
`y₁` nonsingular at every prime `p ≥ 5` dividing `m`, some `r` has `m ∣ cub r − t`. -/
lemma solve_r1 (y₁ : ℕ) : ∀ m : ℕ, 0 < m →
    (∀ p, p.Prime → p ∣ m → 5 ≤ p → ¬ (p : ℤ) ∣ 3 * (y₁ : ℤ) ^ 2 - 1) →
    ∀ t : ℤ, 6 ∣ t → (∀ p, p.Prime → p ∣ m → 5 ≤ p → (p : ℤ) ∣ cub y₁ - t) →
    ∃ r : ℕ, (m : ℤ) ∣ cub r - t := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _ hns t h6 hcong
    by_cases h5 : 5 ≤ p
    · exact hensel_iter p y₁ t hp (hns p hp (dvd_pow_self p he.ne') h5)
        (hcong p hp (dvd_pow_self p he.ne') h5) e he
    · have hp6 : (p : ℤ) ∣ 6 := by
        have : p = 2 ∨ p = 3 := by
          have := hp.two_le
          interval_cases p <;> simp_all (config := {decide := true})
        rcases this with rfl | rfl <;> norm_num
      have h0 : (p : ℤ) ∣ cub 0 - t := by
        simp only [cub, Nat.cast_zero]; ring_nf
        exact (dvd_neg).mpr (dvd_trans hp6 h6)
      exact hensel_iter p 0 t hp (Tetrahedral.not_dvd_neg_one p hp) h0 e he
  | zero => intro h; omega
  | one => intro _ _ t _ _; exact ⟨0, by simp⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ hns t h6 hcong
    obtain ⟨ra, hra⟩ := iha (by omega) (fun p hp hpa h5 => hns p hp (dvd_mul_of_dvd_left hpa b) h5)
      t h6 (fun p hp hpa h5 => hcong p hp (dvd_mul_of_dvd_left hpa b) h5)
    obtain ⟨rb, hrb⟩ := ihb (by omega) (fun p hp hpb h5 => hns p hp (dvd_mul_of_dvd_right hpb a) h5)
      t h6 (fun p hp hpb h5 => hcong p hp (dvd_mul_of_dvd_right hpb a) h5)
    obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder hab ra rb
    refine ⟨r, ?_⟩
    have h1 : (a : ℤ) ∣ cub r - t := by
      have := cub_cong a r ra hr1
      have e : cub r - t = (cub r - cub ra) + (cub ra - t) := by ring
      rw [e]; exact dvd_add this hra
    have h2 : (b : ℤ) ∣ cub r - t := by
      have := cub_cong b r rb hr2
      have e : cub r - t = (cub r - cub rb) + (cub rb - t) := by ring
      rw [e]; exact dvd_add this hrb
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd h1 h2

/-- A solution mod `m` (coprime to `6`) whose first coordinate is nonsingular at every `p ∣ m`. -/
lemma base_sol (n : ℤ) : ∀ m : ℕ, 0 < m → Nat.Coprime m 6 →
    ∃ a b c d : ℕ, (∀ p, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ 3 * (a : ℤ) ^ 2 - 1) ∧
      (m : ℤ) ∣ cub a + cub b + cub c + cub d - 6 * n := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _ _
    obtain ⟨a, b, c, d, hns, hdiv⟩ := Tetrahedral.locNS_prime_pow p e hp he n
    refine ⟨a, b, c, d, fun q hq hqd => ?_, hdiv⟩
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
    rw [this]; exact hns
  | zero => intro h; omega
  | one => intro _ _; exact ⟨0, 0, 0, 0, fun p hp h => absurd (Nat.le_of_dvd one_pos h) (by
      have := hp.two_le; omega), by simp⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ h6
    have h6a : Nat.Coprime a 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) h6
    have h6b : Nat.Coprime b 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) h6
    obtain ⟨a1, b1, c1, d1, hns1, hd1⟩ := iha (by omega) h6a
    obtain ⟨a2, b2, c2, d2, hns2, hd2⟩ := ihb (by omega) h6b
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hab a1 a2
    obtain ⟨y, hy1, hy2⟩ := Nat.chineseRemainder hab b1 b2
    obtain ⟨z, hz1, hz2⟩ := Nat.chineseRemainder hab c1 c2
    obtain ⟨w, hw1, hw2⟩ := Nat.chineseRemainder hab d1 d2
    refine ⟨x, y, z, w, ?_, ?_⟩
    · intro p hp hpd
      rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
      · exact Tetrahedral.ns_congr p a1 x ((hx1.of_dvd h)) (hns1 p hp h)
      · exact Tetrahedral.ns_congr p a2 x ((hx2.of_dvd h)) (hns2 p hp h)
    · have e : ∀ u v s r : ℕ, cub x + cub y + cub z + cub w - 6 * n =
          (cub u + cub v + cub s + cub r - 6 * n) + (cub x - cub u) + (cub y - cub v) +
          (cub z - cub s) + (cub w - cub r) := fun _ _ _ _ => by ring
      have hA : (a : ℤ) ∣ cub x + cub y + cub z + cub w - 6 * n := by
        rw [e a1 b1 c1 d1]
        exact dvd_add (dvd_add (dvd_add (dvd_add hd1 (cub_cong a _ _ hx1)) (cub_cong a _ _ hy1))
          (cub_cong a _ _ hz1)) (cub_cong a _ _ hw1)
      have hB : (b : ℤ) ∣ cub x + cub y + cub z + cub w - 6 * n := by
        rw [e a2 b2 c2 d2]
        exact dvd_add (dvd_add (dvd_add (dvd_add hd2 (cub_cong b _ _ hx2)) (cub_cong b _ _ hy2))
          (cub_cong b _ _ hz2)) (cub_cong b _ _ hw2)
      push_cast
      exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd hA hB

/-- `#{r < L : r ≡ c (mod m)} = L/m` when `m ∣ L`. -/
lemma cnt_class (L m c : ℕ) (hm : 0 < m) (hdvd : m ∣ L) :
    #((range L).filter (fun r => r % m = c % m)) = L / m := by
  rw [show (range L).filter (fun r => r % m = c % m) =
      (range (L / m)).image (fun j => c % m + m * j) by
    ext r
    simp only [mem_filter, mem_range, mem_image]
    obtain ⟨t, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left _ hm]
    constructor
    · rintro ⟨hr, hrm⟩
      refine ⟨r / m, ?_, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by linarith)
      · rw [← hrm]; exact Nat.mod_add_div r m
    · rintro ⟨j, hj, rfl⟩
      have hc := Nat.mod_lt c hm
      refine ⟨?_, ?_⟩
      · have : j + 1 ≤ t := hj
        nlinarith
      · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]]
  rw [card_image_of_injective _ (fun j j' h => by
    exact Nat.eq_of_mul_eq_mul_left hm (by simpa using h)), card_range]

lemma six_dvd_cub (r : ℕ) : (6 : ℤ) ∣ cub r := by unfold cub; exact six_dvd r

/-- **Uniform lower bound for the local density.** -/
theorem LD_lower_uniform (M m₀ n : ℕ) (hM : 0 < M) (hm₀ : 0 < m₀) (h6 : Nat.Coprime m₀ 6)
    (hdvd : m₀ ∣ M) (hpr : ∀ p, p.Prime → p ∣ M → 5 ≤ p → p ∣ m₀) :
    1 / (6 * (m₀ : ℝ) ^ 4) ≤ (LD M n).re := by
  classical
  obtain ⟨a, b, c, d, hns, hsum⟩ := base_sol (n : ℤ) m₀ hm₀ h6
  set L := 6 * M
  have hL : 0 < L := by omega
  have hm₀L : m₀ ∣ L := dvd_mul_of_dvd_right hdvd 6
  set Cls : ℕ → Finset ℕ := fun x => (range L).filter (fun r => r % m₀ = x % m₀)
  set T := Cls b ×ˢ Cls c ×ˢ Cls d ×ˢ Cls 0
  set t : ℕ × ℕ × ℕ × ℕ → ℤ := fun τ =>
    6 * n - (cub τ.1 + cub τ.2.1 + cub τ.2.2.1 + cub τ.2.2.2)
  have hex : ∀ τ : ℕ × ℕ × ℕ × ℕ, ∃ r : ℕ, τ ∈ T → (L : ℤ) ∣ cub r - t τ := by
    intro τ
    by_cases hτ : τ ∈ T
    · have hτ' := hτ
      simp only [T, Cls, mem_product, mem_filter, mem_range] at hτ'
      obtain ⟨⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩, ⟨-, h5⟩⟩ := hτ'
      have h6t : 6 ∣ t τ := by
        simp only [t]
        exact dvd_sub (dvd_mul_right _ _) (dvd_add (dvd_add (dvd_add (six_dvd_cub _)
          (six_dvd_cub _)) (six_dvd_cub _)) (six_dvd_cub _))
      have hcong : (m₀ : ℤ) ∣ cub a - t τ := by
        have e : cub a - t τ = (cub a + cub b + cub c + cub d - 6 * n) + (cub τ.1 - cub b) +
            (cub τ.2.1 - cub c) + (cub τ.2.2.1 - cub d) + (cub τ.2.2.2 - cub 0) := by
          simp only [t, cub, Nat.cast_zero]; ring
        rw [e]
        exact dvd_add (dvd_add (dvd_add (dvd_add hsum (cub_cong m₀ _ _ h2)) (cub_cong m₀ _ _ h3))
          (cub_cong m₀ _ _ h4)) (cub_cong m₀ _ _ h5)
      obtain ⟨r, hr⟩ := solve_r1 a L hL
        (fun p hp hpL h5 => hns p hp (hpr p hp (by
          rcases (Nat.Prime.dvd_mul hp).mp hpL with h | h
          · exfalso; have := Nat.le_of_dvd (by norm_num) h
            interval_cases p <;> revert hp h <;> decide
          · exact h) h5))
        (t τ) h6t
        (fun p hp hpL h5 => by
          have hpM : p ∣ M := by
            rcases (Nat.Prime.dvd_mul hp).mp hpL with h | h
            · exfalso; have := Nat.le_of_dvd (by norm_num) h
              interval_cases p <;> revert hp h <;> decide
            · exact h
          exact dvd_trans (by exact_mod_cast hpr p hp hpM h5) hcong)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose f hf using hex
  set v : ℕ × ℕ × ℕ × ℕ → (Fin 5 → ℕ) := fun τ => ![f τ % L, τ.1, τ.2.1, τ.2.2.1, τ.2.2.2]
  have hmaps : ∀ τ ∈ T, v τ ∈ {r ∈ Res M | (M : ℤ) ∣ (∑ i, Q (r i)) - n} := by
    intro τ hτ
    have hτ' := hτ
    simp only [T, Cls, mem_product, mem_filter, mem_range] at hτ'
    obtain ⟨⟨r2, -⟩, ⟨r3, -⟩, ⟨r4, -⟩, ⟨r5, -⟩⟩ := hτ'
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [v] <;> first | exact Nat.mod_lt _ hL | omega
    · have hc := cub_cong L (f τ % L) (f τ) (Nat.mod_modEq _ _)
      have h1 := hf τ hτ
      have hsix : ∀ x : ℕ, 6 * Q x = cub x := fun x => by rw [six_Q]; rfl
      have hv : (∑ i, Q ((v τ i : ℕ) : ℤ)) = Q ((f τ % L : ℕ) : ℤ) + Q τ.1 + Q τ.2.1 + Q τ.2.2.1 +
          Q τ.2.2.2 := by
        simp [v, Fin.sum_univ_five]
      have hsum5 : 6 * ((∑ i, Q ((v τ) i)) - n) = (cub (f τ % L) - cub (f τ)) + (cub (f τ) - t τ) := by
        rw [hv]; simp only [t]
        linear_combination hsix (f τ % L) + hsix τ.1 + hsix τ.2.1 + hsix τ.2.2.1 + hsix τ.2.2.2
      have h6M : ((6 * M : ℕ) : ℤ) ∣ 6 * ((∑ i, Q ((v τ) i)) - n) := by
        rw [hsum5]; exact dvd_add hc h1
      push_cast at h6M
      exact (mul_dvd_mul_iff_left (by norm_num : (6 : ℤ) ≠ 0)).mp h6M
  have hinj : Set.InjOn v ↑T := by
    intro τ _ τ' _ he
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    have e3 := congrFun he 3
    have e4 := congrFun he 4
    simp [v] at e1 e2 e3 e4
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
  have hcount := card_le_card_of_injOn v hmaps hinj
  have hT : #T = (L / m₀) ^ 4 := by
    simp only [T, card_product, Cls, cnt_class L m₀ _ hm₀ hm₀L]; ring
  rw [hT] at hcount
  rw [LD_eq M n hM, Complex.ofReal_re]
  have hLm : ((L / m₀ : ℕ) : ℝ) = (6 * M : ℝ) / m₀ := by
    rw [Nat.cast_div hm₀L (by exact_mod_cast hm₀.ne')]; simp only [L]; push_cast; ring
  have hc' : (((L / m₀) ^ 4 : ℕ) : ℝ) ≤ #{r ∈ Res M | (M : ℤ) ∣ (∑ i, Q (r i)) - n} := by
    exact_mod_cast hcount
  push_cast at hc'
  rw [hLm] at hc'
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmr : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  calc 1 / (6 * (m₀ : ℝ) ^ 4) = (M : ℝ) / (6 * M) ^ 5 * ((6 * M : ℝ) / m₀) ^ 4 := by
        field_simp
    _ ≤ (M : ℝ) / (6 * M) ^ 5 * #{r ∈ Res M | (M : ℤ) ∣ (∑ i, Q (r i)) - n} :=
        mul_le_mul_of_nonneg_left hc' (by positivity)

end Weyl

#print axioms Weyl.LD_lower_uniform
