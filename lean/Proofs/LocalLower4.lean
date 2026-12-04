import Proofs.LocalDensity4

/-!
# Uniform lower bound for the four-variable local density

For `M` whose prime factors `p ≥ 5` all divide a squarefree `m₀` coprime to `6` with `m₀ ∣ M`:

  Re LD₄(M, n) ≥ 1/(6·m₀³)   for every `n`.

`base_sol` gives four residues mod `m₀` with `ΣQ ≡ n` and the first coordinate nonsingular at every
`p ∣ m₀`; fixing the other three coordinates modulo `m₀` and solving for the first by Hensel
lifting (`solve_r1`) gives `(6M/m₀)³` solutions.
-/

namespace Weyl

open Complex Finset

open Tetrahedral (cub cub_cong)

/-- **Uniform lower bound for the four-variable local density.** `Re LD₄(M, n) ≥ 1/(6·m₀³)`. -/
theorem LD4_lower_uniform (M m₀ n : ℕ) (hM : 0 < M) (hm₀ : 0 < m₀) (h6 : Nat.Coprime m₀ 6)
    (hdvd : m₀ ∣ M) (hpr : ∀ p, p.Prime → p ∣ M → 5 ≤ p → p ∣ m₀) :
    1 / (6 * (m₀ : ℝ) ^ 3) ≤ (LD4 M n).re := by
  classical
  obtain ⟨a, b, c, d, hns, hsum⟩ := base_sol (n : ℤ) m₀ hm₀ h6
  set L := 6 * M
  have hL : 0 < L := by omega
  have hm₀L : m₀ ∣ L := dvd_mul_of_dvd_right hdvd 6
  set Cls : ℕ → Finset ℕ := fun x => (range L).filter (fun r => r % m₀ = x % m₀)
  set T := Cls b ×ˢ Cls c ×ˢ Cls d
  set t : ℕ × ℕ × ℕ → ℤ := fun τ =>
    6 * n - (cub τ.1 + cub τ.2.1 + cub τ.2.2)
  have hex : ∀ τ : ℕ × ℕ × ℕ, ∃ r : ℕ, τ ∈ T → (L : ℤ) ∣ cub r - t τ := by
    intro τ
    by_cases hτ : τ ∈ T
    · have hτ' := hτ
      simp only [T, Cls, mem_product, mem_filter, mem_range] at hτ'
      obtain ⟨⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩⟩ := hτ'
      have h6t : 6 ∣ t τ := by
        simp only [t]
        exact dvd_sub (dvd_mul_right _ _) (dvd_add (dvd_add (six_dvd_cub _)
          (six_dvd_cub _)) (six_dvd_cub _))
      have hcong : (m₀ : ℤ) ∣ cub a - t τ := by
        have e : cub a - t τ = (cub a + cub b + cub c + cub d - 6 * n) + (cub τ.1 - cub b) +
            (cub τ.2.1 - cub c) + (cub τ.2.2 - cub d) := by
          simp only [t]; ring
        rw [e]
        exact dvd_add (dvd_add (dvd_add hsum (cub_cong m₀ _ _ h2)) (cub_cong m₀ _ _ h3))
          (cub_cong m₀ _ _ h4)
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
  set v : ℕ × ℕ × ℕ → (Fin 4 → ℕ) := fun τ => ![f τ % L, τ.1, τ.2.1, τ.2.2]
  have hmaps : ∀ τ ∈ T, v τ ∈ {r ∈ Res4 M | (M : ℤ) ∣ (∑ i, Q (r i)) - n} := by
    intro τ hτ
    have hτ' := hτ
    simp only [T, Cls, mem_product, mem_filter, mem_range] at hτ'
    obtain ⟨⟨r2, -⟩, ⟨r3, -⟩, ⟨r4, -⟩⟩ := hτ'
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [v] <;> first | exact Nat.mod_lt _ hL | omega
    · have hc := cub_cong L (f τ % L) (f τ) (Nat.mod_modEq _ _)
      have h1 := hf τ hτ
      have hsix : ∀ x : ℕ, 6 * Q x = cub x := fun x => by rw [six_Q]; rfl
      have hv : (∑ i, Q ((v τ i : ℕ) : ℤ)) = Q ((f τ % L : ℕ) : ℤ) + Q τ.1 + Q τ.2.1 + Q τ.2.2 := by
        simp [v, Fin.sum_univ_four]
      have hsum5 : 6 * ((∑ i, Q ((v τ) i)) - n) = (cub (f τ % L) - cub (f τ)) + (cub (f τ) - t τ) := by
        rw [hv]; simp only [t]
        linear_combination hsix (f τ % L) + hsix τ.1 + hsix τ.2.1 + hsix τ.2.2
      have h6M : ((6 * M : ℕ) : ℤ) ∣ 6 * ((∑ i, Q ((v τ) i)) - n) := by
        rw [hsum5]; exact dvd_add hc h1
      push_cast at h6M
      exact (mul_dvd_mul_iff_left (by norm_num : (6 : ℤ) ≠ 0)).mp h6M
  have hinj : Set.InjOn v ↑T := by
    intro τ _ τ' _ he
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    have e3 := congrFun he 3
    simp [v] at e1 e2 e3
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hcount := card_le_card_of_injOn v hmaps hinj
  have hT : #T = (L / m₀) ^ 3 := by
    simp only [T, card_product, Cls, cnt_class L m₀ _ hm₀ hm₀L]; ring
  rw [hT] at hcount
  rw [LD4_eq M n hM, Complex.ofReal_re]
  have hLm : ((L / m₀ : ℕ) : ℝ) = (6 * M : ℝ) / m₀ := by
    rw [Nat.cast_div hm₀L (by exact_mod_cast hm₀.ne')]; simp only [L]; push_cast; ring
  have hc' : (((L / m₀) ^ 3 : ℕ) : ℝ) ≤ #{r ∈ Res4 M | (M : ℤ) ∣ (∑ i, Q (r i)) - n} := by
    exact_mod_cast hcount
  push_cast at hc'
  rw [hLm] at hc'
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmr : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  calc 1 / (6 * (m₀ : ℝ) ^ 3) = (M : ℝ) / (6 * M) ^ 4 * ((6 * M : ℝ) / m₀) ^ 3 := by
        field_simp
    _ ≤ (M : ℝ) / (6 * M) ^ 4 * #{r ∈ Res4 M | (M : ℤ) ∣ (∑ i, Q (r i)) - n} :=
        mul_le_mul_of_nonneg_left hc' (by positivity)

end Weyl

#print axioms Weyl.LD4_lower_uniform
