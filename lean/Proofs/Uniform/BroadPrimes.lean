import Proofs.Uniform.BroadPrimesData

namespace Tetrahedral

lemma smallP_mem (d : ℕ) (hd : d < 639) (hp : d.Prime) : d ∈ smallP := by
  have := List.all_eq_true.mp smallP_complete d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at this
  rcases this with (h | h) | ⟨e, he, h2, h0⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · rcases hp.eq_one_or_self_of_dvd e (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

lemma prime_of_checkSmall (p : ℕ) (h : checkSmall p = true) : p.Prime := by
  simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hr⟩, hd⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hmlt : Nat.minFac p < 639 := by
    by_contra hc; push_neg at hc; nlinarith [Nat.mul_le_mul hc hc]
  exact hd _ (smallP_mem _ hmlt hmp) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

lemma bigP_prime (p : ℕ) (hp : p ∈ bigP) : p.Prime := by
  apply prime_of_checkSmall
  unfold bigP at hp
  simp only [List.mem_append] at hp
  rcases hp with ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8)
  · exact List.all_eq_true.mp bigC0_ok p h0
  · exact List.all_eq_true.mp bigC1_ok p h1
  · exact List.all_eq_true.mp bigC2_ok p h2
  · exact List.all_eq_true.mp bigC3_ok p h3
  · exact List.all_eq_true.mp bigC4_ok p h4
  · exact List.all_eq_true.mp bigC5_ok p h5
  · exact List.all_eq_true.mp bigC6_ok p h6
  · exact List.all_eq_true.mp bigC7_ok p h7
  · exact List.all_eq_true.mp bigC8_ok p h8

lemma bigP_pairwise : bigP.Pairwise (· < ·) := List.isChain_iff_pairwise.mp bigP_chain

end Tetrahedral
