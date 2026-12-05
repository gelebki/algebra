import Proofs.Uniform.Centres

/-!
# Why only 3-smooth physical scales can be relied on

If `p` is coprime to 3 and `p ∣ H`, every three-centre residual
`3r = Σ((cᵢH)³ − cᵢH) + 3Hm` is divisible by `p`, so `n = tet k + r` forces `tet k ≡ n (mod p)`.
For `n ≡ 30185141352 (mod 33426748355 = 5·7·11·13·17·19·23·29·31)` the residue of `n` modulo each of
these primes lies outside the image of `tet`, so no scale divisible by any of them can contribute.
-/

namespace Tetrahedral

open Simplex

theorem centre_residual_dvd (p H r c1 c2 c3 m : ℕ) (hp : Nat.Coprime p 3) (hpH : p ∣ H)
    (hr : 3 * (r : ℤ) = ((c1 * H : ℤ) ^ 3 - c1 * H) + ((c2 * H : ℤ) ^ 3 - c2 * H) + ((c3 * H : ℤ) ^ 3 - c3 * H)
      + 3 * H * m) : p ∣ r := by
  obtain ⟨w, rfl⟩ := hpH
  have h3 : (p : ℤ) ∣ 3 * (r : ℤ) := by
    rw [hr]; push_cast
    exact ⟨((c1 : ℤ) ^ 3 * p ^ 2 * w ^ 3 - c1 * w) + ((c2 : ℤ) ^ 3 * p ^ 2 * w ^ 3 - c2 * w)
      + ((c3 : ℤ) ^ 3 * p ^ 2 * w ^ 3 - c3 * w) + 3 * w * m, by ring⟩
  have hc : IsCoprime (p : ℤ) 3 := Nat.isCoprime_iff_coprime.mpr hp
  exact Int.natCast_dvd_natCast.mp (hc.dvd_of_dvd_mul_left h3)

theorem tet_ne_mod (p : ℕ) [NeZero p] (c : ZMod p) (h : ∀ x : ZMod p, x ^ 3 - x ≠ 6 * c) (k : ℕ) :
    (tet k : ZMod p) ≠ c := by
  intro hk
  have h6 := congrArg (Int.cast : ℤ → ZMod p) (six_mul_tet_int k)
  push_cast at h6
  rw [hk] at h6
  exact h _ h6.symm

/-- The residue of the progression modulo each listed prime is not a value of `tet`. -/
lemma prog_not_tet (k : ℕ) :
    (tet k : ZMod 5) ≠ 30185141352 ∧ (tet k : ZMod 7) ≠ 30185141352 ∧ (tet k : ZMod 11) ≠ 30185141352 ∧
    (tet k : ZMod 13) ≠ 30185141352 ∧ (tet k : ZMod 17) ≠ 30185141352 ∧ (tet k : ZMod 19) ≠ 30185141352 ∧
    (tet k : ZMod 23) ≠ 30185141352 ∧ (tet k : ZMod 29) ≠ 30185141352 ∧ (tet k : ZMod 31) ≠ 30185141352 :=
  ⟨tet_ne_mod 5 _ (by decide) k, tet_ne_mod 7 _ (by decide) k, tet_ne_mod 11 _ (by decide) k,
   tet_ne_mod 13 _ (by decide) k, tet_ne_mod 17 _ (by decide) k, tet_ne_mod 19 _ (by decide) k,
   tet_ne_mod 23 _ (by decide) k, tet_ne_mod 29 _ (by decide) k, tet_ne_mod 31 _ (by decide) k⟩

lemma prog_cast (p : ℕ) [NeZero p] (hM : ((33426748355 : ℕ) : ZMod p) = 0) (n k r w q : ℕ)
    (hn : n = 33426748355 * q + 30185141352) (hr : r = p * w) (hnk : n = tet k + r) :
    (tet k : ZMod p) = 30185141352 := by
  have e := congrArg (Nat.cast : ℕ → ZMod p) hnk
  rw [hn, hr] at e; push_cast at e
  rw [ZMod.natCast_self] at e
  push_cast at hM
  rw [hM] at e; simp at e; exact e.symm

/-- **Scale obstruction.** On the progression `n ≡ 30185141352 (mod 33426748355)`, no three-centre residual at a
physical scale `H` divisible by one of `5,7,11,13,17,19,23,29,31` completes `n` with any seventh index. -/
theorem prog_scale_obstruction (n k H r c1 c2 c3 m p : ℕ)
    (hn : n % 33426748355 = 30185141352)
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31) (hpH : p ∣ H)
    (hr : 3 * (r : ℤ) = ((c1 * H : ℤ) ^ 3 - c1 * H) + ((c2 * H : ℤ) ^ 3 - c2 * H) + ((c3 * H : ℤ) ^ 3 - c3 * H)
      + 3 * H * m) : n ≠ tet k + r := by
  intro hnk
  have hcop : Nat.Coprime p 3 := by rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨w, hw⟩ := centre_residual_dvd p H r c1 c2 c3 m hcop hpH hr
  have hq : n = 33426748355 * (n / 33426748355) + 30185141352 := by omega
  obtain ⟨h5, h7, h11, h13, h17, h19, h23, h29, h31⟩ := prog_not_tet k
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h5 (prog_cast 5 (by decide) n k r w _ hq hw hnk)
  · exact h7 (prog_cast 7 (by decide) n k r w _ hq hw hnk)
  · exact h11 (prog_cast 11 (by decide) n k r w _ hq hw hnk)
  · exact h13 (prog_cast 13 (by decide) n k r w _ hq hw hnk)
  · exact h17 (prog_cast 17 (by decide) n k r w _ hq hw hnk)
  · exact h19 (prog_cast 19 (by decide) n k r w _ hq hw hnk)
  · exact h23 (prog_cast 23 (by decide) n k r w _ hq hw hnk)
  · exact h29 (prog_cast 29 (by decide) n k r w _ hq hw hnk)
  · exact h31 (prog_cast 31 (by decide) n k r w _ hq hw hnk)

end Tetrahedral
