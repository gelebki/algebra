import Proofs.OddLift

/-!
# The prime-scale obstruction for templates

`Q(x) = (x³ − x)/6`. A *template* at scale `g` writes
`n = Q(r) + 2Q(ag) + 2Q(bg) + 2Q(cg) + g·M`.

* **`p_dvd_Q_of_dvd`:** if `p` is coprime to 6 and `p ∣ x`, then `p ∣ Q(x)`.
* **`template_not_integral`:** if `p` is coprime to 6, `p ∣ g`, and `p ∤ Q(r) − n`, then
  `g ∤ n − (2Q(ag) + 2Q(bg) + 2Q(cg)) − Q(r)`. So no template at a scale divisible by `p` is integral, whatever the
  rows, the box, or the parity of the singleton, unless `n mod p` is a value of `Q mod p`.
* **`Q_mod_not_surjective`:** for every prime `p`, the map `x ↦ (x³ − x)/6` on `ZMod p` is not surjective
  (`0` and `1` have the same image).
* **`exists_nonvalue`:** hence for every prime `p ≥ 5` there is a residue `m` with `p ∤ Q(r) − n` for every `r` and
  every `n ≡ m (mod p)`.
-/

namespace Weyl

lemma p_dvd_Q_of_dvd (p x : ℤ) (hp : IsCoprime p 6) (hx : p ∣ x) : p ∣ Q x := by
  have h6 : p ∣ 6 * Q x := by
    rw [six_Q]; obtain ⟨y, rfl⟩ := hx; exact ⟨p ^ 2 * y ^ 3 - y, by ring⟩
  exact hp.dvd_of_dvd_mul_left h6

theorem template_not_integral (p g n r a b c : ℤ) (hp : IsCoprime p 6) (hpg : p ∣ g)
    (hn : ¬ p ∣ Q r - n) :
    ¬ g ∣ n - (2 * Q (a * g) + 2 * Q (b * g) + 2 * Q (c * g)) - Q r := by
  intro hg
  have hC : p ∣ 2 * Q (a * g) + 2 * Q (b * g) + 2 * Q (c * g) := by
    have ha := p_dvd_Q_of_dvd p (a * g) hp (Dvd.dvd.mul_left hpg a)
    have hb := p_dvd_Q_of_dvd p (b * g) hp (Dvd.dvd.mul_left hpg b)
    have hc := p_dvd_Q_of_dvd p (c * g) hp (Dvd.dvd.mul_left hpg c)
    exact dvd_add (dvd_add (Dvd.dvd.mul_left ha 2) (Dvd.dvd.mul_left hb 2)) (Dvd.dvd.mul_left hc 2)
  have h1 : p ∣ n - (2 * Q (a * g) + 2 * Q (b * g) + 2 * Q (c * g)) - Q r := dvd_trans hpg hg
  apply hn
  have : Q r - n = -(n - (2 * Q (a * g) + 2 * Q (b * g) + 2 * Q (c * g)) - Q r)
      - (2 * Q (a * g) + 2 * Q (b * g) + 2 * Q (c * g)) := by ring
  rw [this]; exact dvd_sub (dvd_neg.mpr h1) hC

theorem Q_mod_not_surjective (p : ℕ) [Fact p.Prime] :
    ¬ Function.Surjective (fun x : ZMod p => (x ^ 3 - x) * (6 : ZMod p)⁻¹) := by
  intro hs
  have hinj := (Finite.injective_iff_surjective).mpr hs
  have h01 : (fun x : ZMod p => (x ^ 3 - x) * (6 : ZMod p)⁻¹) 0 =
      (fun x : ZMod p => (x ^ 3 - x) * (6 : ZMod p)⁻¹) 1 := by simp
  have := hinj h01
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  exact h1 this.symm

/-- `(Q r : ZMod p) = (r³ − r)·6⁻¹` for a prime `p ≥ 5`. -/
lemma Q_cast (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (r : ℤ) :
    ((Q r : ℤ) : ZMod p) = ((r : ZMod p) ^ 3 - (r : ZMod p)) * (6 : ZMod p)⁻¹ := by
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℤ) ∣ 6 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd 6 p).mp (by exact_mod_cast h)
      exact this
    have hle : (p : ℤ) ≤ 6 := Int.le_of_dvd (by norm_num) this
    have hp6 : p ∣ 6 := by exact_mod_cast this
    have : p ∈ ({2, 3} : Finset ℕ) := by
      rcases (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp (by
        exact (Nat.Coprime.dvd_of_dvd_mul_right (by
          rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) 3 with h | h
          · exact h
          · have := Nat.le_of_dvd (by norm_num) h; omega) (show p ∣ 2 * 3 from hp6)).trans
          (by norm_num : 2 ∣ 2 ^ 1)) with ⟨k, hk, rfl⟩
      interval_cases k <;> simp_all
    simp at this; omega
  have hcast : ((6 * Q r : ℤ) : ZMod p) = (((r ^ 3 - r : ℤ)) : ZMod p) := by rw [six_Q]
  push_cast at hcast
  field_simp
  linear_combination hcast

theorem exists_nonvalue (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ m : ℤ, ∀ n r : ℤ, n ≡ m [ZMOD p] → ¬ (p : ℤ) ∣ Q r - n := by
  have hns := Q_mod_not_surjective p
  rw [Function.Surjective] at hns
  simp only [not_forall] at hns
  obtain ⟨y, hy⟩ := hns
  refine ⟨(y.val : ℤ), fun n r hnm hdiv => hy ⟨(r : ZMod p), ?_⟩⟩
  have h1 : ((Q r - n : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
  have h2 : ((n : ℤ) : ZMod p) = y := by
    rw [(ZMod.intCast_eq_intCast_iff n (y.val : ℤ) p).mpr hnm]; simp
  push_cast at h1
  rw [← Q_cast p hp r, ← h2]; linear_combination h1

end Weyl
