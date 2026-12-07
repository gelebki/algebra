import Mathlib

/-!
# Stop rule for fixed denominators

Let `v ∈ ℤ³` with `v·v = M`, and let `p` be a prime with `−M` a nonsquare mod `p`. Then no rational orthogonal matrix
`B/d` (with `BBᵀ = d²I`, `p ∣ d`, and `B` not `≡ 0 (mod p)`) maps `v` to an integral vector.

* **`isotropic_perp_square`** (any field): if `b·b = 0`, `b·v = 0`, `v·v = M` and `b ≠ 0`, then `−M` is a square.
  Put `c = b × v`. Then `b × c = (b·v)b − (b·b)v = 0`, so `c = λb`. Also `c × v = (b·v)v − (v·v)b = −Mb`, while
  `c × v = λ(b × v) = λ²b`. Hence `λ² = −M`.
* **`stop_rule`:** mod `p`, a row of `B` that is nonzero mod `p` is isotropic (`p ∣ d`) and orthogonal to `v`
  (integrality), which contradicts `isotropic_perp_square`.
-/

namespace StopRule

variable {F : Type*} [Field F]

lemma perp_square_of_b1 (b1 b2 b3 v1 v2 v3 M : F) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 0)
    (hbv : b1 * v1 + b2 * v2 + b3 * v3 = 0) (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = M) (h1 : b1 ≠ 0) :
    IsSquare (-M) := by
  -- c = b × v
  set c1 := b2 * v3 - b3 * v2; set c2 := b3 * v1 - b1 * v3; set c3 := b1 * v2 - b2 * v1
  -- b × c = 0 componentwise
  have e3 : b1 * c2 - b2 * c1 = 0 := by
    simp only [c1, c2]; linear_combination (-v3) * hb + b3 * hbv
  have e2 : b3 * c1 - b1 * c3 = 0 := by
    simp only [c1, c3]; linear_combination (-v2) * hb + b2 * hbv
  set lam := c1 / b1
  have hc1 : c1 = lam * b1 := by simp only [lam]; field_simp
  have hc2 : c2 = lam * b2 := by simp only [lam]; field_simp; linear_combination e3
  have hc3 : c3 = lam * b3 := by simp only [lam]; field_simp; linear_combination -e2
  -- first component of c × v : c2 v3 - c3 v2 = -M b1  and  = lam (b2 v3 - b3 v2) = lam c1 = lam^2 b1
  have k1 : c2 * v3 - c3 * v2 = -M * b1 := by
    simp only [c2, c3]; rw [← hv]; linear_combination v1 * hbv
  have k2 : c2 * v3 - c3 * v2 = lam ^ 2 * b1 := by
    rw [hc2, hc3]
    have : lam * b2 * v3 - lam * b3 * v2 = lam * c1 := by simp only [c1]; ring
    rw [this, hc1]; ring
  refine ⟨lam, ?_⟩
  have : (-M) * b1 = (lam * lam) * b1 := by rw [← k1, k2]; ring
  exact mul_right_cancel₀ h1 this

/-- **Isotropic vectors orthogonal to `v` force `−M` to be a square.** -/
theorem isotropic_perp_square (b1 b2 b3 v1 v2 v3 M : F) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 0)
    (hbv : b1 * v1 + b2 * v2 + b3 * v3 = 0) (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = M)
    (hne : b1 ≠ 0 ∨ b2 ≠ 0 ∨ b3 ≠ 0) : IsSquare (-M) := by
  rcases hne with h | h | h
  · exact perp_square_of_b1 b1 b2 b3 v1 v2 v3 M hb hbv hv h
  · exact perp_square_of_b1 b2 b3 b1 v2 v3 v1 M (by linear_combination hb) (by linear_combination hbv)
      (by linear_combination hv) h
  · exact perp_square_of_b1 b3 b1 b2 v3 v1 v2 M (by linear_combination hb) (by linear_combination hbv)
      (by linear_combination hv) h

/-- **Stop rule.** -/
theorem stop_rule (p : ℕ) [Fact p.Prime] (B : Fin 3 → Fin 3 → ℤ) (d : ℤ)
    (hBB : ∀ i, ∑ k, B i k * B i k = d ^ 2) (hpd : (p : ℤ) ∣ d) (i : Fin 3) (hrow : ∃ k, ¬ (p : ℤ) ∣ B i k)
    (v : Fin 3 → ℤ) (M : ℤ) (hv : ∑ k, v k ^ 2 = M) (hint : d ∣ ∑ k, B i k * v k)
    (hns : ¬ IsSquare (-(M : ZMod p))) : False := by
  apply hns
  have cast0 : ∀ z : ℤ, (p : ℤ) ∣ z → ((z : ZMod p)) = 0 := fun z hz =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hz
  have hb : ((B i 0 : ZMod p)) ^ 2 + (B i 1 : ZMod p) ^ 2 + (B i 2 : ZMod p) ^ 2 = 0 := by
    have h := hBB i; rw [Fin.sum_univ_three] at h
    have : ((B i 0 * B i 0 + B i 1 * B i 1 + B i 2 * B i 2 : ℤ) : ZMod p) = 0 := by
      rw [h]; exact cast0 _ (dvd_pow hpd two_ne_zero)
    push_cast at this; linear_combination this
  have hbv : (B i 0 : ZMod p) * (v 0 : ZMod p) + (B i 1 : ZMod p) * (v 1) + (B i 2 : ZMod p) * (v 2) = 0 := by
    have h := hint; rw [Fin.sum_univ_three] at h
    have := cast0 _ (hpd.trans h); push_cast at this; exact this
  have hvM : (v 0 : ZMod p) ^ 2 + (v 1 : ZMod p) ^ 2 + (v 2 : ZMod p) ^ 2 = (M : ZMod p) := by
    rw [← hv, Fin.sum_univ_three]; push_cast; ring
  obtain ⟨k, hk⟩ := hrow
  have hne : (B i 0 : ZMod p) ≠ 0 ∨ (B i 1 : ZMod p) ≠ 0 ∨ (B i 2 : ZMod p) ≠ 0 := by
    by_contra hc; push Not at hc
    apply hk
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      [exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc.1;
       exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc.2.1;
       exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc.2.2]
  exact isotropic_perp_square _ _ _ _ _ _ _ hb hbv hvM hne

end StopRule
