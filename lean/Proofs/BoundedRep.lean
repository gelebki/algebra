import Proofs.Template

/-!
# A bounded representation lemma for `x² + 2y² + 2z²`, and the repair of REPORT17's hole

* **`bounded_rep122`:** let `M = X² + U² + V²` be any three-square representation (Legendre supplies one whenever
  `M ≢ 4ˢ(8t + 7)`; in particular for every `M ≡ 2 (mod 4)`). If `M ≡ 2 (mod 4)`, `M ≢ 1 (mod 3)` and
  `2M ≤ 3H²`, then `M = x² + 2y² + 2z²` with `|x| ≤ H` and `|y|, |z| ≤ 2H`.

  Proof:
  1. Exactly one coordinate is even (`two_odd_of_mod4`).
  2. If `|X| ≤ H`, take `x = X`, `y, z = (U ± V)/2` (`small_case`).
  3. Otherwise choose signs with `3 ∣ X ± U ± V` (`signs3`; impossible exactly when `M ≡ 1 (mod 3)`). Reflect in
     `(1,1,1)`: subtract `2S/3` from each coordinate (`reflect_case`). This preserves the sum of squares and the
     parities, and `|X′| ≤ H` follows from `3(|X| − H)(3|X| + H) ≥ 0`.
* **`seven_of_template_box`:** the template reduction with explicit box hypotheses instead of `M ≤ m³h²`.
* **`seven_of_122_extended`:** row `(1,2,2)` with the extended window `2M ≤ 3H²`, `M ≡ 2 (mod 4)`,
  `M ≢ 1 (mod 3)`, given a three-square representation of `M`.
-/

namespace Weyl

open Simplex

lemma two_odd_of_mod4 (M a b c : ℤ) (h : M = a ^ 2 + b ^ 2 + c ^ 2) (h4 : M % 4 = 2) :
    ∃ X U V : ℤ, M = X ^ 2 + U ^ 2 + V ^ 2 ∧ Even X ∧ Odd U ∧ Odd V := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb <;>
    rcases Int.even_or_odd c with hc | hc
  · exfalso; obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb; obtain ⟨r, hr⟩ := hc; subst hp hq hr
    have : M = 4 * (p ^ 2 + q ^ 2 + r ^ 2) := by rw [h]; ring
    omega
  · exfalso; obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb; obtain ⟨r, hr⟩ := hc; subst hp hq hr
    have : M = 4 * (p ^ 2 + q ^ 2 + r ^ 2 + r) + 1 := by rw [h]; ring
    omega
  · exfalso; obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb; obtain ⟨r, hr⟩ := hc; subst hp hq hr
    have : M = 4 * (p ^ 2 + q ^ 2 + q + r ^ 2) + 1 := by rw [h]; ring
    omega
  · exact ⟨a, b, c, h, ha, hb, hc⟩
  · exfalso; obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb; obtain ⟨r, hr⟩ := hc; subst hp hq hr
    have : M = 4 * (p ^ 2 + p + q ^ 2 + r ^ 2) + 1 := by rw [h]; ring
    omega
  · exact ⟨b, a, c, by rw [h]; ring, hb, ha, hc⟩
  · exact ⟨c, a, b, by rw [h]; ring, hc, ha, hb⟩
  · exfalso; obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb; obtain ⟨r, hr⟩ := hc; subst hp hq hr
    have : M = 4 * (p ^ 2 + p + q ^ 2 + q + r ^ 2 + r) + 3 := by rw [h]; ring
    omega

lemma abs_le_of_sq_le {a H : ℤ} (hH : 0 ≤ H) (h : a ^ 2 ≤ H ^ 2) : |a| ≤ H := by
  have := sq_le_sq.mp h; rwa [abs_of_nonneg hH] at this

lemma small_case (M H X U V : ℤ) (hH : 0 ≤ H) (hM : M = X ^ 2 + U ^ 2 + V ^ 2) (hU : Odd U) (hV : Odd V)
    (hX : |X| ≤ H) (hMH : 2 * M ≤ 3 * H ^ 2) :
    ∃ x y z : ℤ, M = x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 ∧ |x| ≤ H ∧ |y| ≤ 2 * H ∧ |z| ≤ 2 * H := by
  obtain ⟨u, hu⟩ := hU; obtain ⟨v, hv⟩ := hV
  have key : M = X ^ 2 + 2 * (u + v + 1) ^ 2 + 2 * (u - v) ^ 2 := by rw [hM, hu, hv]; ring
  refine ⟨X, u + v + 1, u - v, key, hX, ?_, ?_⟩
  · apply abs_le_of_sq_le (by linarith)
    nlinarith [sq_nonneg X, sq_nonneg (u - v)]
  · apply abs_le_of_sq_le (by linarith)
    nlinarith [sq_nonneg X, sq_nonneg (u + v + 1)]

/-- Sign choice modulo 3 (decided on `ZMod 3`). -/
lemma signs3_zmod : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 + c ^ 2 ≠ 1 →
    (a + b + c = 0 ∨ a + b - c = 0 ∨ a - b + c = 0 ∨ a - b - c = 0) := by decide

lemma signs3 (X U V : ℤ) (h : (X ^ 2 + U ^ 2 + V ^ 2) % 3 ≠ 1) :
    3 ∣ X + U + V ∨ 3 ∣ X + U - V ∨ 3 ∣ X - U + V ∨ 3 ∣ X - U - V := by
  have hz : ((X : ZMod 3)) ^ 2 + (U : ZMod 3) ^ 2 + (V : ZMod 3) ^ 2 ≠ 1 := by
    intro he
    have : ((X ^ 2 + U ^ 2 + V ^ 2 - 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [he]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    generalize X ^ 2 + U ^ 2 + V ^ 2 = T at h this
    omega
  have cast : ∀ w : ℤ, ((w : ZMod 3) = 0) → (3 : ℤ) ∣ w := fun w hw => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd w 3).mp hw; exact_mod_cast this
  rcases signs3_zmod _ _ _ hz with e | e | e | e
  · left; exact cast _ (by push_cast; exact e)
  · right; left; exact cast _ (by push_cast; exact e)
  · right; right; left; exact cast _ (by push_cast; exact e)
  · right; right; right; exact cast _ (by push_cast; exact e)

lemma reflect_case (M H X U V : ℤ) (hH : 0 ≤ H) (hM : M = X ^ 2 + U ^ 2 + V ^ 2) (_hX : Even X) (hU : Odd U)
    (hV : Odd V) (h3 : 3 ∣ X + U + V) (hbig : H < |X|) (hMH : 2 * M ≤ 3 * H ^ 2) :
    ∃ x y z : ℤ, M = x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 ∧ |x| ≤ H ∧ |y| ≤ 2 * H ∧ |z| ≤ 2 * H := by
  obtain ⟨s, hs⟩ := h3
  -- new coordinates
  set X1 := X - 2 * s; set U1 := U - 2 * s; set V1 := V - 2 * s
  have hM1 : M = X1 ^ 2 + U1 ^ 2 + V1 ^ 2 := by
    simp only [X1, U1, V1]; rw [hM]; linear_combination (4 * s) * hs
  have hU1 : Odd U1 := by simp only [U1]; exact hU.sub_even ⟨s, by ring⟩
  have hV1 : Odd V1 := by simp only [V1]; exact hV.sub_even ⟨s, by ring⟩
  -- the size bound
  have ha0 : 0 ≤ |X| := abs_nonneg X
  have hXsq : |X| ^ 2 = X ^ 2 := sq_abs X
  have hUV : (U + V) ^ 2 ≤ 2 * (U ^ 2 + V ^ 2) := by nlinarith [sq_nonneg (U - V)]
  have hb2 : 4 * (U + V) ^ 2 ≤ (3 * H - |X|) ^ 2 := by
    have hfac : 0 ≤ 3 * (|X| - H) * (3 * |X| + H) := by
      apply mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    nlinarith
  have h3H : 0 ≤ 3 * H - |X| := by
    by_contra hc; push Not at hc
    have : (3 * H) ^ 2 < |X| ^ 2 := by nlinarith
    nlinarith [sq_nonneg U, sq_nonneg V]
  have hb : 2 * |U + V| ≤ 3 * H - |X| := by
    have : (2 * |U + V|) ^ 2 ≤ (3 * H - |X|) ^ 2 := by rw [mul_pow, sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) h3H (by norm_num)).mp this
  have h3X1 : 3 * X1 = X - 2 * (U + V) := by simp only [X1]; linear_combination (2 : ℤ) * hs
  have hX1 : |X1| ≤ H := by
    have : |3 * X1| ≤ 3 * H := by
      rw [h3X1]
      calc |X - 2 * (U + V)| ≤ |X| + |2 * (U + V)| := abs_sub _ _
        _ = |X| + 2 * |U + V| := by rw [abs_mul]; norm_num
        _ ≤ 3 * H := by linarith
    rw [abs_mul] at this; norm_num at this; linarith
  exact small_case M H X1 U1 V1 hH hM1 hU1 hV1 hX1 hMH

/-- **The bounded representation lemma.** -/
theorem bounded_rep122 (M H a b c : ℤ) (hH : 0 ≤ H) (hrep : M = a ^ 2 + b ^ 2 + c ^ 2) (h4 : M % 4 = 2)
    (h3 : M % 3 ≠ 1) (hMH : 2 * M ≤ 3 * H ^ 2) :
    ∃ x y z : ℤ, M = x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 ∧ |x| ≤ H ∧ |y| ≤ 2 * H ∧ |z| ≤ 2 * H := by
  obtain ⟨X, U, V, hM, hX, hU, hV⟩ := two_odd_of_mod4 M a b c hrep h4
  by_cases hs : |X| ≤ H
  · exact small_case M H X U V hH hM hU hV hs hMH
  push Not at hs
  have h3' : (X ^ 2 + U ^ 2 + V ^ 2) % 3 ≠ 1 := by rw [← hM]; exact h3
  rcases signs3 X U V h3' with d | d | d | d
  · exact reflect_case M H X U V hH hM hX hU hV d hs hMH
  · exact reflect_case M H X U (-V) hH (by rw [hM]; ring) hX hU hV.neg (by simpa [sub_eq_add_neg] using d) hs hMH
  · exact reflect_case M H X (-U) V hH (by rw [hM]; ring) hX hU.neg hV (by simpa [sub_eq_add_neg] using d) hs hMH
  · exact reflect_case M H X (-U) (-V) hH (by rw [hM]; ring) hX hU.neg hV.neg
      (by simpa [sub_eq_add_neg, add_assoc] using d) hs hMH

/-- **Template reduction with an explicit box.** -/
theorem seven_of_template_box (n r h a b c : ℕ) (R M x y z : ℤ) (hn : (n : ℤ) = Q r + h * R)
    (hR : 3 * R = (h : ℤ) ^ 2 * (a ^ 3 + b ^ 3 + c ^ 3) - (a + b + c) + 3 * M)
    (hrep : M = a * x ^ 2 + b * y ^ 2 + c * z ^ 2)
    (hx : |x| ≤ a * h) (hy : |y| ≤ b * h) (hz : |z| ≤ c * h) : SumOfAtMost 3 7 n := by
  rw [abs_le] at hx hy hz
  set ah : ℤ := (a : ℤ) * h; set bh : ℤ := (b : ℤ) * h; set ch : ℤ := (c : ℤ) * h
  have e1 := pair_even ah x; have e2 := pair_even bh y; have e3 := pair_even ch z
  have q1 := six_Q ah; have q2 := six_Q bh; have q3 := six_Q ch
  have := Tetrahedral.sumOfAtMost_of_tets
    [r, (ah + x).toNat, (ah - x).toNat, (bh + y).toNat, (bh - y).toNat, (ch + z).toNat, (ch - z).toNat] n ?_
  · simpa using this
  have hz' : ((([r, (ah + x).toNat, (ah - x).toNat, (bh + y).toNat, (bh - y).toNat, (ch + z).toNat,
      (ch - z).toNat].map Tetrahedral.tet).sum : ℕ) : ℤ) = n := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [tet_eq_Q', Int.toNat_of_nonneg (show (0 : ℤ) ≤ ah + x by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ ah - x by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ bh + y by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ bh - y by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ ch + z by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ ch - z by linarith)]
    have key : 3 * ((h : ℤ) * R) = 3 * ((Q ah + Q ah) + (Q bh + Q bh) + (Q ch + Q ch) + h * M) := by
      have : 3 * ((h : ℤ) * R) = h * (3 * R) := by ring
      rw [this, hR]; simp only [ah, bh, ch] at q1 q2 q3; linear_combination (-1 : ℤ) * q1 - q2 - q3
    rw [hn]
    have hhR : (h : ℤ) * R = (Q ah + Q ah) + (Q bh + Q bh) + (Q ch + Q ch) + h * M := by linarith
    rw [hhR, hrep]
    linear_combination e1 + e2 + e3
  exact_mod_cast hz'

/-- **Row (1,2,2) with the extended window `2M ≤ 3H²`** (the repair shot of REPORT17's hole). The three-square
representation of `M` is a hypothesis, supplied by Legendre's theorem. -/
theorem seven_of_122_extended (n r H : ℕ) (R M a b c : ℤ) (hn : (n : ℤ) = Q r + H * R)
    (hR : 3 * R = 17 * (H : ℤ) ^ 2 - 5 + 3 * M) (hrep : M = a ^ 2 + b ^ 2 + c ^ 2) (h4 : M % 4 = 2)
    (h3 : M % 3 ≠ 1) (hMH : 2 * M ≤ 3 * (H : ℤ) ^ 2) : SumOfAtMost 3 7 n := by
  obtain ⟨x, y, z, hxyz, hx, hy, hz⟩ := bounded_rep122 M H a b c (by positivity) hrep h4 h3 hMH
  refine seven_of_template_box n r H 1 2 2 R M x y z hn (by rw [hR]; push_cast; ring) (by rw [hxyz]; push_cast; ring)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

end Weyl
