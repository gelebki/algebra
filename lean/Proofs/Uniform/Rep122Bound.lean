import Proofs.Uniform.Ternary445

/-!
# Bounded `(1,2,2)` representations: `m ≡ 2 (mod 24)` ⇒ `m = x² + 2y² + 2z²` with `2x² ≤ m`

Three-square vectors `(x, p, q)` of `m` with `x` even and `p, q` odd correspond to `m = x² + 2y² + 2z²`
(`p = y + z`, `q = y − z`).  **Descent** on `|x|` with `R = [[1,2,2],[2,1,-2],[2,-2,1]]/3` after signs on `p, q`:
if `2x² > m` (i.e. `p² + q² < x²`) and `x > 0`, one of the signed sums `s ∈ {|p|−|q|, |q|−|p|, −|p|−|q|}` satisfies
`x ≡ s (mod 3)` whenever `m ≡ 2 (mod 3)` (`zmod3_step`), and `s < x`, `s > −2x`; the image has even coordinate
`(x + 2s)/3` with `|·| < x`, and the same parities.  Invariant: norm `m`, parities (even, odd, odd);
measure: `|x|`.
-/

namespace Tetrahedral

open Simplex

lemma zmod3_step : ∀ x A B : ZMod 3, x ^ 2 + A ^ 2 + B ^ 2 = 2 →
    x - (A - B) = 0 ∨ x - (B - A) = 0 ∨ x - (-A - B) = 0 := by decide

/-- One descent step. -/
lemma step122 (X P Q : ℤ) (hX : 0 < X) (hlt : P ^ 2 + Q ^ 2 < X ^ 2) (h3 : 3 ∣ X - P - Q) (hs : P + Q < X)
    (hXe : X % 2 = 0) (hP : P % 2 = 1) (hQ : Q % 2 = 1) :
    ∃ x' p' q' : ℤ, x' ^ 2 + p' ^ 2 + q' ^ 2 = X ^ 2 + P ^ 2 + Q ^ 2 ∧ x' % 2 = 0 ∧ p' % 2 = 1 ∧ q' % 2 = 1 ∧
      x'.natAbs < X.natAbs := by
  obtain ⟨k, hk⟩ := h3
  have hX' : X = 3 * k + P + Q := by linarith
  have hlow : -(2 * X) < P + Q := by nlinarith [sq_nonneg (P - Q)]
  refine ⟨k + P + Q, 2 * k + P, 2 * k + Q, by rw [hX']; ring, by omega, by omega, by omega, ?_⟩
  have h1 : -X < k + P + Q := by linarith
  have h2 : k + P + Q < X := by linarith
  omega

lemma sq_le_of_abs (A x : ℤ) (hA : 0 ≤ A) (hx : 0 < x) (h : A ^ 2 < x ^ 2) : A < x := by nlinarith

/-- **Descent.** -/
lemma descent122 (m : ℤ) (h3 : m % 3 = 2) : ∀ k : ℕ, ∀ x p q : ℤ, x.natAbs = k → x ^ 2 + p ^ 2 + q ^ 2 = m →
    x % 2 = 0 → p % 2 = 1 → q % 2 = 1 →
    ∃ x' p' q' : ℤ, x' ^ 2 + p' ^ 2 + q' ^ 2 = m ∧ x' % 2 = 0 ∧ p' % 2 = 1 ∧ q' % 2 = 1 ∧ 2 * x' ^ 2 ≤ m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x p q hk h hx hp hq
    by_cases hb : 2 * x ^ 2 ≤ m
    · exact ⟨x, p, q, h, hx, hp, hq, hb⟩
    push_neg at hb
    set X : ℤ := |x| with hXdef
    set A : ℤ := |p| with hAdef
    set B : ℤ := |q| with hBdef
    have hX2 : X ^ 2 = x ^ 2 := sq_abs x
    have hA2 : A ^ 2 = p ^ 2 := sq_abs p
    have hB2 : B ^ 2 = q ^ 2 := sq_abs q
    have hA0 : 0 ≤ A := abs_nonneg p
    have hB0 : 0 ≤ B := abs_nonneg q
    have hXp : 0 < X := by
      rcases (abs_nonneg x).lt_or_eq with e | e
      · exact e
      · exfalso; have : x = 0 := abs_eq_zero.mp e.symm
        subst this; nlinarith [sq_nonneg p, sq_nonneg q]
    have hlt : A ^ 2 + B ^ 2 < X ^ 2 := by nlinarith
    have hXe : X % 2 = 0 := by rw [hXdef]; rcases abs_choice x with e | e <;> rw [e] <;> omega
    have hAo : A % 2 = 1 := by rw [hAdef]; rcases abs_choice p with e | e <;> rw [e] <;> omega
    have hBo : B % 2 = 1 := by rw [hBdef]; rcases abs_choice q with e | e <;> rw [e] <;> omega
    have hAX := sq_le_of_abs A X hA0 hXp (by nlinarith)
    have hBX := sq_le_of_abs B X hB0 hXp (by nlinarith)
    have hm3 : (X : ZMod 3) ^ 2 + (A : ZMod 3) ^ 2 + (B : ZMod 3) ^ 2 = 2 := by
      have e : X ^ 2 + A ^ 2 + B ^ 2 = m := by rw [hX2, hA2, hB2]; exact h
      have : (3 : ℤ) ∣ X ^ 2 + A ^ 2 + B ^ 2 - 2 := by rw [e]; omega
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr this
      push_cast at this; linear_combination this
    have hn : ∀ P Q : ℤ, P ^ 2 = A ^ 2 → Q ^ 2 = B ^ 2 → P % 2 = 1 → Q % 2 = 1 →
        ((X : ZMod 3) - (P + Q) = 0) → P + Q < X →
        ∃ x' p' q' : ℤ, x' ^ 2 + p' ^ 2 + q' ^ 2 = m ∧ x' % 2 = 0 ∧ p' % 2 = 1 ∧ q' % 2 = 1 ∧ 2 * x' ^ 2 ≤ m := by
      intro P Q hP hQ hPo hQo hz hs
      have h3' : (3 : ℤ) ∣ X - P - Q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; linear_combination hz)
      obtain ⟨x', p', q', hn', hx', hp', hq', hlt'⟩ := step122 X P Q hXp (by rw [hP, hQ]; exact hlt) h3' hs hXe hPo hQo
      have hk' : x'.natAbs < k := by
        rw [← hk]; have : X.natAbs = x.natAbs := by rw [hXdef]; exact Int.natAbs_abs x
        omega
      exact ih _ hk' x' p' q' rfl (by rw [hn', hP, hQ, hX2, hA2, hB2]; exact h) hx' hp' hq'
    rcases zmod3_step _ _ _ hm3 with e | e | e
    · exact hn A (-B) rfl (by ring) hAo (by omega) (by push_cast; linear_combination e) (by linarith)
    · exact hn (-A) B (by ring) rfl (by omega) hBo (by push_cast; linear_combination e) (by linarith)
    · exact hn (-A) (-B) (by ring) (by ring) (by omega) (by omega) (by push_cast; linear_combination e) (by linarith)

lemma int_sq_mod4 (x : ℤ) : (x % 2 = 0 → x ^ 2 % 4 = 0) ∧ (x % 2 = 1 → x ^ 2 % 4 = 1) := by
  constructor
  · intro h; obtain ⟨u, rfl⟩ : 2 ∣ x := by omega
    rw [show (2 * u) ^ 2 = 4 * u ^ 2 by ring]; omega
  · intro h; obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
    rw [show (2 * u + 1) ^ 2 = 4 * (u ^ 2 + u) + 1 by ring]; omega

/-- **Bounded `(1,2,2)` representation.** -/
theorem rep122_bound (m : ℕ) (h24 : m % 24 = 2) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = m ∧ 2 * x ^ 2 ≤ m := by
  have hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7) := by
    intro e l he
    rcases e with _ | e
    · simp at he; omega
    · have : 4 ∣ m := ⟨4 ^ e * (8 * l + 7), by rw [he]; ring⟩
      omega
  obtain ⟨a, b, c, habc⟩ := ThreeSquares.legendre m hne
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = m := by exact_mod_cast habc
  have hm3 : (m : ℤ) % 3 = 2 := by omega
  have hm4 : (m : ℤ) % 4 = 2 := by omega
  have finish : ∀ x p q : ℤ, x ^ 2 + p ^ 2 + q ^ 2 = m → x % 2 = 0 → p % 2 = 1 → q % 2 = 1 →
      ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = m ∧ 2 * x ^ 2 ≤ m := by
    intro x p q h hx hp hq
    obtain ⟨x', p', q', h', hx', hp', hq', hb⟩ := descent122 m hm3 _ x p q rfl h hx hp hq
    obtain ⟨y, hy⟩ : ∃ y, p' + q' = 2 * y := ⟨(p' + q') / 2, by omega⟩
    exact ⟨x', y, y - q', by linear_combination h' - (2 * y - q' + p') * hy, hb⟩
  have pa := int_sq_mod4 a; have pb := int_sq_mod4 b; have pc := int_sq_mod4 c
  have za : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = m := hz
  rcases Int.emod_two_eq_zero_or_one (a : ℤ) with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one (b : ℤ) with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one (c : ℤ) with hc | hc
  all_goals first
    | (exfalso; have := pa.1 ha; have := pb.1 hb; have := pc.1 hc; omega)
    | (exfalso; have := pa.2 ha; have := pb.2 hb; have := pc.2 hc; omega)
    | (exfalso; have := pa.1 ha; have := pb.1 hb; have := pc.2 hc; omega)
    | (exfalso; have := pa.1 ha; have := pb.2 hb; have := pc.1 hc; omega)
    | (exfalso; have := pa.2 ha; have := pb.1 hb; have := pc.1 hc; omega)
    | exact finish a b c hz ha hb hc
    | exact finish b a c (by linear_combination hz) hb ha hc
    | exact finish c a b (by linear_combination hz) hc ha hb

/-- **Rule (1,2,2), class `2 mod 24`, cap `2H²`.** Centres `H, 2H, 2H`; `3r + 5H = 17H³ + 3Hm`. -/
theorem six_rule_122_mod24 (H m r : ℕ) (hr : 3 * r + 5 * H = 17 * H ^ 3 + 3 * H * m) (hm : m ≤ 2 * H ^ 2)
    (h24 : m % 24 = 2) : SumOfAtMost 3 6 r := by
  obtain ⟨x, y, z, hxyz, hx⟩ := rep122_bound m h24
  have hmz : (m : ℤ) ≤ 2 * (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 1 2 2 x y z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' x _ (by push_cast; nlinarith)
  · exact natAbs_le_of_sq' y _ (by push_cast; nlinarith [sq_nonneg x, sq_nonneg z])
  · exact natAbs_le_of_sq' z _ (by push_cast; nlinarith [sq_nonneg x, sq_nonneg y])
  · have hrz : (3 * r + 5 * H : ℤ) = 17 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hxyz

end Tetrahedral

#print axioms Tetrahedral.rep122_bound
#print axioms Tetrahedral.six_rule_122_mod24
