import Proofs.Uniform.Rule456

/-!
# A locally complete six-term window: `(1,2,3)` at `H` together with `(1,1,1)` at `2H`

`rep_123`: if `6m ≠ 4^e(8l+7)`, then `m = x² + 2y² + 3z²`. Proof: `rep_112` gives `3m = A² + B² + 2C²`.
Mod 3 we may assume `3 ∣ B` and `A ≡ C`. Put `x = (A+2C)/3`, `y = (A−C)/3`, `z = B/3`. The identity
`(x+2y)² + 2(x−y)² + (3z)² = 3(x² + 2y² + 3z²)` finishes it.

`six_window_123` (**no residue hypothesis**): let `H = 2^h` with `h ≥ 1`, `H ∣ r`, and
`12H³ ≤ r + 2H ≤ 13H³`. Then `r` is a sum of at most six tetrahedral numbers.
Write `r = Hs` and `m = s + 2 − 12H² ∈ [0, H²]`.
* If `6m` is not exceptional, use centres `(H, 2H, 3H)`, since `r = 12H³ − 2H + Hm`.
* Otherwise `m = 2x` with `0 < x ≤ H²/2`, and `3x = 4^e(8l+7)`, so `x = 4^e w` with `w ≡ 5 (mod 8)` and
  `e ≤ h − 1`. Then `M = x + 2H² = 4^e(w + 2^(2h+1−2e))` has odd part `≡ 5 (mod 8)`, so it is not
  exceptional. Also `r = 6Q(2H) + 2H·M` with `M ≤ 4H²`; this is the equal-centre rule at `2H`.
-/

namespace Tetrahedral

open Simplex

lemma zmod3_123 : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 + 2 * c ^ 2 = 0 →
    (b = 0 ∧ a = c) ∨ (b = 0 ∧ a = -c) ∨ (a = 0 ∧ b = c) ∨ (a = 0 ∧ b = -c) := by decide

lemma fin123 (A B C : ℤ) (m : ℕ) (h : A ^ 2 + B ^ 2 + 2 * C ^ 2 = 3 * m) (hB : 3 ∣ B) (h3 : 3 ∣ A - C) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = m := by
  obtain ⟨z, hz⟩ := hB
  obtain ⟨y, hy⟩ := h3
  refine ⟨y + C, y, z, ?_⟩
  have hA : A = 3 * y + C := by linarith
  subst hA hz
  nlinarith

theorem rep_123 (m : ℕ) (h6 : NotExc (6 * m)) : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = m := by
  obtain ⟨A, B, C, h⟩ := rep_112 (3 * m) (by rw [show 2 * (3 * m) = 6 * m by ring]; exact h6)
  push_cast at h
  have hz3 : (A : ZMod 3) ^ 2 + (B : ZMod 3) ^ 2 + 2 * (C : ZMod 3) ^ 2 = 0 := by
    have := congrArg (fun t : ℤ => (t : ZMod 3)) h
    push_cast at this; rw [this, show (3 : ZMod 3) = 0 from rfl, zero_mul]
  have t3 : ∀ s : ℤ, (s : ZMod 3) = 0 → (3 : ℤ) ∣ s := fun s hs =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp hs
  have t3' : ∀ s t : ℤ, (s : ZMod 3) = t → (3 : ℤ) ∣ s - t := fun s t hs => by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub t s 3).mp hs.symm
  rcases zmod3_123 _ _ _ hz3 with ⟨hb, hac⟩ | ⟨hb, hac⟩ | ⟨ha, hbc⟩ | ⟨ha, hbc⟩
  · exact fin123 A B C m h (t3 _ hb) (t3' _ _ hac)
  · exact fin123 A B (-C) m (by rw [← h]; ring) (t3 _ hb) (t3' _ _ (by push_cast; exact hac))
  · exact fin123 B A C m (by rw [← h]; ring) (t3 _ ha) (t3' _ _ hbc)
  · exact fin123 B A (-C) m (by rw [← h]; ring) (t3 _ ha) (t3' _ _ (by push_cast; exact hbc))

/-- `4^e · w` with `w ≡ 1, 3, 5 (mod 8)` is not exceptional. -/
lemma notExc_pow4_mul (e w : ℕ) (hw : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5) : NotExc (4 ^ e * w) := by
  induction e with
  | zero =>
    intro f l h
    rcases f with _ | f
    · simp at h; omega
    · have : 2 ∣ w := ⟨2 * 4 ^ f * (8 * l + 7), by simp at h; rw [h, pow_succ]; ring⟩
      omega
  | succ e ih =>
    intro f l h
    rcases f with _ | f
    · have : 2 ∣ 8 * l + 7 := ⟨2 * 4 ^ e * w, by simp at h; rw [← h, pow_succ]; ring⟩
      omega
    · apply ih f l
      rw [pow_succ, pow_succ] at h
      have : 4 * (4 ^ e * w) = 4 * (4 ^ f * (8 * l + 7)) := by linarith
      omega

lemma six_mul_notExc_odd (m : ℕ) (hm : m % 2 = 1) : NotExc (6 * m) := by
  intro e l h
  rcases e with _ | e
  · simp at h; omega
  · rw [pow_succ] at h
    have : 4 ∣ 6 * m := ⟨4 ^ e * (8 * l + 7), by rw [h]; ring⟩
    omega

/-- The key 2-adic step: if `3x` is exceptional and `0 < x ≤ 2^(2h−1)`, then `x + 2^(2h+1)` is not. -/
lemma notExc_shift (h x : ℕ) (hh : 1 ≤ h) (hx : x ≤ 2 ^ (2 * h - 1)) (hexc : ¬ NotExc (3 * x)) :
    NotExc (x + 2 ^ (2 * h + 1)) := by
  unfold NotExc at hexc; push_neg at hexc
  obtain ⟨e, l, he⟩ := hexc
  -- x = 4^e w with 3w = 8l + 7
  have h4 : 4 ^ e ∣ x := by
    have : 4 ^ e ∣ 3 * x := ⟨_, he⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_left e (by norm_num : Nat.Coprime 4 3)) this)
  obtain ⟨w, hw⟩ := h4
  have hw3 : 3 * w = 8 * l + 7 := by
    have hpos : 0 < 4 ^ e := by positivity
    have : 4 ^ e * (3 * w) = 4 ^ e * (8 * l + 7) := by rw [← he, hw]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hw0 : 0 < w := by omega
  -- e ≤ h - 1
  have he' : 2 * e ≤ 2 * h - 1 := by
    have : 2 ^ (2 * e) ≤ 2 ^ (2 * h - 1) := by
      calc 2 ^ (2 * e) = 4 ^ e := by rw [pow_mul]; norm_num
        _ ≤ 4 ^ e * w := Nat.le_mul_of_pos_right _ hw0
        _ ≤ _ := by rw [← hw]; exact hx
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hsplit : x + 2 ^ (2 * h + 1) = 4 ^ e * (w + 8 * 2 ^ (2 * h - 2 - 2 * e)) := by
    rw [hw, mul_add]; congr 1
    rw [show (4 : ℕ) ^ e = 2 ^ (2 * e) by rw [pow_mul]; norm_num, show (8 : ℕ) = 2 ^ 3 by norm_num,
      ← pow_add, ← pow_add]
    congr 1; omega
  rw [hsplit]
  exact notExc_pow4_mul e _ (by omega)

/-- **Locally complete window.** No residue hypothesis. -/
theorem six_window_123 (h r : ℕ) (hh : 1 ≤ h) (hdiv : 2 ^ h ∣ r)
    (hlo : 12 * (2 ^ h) ^ 3 ≤ r + 2 * 2 ^ h) (hhi : r + 2 * 2 ^ h ≤ 13 * (2 ^ h) ^ 3) :
    SumOfAtMost 3 6 r := by
  set H := 2 ^ h with hH
  have hH0 : 0 < H := by positivity
  obtain ⟨s, rfl⟩ := hdiv
  have hs1 : 12 * H ^ 2 ≤ s + 2 := by
    have : H * (12 * H ^ 2) ≤ H * (s + 2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hH0
  have hs2 : s + 2 ≤ 13 * H ^ 2 := by
    have : H * (s + 2) ≤ H * (13 * H ^ 2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hH0
  set m := s + 2 - 12 * H ^ 2 with hm
  have hmH : m ≤ H ^ 2 := by omega
  have hrm : (H * s : ℤ) = 12 * (H : ℤ) ^ 3 - 2 * H + H * m := by
    have : (m : ℤ) = s + 2 - 12 * H ^ 2 := by rw [hm]; push_cast [hs1]; ring
    rw [this]; ring
  by_cases h6 : NotExc (6 * m)
  · obtain ⟨x, y, z, hxyz⟩ := rep_123 m h6
    have hmz : (m : ℤ) ≤ (H : ℤ) ^ 2 := by exact_mod_cast hmH
    have hx2 := sq_nonneg x; have hy2 := sq_nonneg y; have hz2 := sq_nonneg z
    have bx : x.natAbs ≤ 1 * H := by
      have : x ^ 2 ≤ ((1 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
      have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
    have by' : y.natAbs ≤ 2 * H := by
      have : y ^ 2 ≤ ((2 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
      have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
    have bz : z.natAbs ≤ 3 * H := by
      have : z ^ 2 ≤ ((3 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
      have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
    refine six_of_centres (H * s) H 1 2 3 x y z bx by' bz ?_
    push_cast; rw [hrm, ← hxyz]; ring
  · -- m is even, m = 2x
    have hmeven : m % 2 = 0 := by
      by_contra hc; exact h6 (six_mul_notExc_odd m (by omega))
    obtain ⟨x, hx⟩ : ∃ x, m = 2 * x := ⟨m / 2, by omega⟩
    have hx3 : ¬ NotExc (3 * x) := by
      intro hn; apply h6
      rw [hx, show 6 * (2 * x) = 4 ^ 1 * (3 * x) by ring]
      intro f l hf
      rcases f with _ | f
      · simp at hf; omega
      · apply hn f l
        have : 4 * (3 * x) = 4 * (4 ^ f * (8 * l + 7)) := by
          have e1 : 4 ^ 1 * (3 * x) = 4 * (3 * x) := by ring
          rw [← e1, hf, pow_succ]; ring
        omega
    have hH2 : H ^ 2 = 2 ^ (2 * h) := by rw [hH, ← pow_mul, mul_comm]
    have hxle : x ≤ 2 ^ (2 * h - 1) := by
      have : 2 * x ≤ 2 * 2 ^ (2 * h - 1) := by
        rw [← pow_succ', show 2 * h - 1 + 1 = 2 * h by omega, ← hH2]; omega
      omega
    have hM := notExc_shift h x hh hxle hx3
    have hM' : x + 2 ^ (2 * h + 1) = x + 2 * H ^ 2 := by rw [hH2, pow_succ]; ring
    rw [hM'] at hM
    refine six_of_divisor (H * s) (2 * H) (x + 2 * H ^ 2) (by nlinarith) hM ?_
    have h6t := six_mul_tet_int (2 * H)
    have : ((H * s : ℕ) : ℤ) = 6 * (tet (2 * H) : ℤ) + (2 * H : ℤ) * ((x : ℤ) + 2 * H ^ 2) := by
      push_cast at h6t ⊢
      rw [h6t]
      have : (m : ℤ) = 2 * x := by exact_mod_cast hx
      linear_combination hrm + (H : ℤ) * this
    exact_mod_cast this

lemma tet_val (k v : ℕ) (h : (6 * v + k : ℤ) = (k : ℤ) ^ 3) : tet k = v := by
  have h6 := six_mul_tet_int k
  have : (tet k : ℤ) = v := by linarith
  exact_mod_cast this

/-- The construction-gap integer `n₀ > B` (`D = 2^30`): no proved rule fires at any dyadic or
`{2,3}`-smooth selector slot (`research/sevens/strip/fail_big.py`). It is nevertheless seven, via an equal-centre
certificate at the non-smooth scale `H = 13508199`, `k = 18144531072`, `M = 53710150433395`. -/
theorem seven_gap_n0 : SumOfAtMost 3 7 995602543121835306865925527701 := by
  have hk := tet_val 18144531072 995602539931447380134696325696 (by norm_num)
  have hH := tet_val 13508199 410810087726165549400 (by norm_num)
  have h6 := six_of_divisor 3190387926731229202005 13508199 53710150433395 (by norm_num)
    (notExc_of_mod8_G _ (by norm_num)) (by rw [hH])
  have := seven_of_six_add _ 18144531072 h6
  rwa [hk] at this

end Tetrahedral
