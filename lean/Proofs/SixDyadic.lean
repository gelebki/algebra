import Proofs.PairForm
import Proofs.SevenRange

/-!
# Six tetrahedral numbers from two reflected pairs at a dyadic centre

`Q(x) = (x³ − x)/6` (`Weyl.Q`; `Q k = tet k` for `k : ℕ`).

  `Q(h−s) + Q(h+s) + Q(h−t) + Q(h+t) + Q(a) + Q(b) = 4Q(h) + h(s² + t²) + Q(a) + Q(b)`.

* **`six_of_dyadic`** (soundness): if `n = 4Q(h) + h(s²+t²) + Q(a) + Q(b)` with `|s|, |t| ≤ h` and `a, b ≥ 0`,
  then `n` is a sum of at most six tetrahedral numbers. `h` need not be a power of two.
* **`Q_two_mul_sub`:** `3(Q(2u) − Q(2v)) = (u − v)(4(u² + uv + v²) − 1)`; the second factor is odd.
* **`dyadic_lift`:** for every `R` and `e` there is `0 ≤ u < 2ᵉ` with `2ᵉ ∣ Q(2u) − R`
  (bit lifting; `u ↦ Q(2u)` permutes `ℤ/2ᵉ`).
* **`room`:** for `h = 2ᵉ`, `e ≥ 5`, and `2h³ − h ≤ n ≤ 16h³`, there are `a ≥ 0`, an even `0 ≤ b < 2h` and an
  integer quotient `M` with `0 ≤ M ≤ 2h²` and `n = 4Q(h) + hM + Q(a) + Q(b)`.
* **`Q_shift_two_h`, `dyadic_dvd_shift`, `Q_step_two_h`:** the lift class depends only on `a mod 2h`, and along
  a class the quotient is a cubic in `k` whose steps exceed `h²`: at most two admissible quotients per class.
* **`dyadic_candidate`:** every `n ≥ 65504` has such a candidate at some dyadic `h ≥ 32`
  (the windows `[2h³ − h, 16h³]` for consecutive `h = 2ᵉ` overlap).

What is **not** proved: that some candidate quotient `M` is `s² + t²` with `|s|, |t| ≤ h`.
That single condition is all that separates `dyadic_candidate` from six terms for every `n ≥ 65504`
(`six_of_dyadic`).
-/

namespace Weyl

open Simplex

lemma Q_nonneg_of_nonneg (b : ℤ) (hb : 0 ≤ b) : 0 ≤ Q b := by
  have h6 := six_Q b
  rcases (show b = 0 ∨ 1 ≤ b by omega) with h | h
  · subst h; norm_num [Q]
  · have : 0 ≤ b * (b - 1) * (b + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith

lemma Q_mono_nonneg {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) : Q x ≤ Q y := by
  have h1 := six_Q x; have h2 := six_Q y
  rcases (show y = 0 ∨ 1 ≤ y by omega) with h | h
  · have : x = 0 := by omega
    subst h; subst this; rfl
  · have : 0 ≤ (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by
      apply mul_nonneg (by linarith); nlinarith
    nlinarith

/-- **Soundness.** -/
theorem six_of_dyadic (n h a b : ℕ) (s t : ℤ) (hs : |s| ≤ h) (ht : |t| ≤ h)
    (hn : (n : ℤ) = 4 * Q h + h * (s ^ 2 + t ^ 2) + Q a + Q b) : SumOfAtMost 3 6 n := by
  rw [abs_le] at hs ht
  have e1 := pair_even (h : ℤ) s; have e2 := pair_even (h : ℤ) t
  have := Tetrahedral.sumOfAtMost_of_tets
    [((h : ℤ) + s).toNat, ((h : ℤ) - s).toNat, ((h : ℤ) + t).toNat, ((h : ℤ) - t).toNat, a, b] n ?_
  · simpa using this
  have hz : ((([((h : ℤ) + s).toNat, ((h : ℤ) - s).toNat, ((h : ℤ) + t).toNat, ((h : ℤ) - t).toNat, a, b].map
      Tetrahedral.tet).sum : ℕ) : ℤ) = n := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [tet_eq_Q', Int.toNat_of_nonneg (show (0 : ℤ) ≤ h + s by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ h - s by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ h + t by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ h - t by linarith)]
    rw [hn]; linear_combination e1 + e2
  exact_mod_cast hz

lemma Q_two_mul_sub (u v : ℤ) : 3 * (Q (2 * u) - Q (2 * v)) = (u - v) * (4 * (u ^ 2 + u * v + v ^ 2) - 1) := by
  have h1 := six_Q (2 * u); have h2 := six_Q (2 * v)
  have : 6 * (3 * (Q (2 * u) - Q (2 * v))) = 6 * ((u - v) * (4 * (u ^ 2 + u * v + v ^ 2) - 1)) := by
    linear_combination 3 * h1 - 3 * h2
  linarith

lemma coprime_pow_two_three (e : ℕ) : IsCoprime ((2 : ℤ) ^ e) 3 :=
  IsCoprime.pow_left ⟨-1, 1, by norm_num⟩

/-- **Bit lifting.** -/
theorem dyadic_lift (R : ℤ) (e : ℕ) : ∃ u : ℤ, 0 ≤ u ∧ u < 2 ^ e ∧ (2 : ℤ) ^ e ∣ Q (2 * u) - R := by
  induction e with
  | zero => exact ⟨0, le_refl _, by norm_num, by simp⟩
  | succ e ih =>
    obtain ⟨u, hu0, hu1, k, hk⟩ := ih
    rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨u, hu0, by rw [pow_succ]; linarith [pow_pos (show (0 : ℤ) < 2 by norm_num) e], j, ?_⟩
      rw [hk, hj, pow_succ]; ring
    · refine ⟨u + 2 ^ e, by positivity, by rw [pow_succ]; linarith, ?_⟩
      have hd := Q_two_mul_sub (u + 2 ^ e) u
      have key : (2 : ℤ) ^ (e + 1) ∣ (Q (2 * (u + 2 ^ e)) - R) * 3 := by
        refine ⟨3 * j + 2 * (u ^ 2 + u * (u + 2 ^ e)) + 2 * (u + 2 ^ e) ^ 2 + 1, ?_⟩
        have : (Q (2 * (u + 2 ^ e)) - R) * 3 = 3 * (Q (2 * (u + 2 ^ e)) - Q (2 * u)) + 3 * (Q (2 * u) - R) := by ring
        rw [this, hd, hk, hj, pow_succ]; ring
      exact (coprime_pow_two_three (e + 1)).dvd_of_dvd_mul_right key

/-- **Lift classes are periodic.** `3(Q(a + 2hk) − Q(a)) = hk(3a² + 6ahk + 4h²k² − 1)`. For `h = 2ᵉ` the residue of
`Q(a) mod h` (hence the lifted class of `b`) depends only on `a mod 2h`. -/
lemma Q_shift_two_h (a h k : ℤ) : 3 * (Q (a + 2 * h * k) - Q a) = h * k * (3 * a ^ 2 + 6 * a * h * k + 4 * h ^ 2 * k ^ 2 - 1) := by
  have h1 := six_Q (a + 2 * h * k); have h2 := six_Q a
  have : 6 * (3 * (Q (a + 2 * h * k) - Q a)) = 6 * (h * k * (3 * a ^ 2 + 6 * a * h * k + 4 * h ^ 2 * k ^ 2 - 1)) := by
    linear_combination 3 * h1 - 3 * h2
  linarith

theorem dyadic_dvd_shift (e : ℕ) (a k : ℤ) : (2 : ℤ) ^ e ∣ Q (a + 2 * 2 ^ e * k) - Q a := by
  have key : (2 : ℤ) ^ e ∣ (Q (a + 2 * 2 ^ e * k) - Q a) * 3 := by
    refine ⟨k * (3 * a ^ 2 + 6 * a * 2 ^ e * k + 4 * (2 ^ e) ^ 2 * k ^ 2 - 1), ?_⟩
    rw [mul_comm, Q_shift_two_h]; ring
  exact (coprime_pow_two_three e).dvd_of_dvd_mul_right key

/-- **Steps along a lift class are large.** For `a ≥ 0`, `h ≥ 1`: `3(Q(a + 2h) − Q(a)) ≥ h(4h² − 1)`, so the
quotients `M` along `a, a + 2h, a + 4h, …` (with `b` fixed) drop by more than `h²` per step, and at most two of them
lie in `[0, 2h²]`. -/
lemma Q_step_two_h (a h : ℤ) (ha : 0 ≤ a) (hh : 1 ≤ h) : h * (4 * h ^ 2 - 1) ≤ 3 * (Q (a + 2 * h) - Q a) := by
  have := Q_shift_two_h a h 1
  simp only [mul_one, one_pow] at this
  rw [this]
  have : 0 ≤ h * (3 * a ^ 2 + 6 * a * h) := by positivity
  nlinarith

/-- **Room at one dyadic scale.** -/
theorem room (e : ℕ) (he : 5 ≤ e) (n : ℤ) (hlo : 2 * ((2 : ℤ) ^ e) ^ 3 - 2 ^ e ≤ n)
    (hhi : n ≤ 16 * ((2 : ℤ) ^ e) ^ 3) :
    ∃ a b M : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ b < 2 * 2 ^ e ∧ 2 ∣ b ∧ 0 ≤ M ∧ M ≤ 2 * ((2 : ℤ) ^ e) ^ 2 ∧
      n = 4 * Q (2 ^ e) + 2 ^ e * M + Q a + Q b := by
  set h : ℤ := 2 ^ e with hh
  have h32 : (32 : ℤ) ≤ h := by
    rw [hh]; calc (32 : ℤ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
  have qh := six_Q h; have q2h := six_Q (2 * h)
  have hlo' : 2 * h ^ 3 - h ≤ n := hlo
  have hsum : 4 * Q h + Q (2 * h) = 2 * h ^ 3 - h := by linarith
  set U : ℤ := n - 4 * Q h - Q (2 * h) with hU
  have hU0 : 0 ≤ U := by linarith
  -- the least k with U < Q(k+1); it is at most 5h
  have hex : ∃ k : ℕ, U < Q ((k : ℤ) + 1) := by
    refine ⟨(5 * h).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by linarith)]
    have q5 := six_Q (5 * h + 1)
    have : 6 * U < 6 * Q (5 * h + 1) := by
      rw [q5]; nlinarith [Q_nonneg_of_nonneg (2 * h) (by linarith), Q_nonneg_of_nonneg h (by linarith)]
    linarith
  classical
  let k := Nat.find hex
  have hk : U < Q ((k : ℤ) + 1) := Nat.find_spec hex
  have hk5 : (k : ℤ) ≤ 5 * h := by
    have : k ≤ (5 * h).toNat := Nat.find_min' hex (by
      rw [Int.toNat_of_nonneg (by linarith)]
      have q5 := six_Q (5 * h + 1)
      have : 6 * U < 6 * Q (5 * h + 1) := by
        rw [q5]; nlinarith [Q_nonneg_of_nonneg (2 * h) (by linarith), Q_nonneg_of_nonneg h (by linarith)]
      linarith)
    have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ 5 * h by linarith)
    omega
  have hkU : Q (k : ℤ) ≤ U := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; simpa [Q] using hU0
    · have := Nat.find_min hex (show k - 1 < k by omega)
      push Not at this
      have hc : ((k - 1 : ℕ) : ℤ) + 1 = k := by omega
      rwa [hc] at this
  -- R = n − 4Q(h) − Q(k) lies in [Q(2h), Q(2h) + k(k+1)/2)
  set R : ℤ := n - 4 * Q h - Q k with hR
  have hstep : 2 * (Q ((k : ℤ) + 1) - Q k) = (k : ℤ) * (k + 1) := by
    have a1 := six_Q ((k : ℤ) + 1); have a2 := six_Q (k : ℤ); nlinarith
  obtain ⟨u, hu0, hu1, m, hm⟩ := dyadic_lift R e
  rw [← hh] at hu1 hm
  have hQb : Q (2 * u) ≤ Q (2 * h) := Q_mono_nonneg (by linarith) (by linarith)
  have hQb0 := Q_nonneg_of_nonneg (2 * u) (by linarith)
  refine ⟨k, 2 * u, -m, by positivity, by linarith, by linarith, ⟨u, by ring⟩, ?_, ?_, ?_⟩
  · -- M ≥ 0
    have : h * (-m) = R - Q (2 * u) := by linarith
    have hpos : 0 ≤ h * (-m) := by rw [this]; linarith
    by_contra hneg
    push Not at hneg
    nlinarith
  · -- M ≤ 2h²
    have : h * (-m) = R - Q (2 * u) := by linarith
    have hRle : 2 * (R - Q (2 * h)) < (k : ℤ) * (k + 1) := by linarith
    have hk0 : (0 : ℤ) ≤ k := by positivity
    have hkk : (k : ℤ) * (k + 1) ≤ 5 * h * (5 * h + 1) := by nlinarith
    have : h * (-m) ≤ h * (2 * h ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  · linarith

/-- **A candidate at some dyadic scale for every `n ≥ 65504`.** -/
theorem dyadic_candidate (n : ℕ) (hn : 65504 ≤ n) :
    ∃ e : ℕ, 5 ≤ e ∧ ∃ a b M : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ b < 2 * 2 ^ e ∧ 2 ∣ b ∧ 0 ≤ M ∧
      M ≤ 2 * ((2 : ℤ) ^ e) ^ 2 ∧ (n : ℤ) = 4 * Q (2 ^ e) + 2 ^ e * M + Q a + Q b := by
  classical
  have hex : ∃ j : ℕ, (n : ℤ) < 2 * ((2 : ℤ) ^ (j + 6)) ^ 3 - 2 ^ (j + 6) := by
    refine ⟨n, ?_⟩
    have h1 : (n : ℤ) + 1 ≤ 2 ^ (n + 6) := by
      have : n + 1 ≤ 2 ^ (n + 6) := by
        have := Nat.lt_two_pow_self (n := n + 6); omega
      exact_mod_cast this
    have h2 : (2 : ℤ) ^ (n + 6) ≤ ((2 : ℤ) ^ (n + 6)) ^ 3 := by
      have h1' : (1 : ℤ) ≤ 2 ^ (n + 6) := one_le_pow₀ (by norm_num)
      have := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ 2 ^ (n + 6) by linarith)
        (show (0 : ℤ) ≤ 2 ^ (n + 6) - 1 by linarith)) (show (0 : ℤ) ≤ 2 ^ (n + 6) + 1 by linarith)
      nlinarith
    linarith
  let j := Nat.find hex
  have hj : (n : ℤ) < 2 * ((2 : ℤ) ^ (j + 6)) ^ 3 - 2 ^ (j + 6) := Nat.find_spec hex
  have hlo : 2 * ((2 : ℤ) ^ (j + 5)) ^ 3 - 2 ^ (j + 5) ≤ n := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; norm_num; exact_mod_cast hn
    · have := Nat.find_min hex (show j - 1 < j by omega)
      push Not at this
      rwa [show j - 1 + 6 = j + 5 by omega] at this
  refine ⟨j + 5, by omega, ?_⟩
  apply room (j + 5) (by omega)
  · exact hlo
  · have : ((2 : ℤ) ^ (j + 6)) = 2 * 2 ^ (j + 5) := by rw [pow_succ]; ring
    rw [this] at hj
    have : (0 : ℤ) < 2 ^ (j + 5) := by positivity
    nlinarith

/-- **Reduction.** Six terms for every `n` follow from a bounded two-square witness above `six_upto`. -/
theorem six_all_of_dyadic
    (H : ∀ n : ℕ, 15059275044026 < n → ∃ h a b : ℕ, ∃ s t : ℤ, |s| ≤ h ∧ |t| ≤ h ∧
      (n : ℤ) = 4 * Q h + h * (s ^ 2 + t ^ 2) + Q a + Q b) :
    ∀ n : ℕ, SumOfAtMost 3 6 n := by
  intro n
  rcases Nat.lt_or_ge 15059275044026 n with hn | hn
  · obtain ⟨h, a, b, s, t, hs, ht, he⟩ := H n hn
    exact six_of_dyadic n h a b s t hs ht he
  · exact Tetrahedral.six_upto n hn

end Weyl
