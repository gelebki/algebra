import Proofs.ManyFour

/-!
# Conditional sevens theorem, part 1: local tools

* `Q(u+x) + Q(u−x) = 2Q(u) + u·x²`;
* `Q` is surjective modulo every `2^c·3^b` (Hensel at 2 and 3), with a controlled witness size;
* periodicity of `Q` modulo `2^c`, `3^b` and primes `s ≥ 5`.
-/

set_option linter.mathlibStandardSet false

namespace Weyl

open Finset

lemma Q_pair (u x : ℤ) : Q (u + x) + Q (u - x) = 2 * Q u + u * x ^ 2 := by
  have h1 := six_Q (u + x)
  have h2 := six_Q (u - x)
  have h3 := six_Q u
  have : 6 * (Q (u + x) + Q (u - x)) = 6 * (2 * Q u + u * x ^ 2) := by
    linear_combination h1 + h2 - 2 * h3
  linarith

/-- `Q` is surjective modulo `2^c`, via `x ↦ Q(2x)`. -/
lemma surj_two (c : ℕ) : ∀ r : ℤ, ∃ x : ℕ, x < 2 ^ c ∧ (2 : ℤ) ^ c ∣ Q (2 * x) - r := by
  induction c with
  | zero => intro r; exact ⟨0, by norm_num, by simp⟩
  | succ c ih =>
    intro r
    obtain ⟨x, hx, t, ht⟩ := ih r
    by_cases hpar : 2 ∣ t
    · obtain ⟨t', rfl⟩ := hpar
      exact ⟨x, by rw [pow_succ]; omega, t', by rw [ht]; ring⟩
    · refine ⟨x + 2 ^ c, by rw [pow_succ]; omega, ?_⟩
      set h : ℤ := 2 ^ c
      have hs := six_Q_sub (2 * ((x + 2 ^ c : ℕ) : ℤ)) (2 * (x : ℤ))
      push_cast at hs ⊢
      set Y : ℤ := 12 * (x : ℤ) ^ 2 + 12 * x * h + 4 * h ^ 2 - 1
      have h3 : 3 * (Q (2 * ((x : ℤ) + h)) - Q (2 * x)) = h * Y := by
        have : 6 * (Q (2 * ((x : ℤ) + h)) - Q (2 * x)) = 2 * (h * Y) := by rw [hs]; ring
        linarith
      obtain ⟨t', ht'⟩ : ∃ t', t = 2 * t' + 1 := by
        rcases Int.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact absurd ⟨u, by omega⟩ hpar
        · exact ⟨u, hu⟩
      have hY : ∃ y, Y = 2 * y + 1 := ⟨6 * x ^ 2 + 6 * x * h + 2 * h ^ 2 - 1, by ring⟩
      obtain ⟨y, hy⟩ := hY
      -- 3·(Q(2x') − r) = h·(3t + Y) and 3t + Y is even
      have key : 3 * (Q (2 * ((x : ℤ) + h)) - r) = 2 ^ (c + 1) * (3 * t' + y + 2) := by
        have : 3 * (Q (2 * ((x : ℤ) + h)) - r) = 3 * (Q (2 * x) - r) + h * Y := by linarith
        rw [this, ht, ht', hy, pow_succ]; ring
      have hco : IsCoprime ((2 : ℤ) ^ (c + 1)) 3 := by
        apply IsCoprime.pow_left; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
      exact hco.dvd_of_dvd_mul_left ⟨_, key⟩

/-- `Q` is surjective modulo `3^b`, via `x ↦ Q(3x)`. -/
lemma surj_three (b : ℕ) : ∀ r : ℤ, ∃ x : ℕ, x < 3 ^ b ∧ (3 : ℤ) ^ b ∣ Q (3 * x) - r := by
  induction b with
  | zero => intro r; exact ⟨0, by norm_num, by simp⟩
  | succ b ih =>
    intro r
    obtain ⟨x, hx, t, ht⟩ := ih r
    set k : ℕ := ((2 * t) % 3).toNat with hk
    have hk3 : k < 3 := by omega
    have hkc : (k : ℤ) = (2 * t) % 3 := by omega
    refine ⟨x + k * 3 ^ b, by rw [pow_succ]; nlinarith, ?_⟩
    set h : ℤ := (k : ℤ) * 3 ^ b
    have hs := six_Q_sub (3 * ((x + k * 3 ^ b : ℕ) : ℤ)) (3 * (x : ℤ))
    push_cast at hs ⊢
    set Z : ℤ := 27 * (x : ℤ) ^ 2 + 27 * x * h + 9 * h ^ 2 - 1
    have h2 : 2 * (Q (3 * ((x : ℤ) + h)) - Q (3 * x)) = h * Z := by
      have : 6 * (Q (3 * ((x : ℤ) + h)) - Q (3 * x)) = 3 * (h * Z) := by rw [hs]; ring
      linarith
    -- 2·(Q(3x') − r) = 3^b·(2t + kZ), and 2t + kZ ≡ 2t − k ≡ 0 (mod 3)
    have hZ : Z = 3 * (9 * x ^ 2 + 9 * x * h + 3 * h ^ 2 - 1) + 2 := by ring
    have key : 2 * (Q (3 * ((x : ℤ) + h)) - r) =
        3 ^ b * (2 * t + k * Z) := by
      have : 2 * (Q (3 * ((x : ℤ) + h)) - r) = 2 * (Q (3 * x) - r) + h * Z := by linarith
      rw [this, ht]; ring
    have h3 : (3 : ℤ) ∣ 2 * t + k * Z := by
      rw [hZ]
      have : 2 * t + (k : ℤ) * (3 * (9 * x ^ 2 + 9 * x * h + 3 * h ^ 2 - 1) + 2) =
          3 * ((k : ℤ) * (9 * x ^ 2 + 9 * x * h + 3 * h ^ 2 - 1)) + (2 * t + 2 * k) := by ring
      rw [this]
      apply dvd_add (dvd_mul_right _ _)
      omega
    obtain ⟨w, hw⟩ := h3
    have key' : 2 * (Q (3 * ((x : ℤ) + h)) - r) = 3 ^ (b + 1) * w := by
      rw [key, hw, pow_succ]; ring
    have hco : IsCoprime ((3 : ℤ) ^ (b + 1)) 2 := by
      apply IsCoprime.pow_left; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    exact hco.dvd_of_dvd_mul_left ⟨_, key'⟩

lemma period_two (c j : ℕ) (x : ℤ) : (2 : ℤ) ^ c ∣ Q (x + 2 ^ (c + 1) * j) - Q x := by
  have hs := six_Q_sub (x + 2 ^ (c + 1) * j) x
  have : 3 * (Q (x + 2 ^ (c + 1) * j) - Q x) =
      2 ^ c * (j * ((x + 2 ^ (c + 1) * j) ^ 2 + (x + 2 ^ (c + 1) * j) * x + x ^ 2 - 1)) := by
    have : 6 * (Q (x + 2 ^ (c + 1) * j) - Q x) = 2 * (2 ^ c * (j * ((x + 2 ^ (c + 1) * j) ^ 2 +
        (x + 2 ^ (c + 1) * j) * x + x ^ 2 - 1))) := by rw [hs, pow_succ]; ring
    linarith
  have hco : IsCoprime ((2 : ℤ) ^ c) 3 := by
    apply IsCoprime.pow_left; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  exact hco.dvd_of_dvd_mul_left ⟨_, this⟩

lemma period_three (b j : ℕ) (x : ℤ) : (3 : ℤ) ^ b ∣ Q (x + 3 ^ (b + 1) * j) - Q x := by
  have hs := six_Q_sub (x + 3 ^ (b + 1) * j) x
  have : 2 * (Q (x + 3 ^ (b + 1) * j) - Q x) =
      3 ^ b * (j * ((x + 3 ^ (b + 1) * j) ^ 2 + (x + 3 ^ (b + 1) * j) * x + x ^ 2 - 1)) := by
    have : 6 * (Q (x + 3 ^ (b + 1) * j) - Q x) = 3 * (3 ^ b * (j * ((x + 3 ^ (b + 1) * j) ^ 2 +
        (x + 3 ^ (b + 1) * j) * x + x ^ 2 - 1))) := by rw [hs, pow_succ]; ring
    linarith
  have hco : IsCoprime ((3 : ℤ) ^ b) 2 := by
    apply IsCoprime.pow_left; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  exact hco.dvd_of_dvd_mul_left ⟨_, this⟩

/-- Residues modulo `M` determine `Q` modulo `D` if `D ∣ Q(x + M j) − Q(x)` for all `x, j`. -/
lemma period_mod (M : ℕ) (D : ℤ) (hM : 0 < M) (hp : ∀ (j : ℕ) (x : ℤ), D ∣ Q (x + M * j) - Q x)
    (w : ℕ) : D ∣ Q w - Q (w % M : ℕ) := by
  have := hp (w / M) ((w % M : ℕ) : ℤ)
  have e : (((w % M : ℕ) : ℤ) + M * (w / M : ℕ)) = (w : ℤ) := by
    have h := Nat.mod_add_div w M
    exact_mod_cast h
  rwa [e] at this

/-- **Simultaneous local solution.** For `s ≥ 5` prime, residue targets modulo `2^c 3^b` and a
residue class `v` modulo `s`, some `w < 2^{c+1} 3^{b+1} s` hits all of them. -/
theorem local_sol (c b s v : ℕ) (hs : s.Prime) (h6 : Nat.Coprime 6 s) (r : ℤ) :
    ∃ w : ℕ, w < 2 ^ (c + 1) * 3 ^ (b + 1) * s ∧ (2 : ℤ) ^ c * 3 ^ b ∣ Q w - r ∧
      (s : ℤ) ∣ Q w - Q (v % s : ℕ) := by
  obtain ⟨x1, hx1, h1⟩ := surj_two c r
  obtain ⟨x2, hx2, h2⟩ := surj_three b r
  have hs0 : 0 < s := hs.pos
  have hc23 : Nat.Coprime (2 ^ (c + 1)) (3 ^ (b + 1)) := by
    apply Nat.Coprime.pow; norm_num
  have hcs : Nat.Coprime (2 ^ (c + 1) * 3 ^ (b + 1)) s := by
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · apply Nat.Coprime.pow_left
      exact Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 6) h6
    · apply Nat.Coprime.pow_left
      exact Nat.Coprime.coprime_dvd_left (by norm_num : 3 ∣ 6) h6
  set w0 := (Nat.chineseRemainder hc23 (2 * x1) (3 * x2) : ℕ)
  have hw0 := (Nat.chineseRemainder hc23 (2 * x1) (3 * x2)).2
  set w := (Nat.chineseRemainder hcs w0 v : ℕ)
  have hw := (Nat.chineseRemainder hcs w0 v).2
  refine ⟨w, Nat.chineseRemainder_lt_mul hcs _ _ (by positivity) hs0.ne', ?_, ?_⟩
  · -- modulo 2^c and 3^b separately
    have hwa : w % 2 ^ (c + 1) = 2 * x1 := by
      have : w % 2 ^ (c + 1) = w0 % 2 ^ (c + 1) :=
        Nat.ModEq.of_mul_right _ hw.1
      rw [this, hw0.1]; exact Nat.mod_eq_of_lt (by rw [pow_succ]; omega)
    have hwb : w % 3 ^ (b + 1) = 3 * x2 := by
      have : w % 3 ^ (b + 1) = w0 % 3 ^ (b + 1) :=
        Nat.ModEq.of_mul_left _ hw.1
      rw [this, hw0.2]; exact Nat.mod_eq_of_lt (by rw [pow_succ]; omega)
    have d1 : (2 : ℤ) ^ c ∣ Q w - r := by
      have := period_mod (2 ^ (c + 1)) ((2 : ℤ) ^ c) (by positivity)
        (fun j x => by exact_mod_cast period_two c j x) w
      rw [hwa] at this
      have e : Q w - r = (Q w - Q ((2 * x1 : ℕ) : ℤ)) + (Q (2 * (x1 : ℤ)) - r) := by push_cast; ring
      rw [e]; exact dvd_add this h1
    have d2 : (3 : ℤ) ^ b ∣ Q w - r := by
      have := period_mod (3 ^ (b + 1)) ((3 : ℤ) ^ b) (by positivity)
        (fun j x => by exact_mod_cast period_three b j x) w
      rw [hwb] at this
      have e : Q w - r = (Q w - Q ((3 * x2 : ℕ) : ℤ)) + (Q (3 * (x2 : ℤ)) - r) := by push_cast; ring
      rw [e]; exact dvd_add this h2
    have hco : IsCoprime ((2 : ℤ) ^ c) ((3 : ℤ) ^ b) := by
      apply IsCoprime.pow; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    exact hco.mul_dvd d1 d2
  · have := Q_mod_q s hs0 h6 (w : ℤ)
    have e : (w : ℤ) % s = ((v % s : ℕ) : ℤ) := by
      have : w % s = v % s := hw.2
      exact_mod_cast this
    rwa [e] at this

end Weyl

#print axioms Weyl.local_sol
#print axioms Weyl.Q_pair
