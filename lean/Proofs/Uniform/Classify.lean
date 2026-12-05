import Proofs.Unconditional

/-!
# Sound residue classifier for `NotExc`

`defS3 r s = true` means: every `m` with `m % 2^s = r` satisfies `NotExc m`
(`m ≠ 4^e (8l+7)`). `def112 r s = true`: every such `m` satisfies `NotExc (2m)`.
These mirror `research/sevens/cover/classify.py` (the value `'def'`).
-/

namespace Tetrahedral

/-- `'def'` for the rule `s3`. -/
def defS3 : ℕ → ℕ → Bool
  | r, s + 2 =>
    if r % 4 = 0 then (if r % 2 ^ (s + 2) = 0 then false else defS3 (r / 4) s)
    else if r % 4 = 1 ∨ r % 4 = 2 then true
    else decide (1 ≤ s) && decide (r % 8 ≠ 7)
  | _, _ => false

lemma notExc_of_mod4 (m : ℕ) (h : m % 4 = 1 ∨ m % 4 = 2) : NotExc m := by
  intro e l he
  rcases e with _ | e
  · simp at he; omega
  · rw [pow_succ] at he
    have : m % 4 = 0 := by rw [he]; simp [Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

lemma notExc_of_mod8 (m : ℕ) (h3 : m % 4 = 3) (h7 : m % 8 ≠ 7) : NotExc m := by
  intro e l he
  rcases e with _ | e
  · simp at he; omega
  · rw [pow_succ] at he
    have : m % 4 = 0 := by rw [he]; simp [Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

lemma notExc_mul4 (m : ℕ) (h : NotExc m) : NotExc (4 * m) := by
  intro e l he
  rcases e with _ | e
  · simp at he; omega
  · apply h e l
    rw [pow_succ] at he
    have : 4 * m = 4 * (4 ^ e * (8 * l + 7)) := by rw [he]; ring
    omega

theorem notExc_of_defS3 : ∀ (s r m : ℕ), defS3 r s = true → m % 2 ^ s = r → NotExc m := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro r m hd hm
  match s, hd with
  | s + 2, hd =>
    have hpow : (2 : ℕ) ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
    have hm4 : m % 4 = r % 4 := by
      rw [← hm, hpow, Nat.mod_mul_right_mod]
    simp only [defS3] at hd
    by_cases h0 : r % 4 = 0
    · rw [if_pos h0] at hd
      by_cases hz : r % 2 ^ (s + 2) = 0
      · rw [if_pos hz] at hd; exact absurd hd (by simp)
      · rw [if_neg hz] at hd
        obtain ⟨k, rfl⟩ : 4 ∣ m := by omega
        have hk : k % 2 ^ s = r / 4 := by
          rw [hpow] at hm
          rw [Nat.mul_mod_mul_left] at hm
          omega
        exact notExc_mul4 k (ih s (by omega) (r / 4) k hd hk)
    · rw [if_neg h0] at hd
      by_cases h12 : r % 4 = 1 ∨ r % 4 = 2
      · exact notExc_of_mod4 m (by omega)
      · rw [if_neg h12] at hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨hs1, h7⟩ := hd
        have hm8 : m % 8 = r % 8 := by
          have h8 : (8 : ℕ) ∣ 2 ^ (s + 2) := by
            obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
            exact ⟨2 ^ u, by rw [pow_add, pow_add]; ring⟩
          rw [← hm, Nat.mod_mod_of_dvd _ h8]
        exact notExc_of_mod8 m (by omega) (by omega)

/-- `'def'` for the rule `s112`: `m ≠ 4^e (16l + 14)`, i.e. `NotExc (2m)`. -/
def def112 : ℕ → ℕ → Bool
  | r, s + 2 =>
    if r % 4 = 0 then (if r % 2 ^ (s + 2) = 0 then false else def112 (r / 4) s)
    else if r % 4 = 1 ∨ r % 4 = 3 then true
    else (decide (2 ≤ s) && decide (r % 16 ≠ 14)) || (decide (1 ≤ s) && decide (r % 8 = 2))
  | _, _ => false

lemma notExc2_of_odd (m : ℕ) (h : m % 2 = 1) : NotExc (2 * m) := by
  intro e l he
  rcases e with _ | e
  · simp at he; omega
  · rw [pow_succ] at he
    have : (2 * m) % 4 = 0 := by rw [he]; simp [Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

lemma notExc2_of_mod (m : ℕ) (h2 : m % 4 = 2) (h : m % 16 ≠ 14) : NotExc (2 * m) := by
  intro e l he
  rcases e with _ | e
  · simp at he; omega
  · rcases e with _ | e
    · simp at he; omega
    · rw [pow_succ, pow_succ] at he
      have : (16 : ℕ) ∣ 2 * m := ⟨4 ^ e * (8 * l + 7), by rw [he]; ring⟩
      omega

theorem notExc2_of_def112 : ∀ (s r m : ℕ), def112 r s = true → m % 2 ^ s = r → NotExc (2 * m) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro r m hd hm
  match s, hd with
  | s + 2, hd =>
    have hpow : (2 : ℕ) ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
    have hm4 : m % 4 = r % 4 := by
      rw [← hm, hpow, Nat.mod_mul_right_mod]
    simp only [def112] at hd
    by_cases h0 : r % 4 = 0
    · rw [if_pos h0] at hd
      by_cases hz : r % 2 ^ (s + 2) = 0
      · rw [if_pos hz] at hd; exact absurd hd (by simp)
      · rw [if_neg hz] at hd
        obtain ⟨k, rfl⟩ : 4 ∣ m := by omega
        have hk : k % 2 ^ s = r / 4 := by
          rw [hpow] at hm
          rw [Nat.mul_mod_mul_left] at hm
          omega
        have := ih s (by omega) (r / 4) k hd hk
        have e : 2 * (4 * k) = 4 * (2 * k) := by ring
        rw [e]; exact notExc_mul4 _ this
    · rw [if_neg h0] at hd
      by_cases h13 : r % 4 = 1 ∨ r % 4 = 3
      · exact notExc2_of_odd m (by omega)
      · rw [if_neg h13] at hd
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨hs2, h14⟩ | ⟨hs1, h2⟩
        · have hm16 : m % 16 = r % 16 := by
            have h16 : (16 : ℕ) ∣ 2 ^ (s + 2) := by
              obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
              exact ⟨2 ^ u, by rw [pow_add, pow_add]; ring⟩
            rw [← hm, Nat.mod_mod_of_dvd _ h16]
          exact notExc2_of_mod m (by omega) (by omega)
        · have hm8 : m % 8 = r % 8 := by
            have h8 : (8 : ℕ) ∣ 2 ^ (s + 2) := by
              obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
              exact ⟨2 ^ u, by rw [pow_add, pow_add]; ring⟩
            rw [← hm, Nat.mod_mod_of_dvd _ h8]
          exact notExc2_of_mod m (by omega) (by omega)

end Tetrahedral
