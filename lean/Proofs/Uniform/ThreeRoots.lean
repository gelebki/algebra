import Proofs.Uniform.Roots

/-!
# Three roots modulo `2^K` for `4 ∣ n`

`tet w ≡ n (mod 2^(K-1))` has an even root `ω₀ ≡ 0 (mod 8)`, a root `ω₊ ≡ 1 (mod 4)`, and
`ω₋ := (−ω₀ − ω₊) mod 2^K ≡ 3 (mod 4)`; all three below `2^K` and `2^K ∣ ω₀ + ω₊ + ω₋`.
-/

namespace Tetrahedral

lemma natmod_sub (w M : ℕ) :
    ((w % M : ℕ) : ℤ) - w = -((M : ℤ) * ((w / M : ℕ) : ℤ)) := by
  have h := Nat.mod_add_div w M
  have h' : ((w % M : ℕ) : ℤ) + (M : ℤ) * ((w / M : ℕ) : ℤ) = w := by exact_mod_cast h
  linarith

lemma tet_mod_reduce_even (w K : ℕ) : (2 : ℤ) ^ K ∣ (tet (w % 2 ^ (K + 1)) : ℤ) - tet w := by
  apply tet_congr_even
  rw [natmod_sub]; push_cast
  exact dvd_neg.mpr (dvd_mul_right _ _)

lemma tet_mod_reduce_odd (w K : ℕ) (hK : 1 ≤ K) (hw : w % 2 = 1) :
    (2 : ℤ) ^ K ∣ (tet (w % 2 ^ K) : ℤ) - tet w := by
  have h2 : 2 ∣ 2 ^ K := dvd_pow_self 2 (by omega)
  apply tet_congr_odd
  · rw [Nat.mod_mod_of_dvd w h2]; exact hw
  · exact hw
  · rw [natmod_sub]; push_cast
    exact dvd_neg.mpr (dvd_mul_right _ _)

lemma mod8_of_tet (A : ℕ) (hA : A % 2 = 0) (h : (4 : ℤ) ∣ (tet A : ℤ)) : A % 8 = 0 := by
  have hr := tet_mod_reduce_even A 2
  have h8 : A % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hpar : (A % 8) % 2 = 0 := by omega
  have key : (4 : ℤ) ∣ (tet (A % 8) : ℤ) := by
    have := dvd_add hr h; simpa using this
  interval_cases hh : A % 8 <;> simp_all [tet, Nat.choose] <;> omega

theorem three_roots (n : ℕ) (h4 : 4 ∣ n) (K : ℕ) (hK : 3 ≤ K) :
    ∃ A B C : ℕ, A < 2 ^ K ∧ B < 2 ^ K ∧ C < 2 ^ K ∧ A % 8 = 0 ∧ B % 4 = 1 ∧ C % 4 = 3 ∧
      (2 : ℤ) ^ (K - 2) ∣ (tet A : ℤ) - n ∧ (2 : ℤ) ^ (K - 2) ∣ (tet B : ℤ) - n ∧
      (2 : ℤ) ^ (K - 2) ∣ (tet C : ℤ) - n ∧ (A + B + C) % 2 ^ K = 0 := by
  have h4z : (4 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h4
  obtain ⟨A0, hA0e, hA0⟩ := even_root (n : ℤ) K
  obtain ⟨B0, hB0m, hB0⟩ := odd_root (n : ℤ) h4z 1 (Or.inl rfl) K (by omega)
  obtain ⟨k1, rfl⟩ : ∃ k1, K = k1 + 1 := ⟨K - 1, by omega⟩
  set A := A0 % 2 ^ (k1 + 1) with hAdef
  set B := B0 % 2 ^ (k1 + 1) with hBdef
  have hpos : 0 < 2 ^ (k1 + 1) := by positivity
  have hAlt : A < 2 ^ (k1 + 1) := Nat.mod_lt _ hpos
  have hBlt : B < 2 ^ (k1 + 1) := Nat.mod_lt _ hpos
  -- root properties for A, B (mod 2^k1)
  have hA : (2 : ℤ) ^ k1 ∣ (tet A : ℤ) - n := by
    have := tet_mod_reduce_even A0 k1
    have h2 : (2 : ℤ) ^ k1 ∣ (tet A0 : ℤ) - n := dvd_trans (pow_dvd_pow 2 (by omega)) hA0
    have := dvd_add this h2; simpa [hAdef] using this
  have hB0odd : B0 % 2 = 1 := by omega
  have hB : (2 : ℤ) ^ (k1 + 1) ∣ (tet B : ℤ) - n := by
    have := tet_mod_reduce_odd B0 (k1 + 1) (by omega) hB0odd
    have := dvd_add this hB0; simpa [hBdef] using this
  have hAe : A % 2 = 0 := by
    rw [hAdef]; have := Nat.mod_mod_of_dvd A0 (show 2 ∣ 2 ^ (k1 + 1) from dvd_pow_self 2 (by omega))
    omega
  have hB4 : B % 4 = 1 := by
    have h4d : 4 ∣ 2 ^ (k1 + 1) := by
      obtain ⟨u, rfl⟩ : ∃ u, k1 = u + 1 := ⟨k1 - 1, by omega⟩
      exact ⟨2 ^ u, by ring⟩
    rw [hBdef, Nat.mod_mod_of_dvd B0 h4d]; exact hB0m
  have hA8 : A % 8 = 0 := by
    apply mod8_of_tet A hAe
    have h2 : (4 : ℤ) ∣ (tet A : ℤ) - n :=
      dvd_trans (show (4 : ℤ) ∣ 2 ^ k1 from by
        obtain ⟨u, rfl⟩ : ∃ u, k1 = u + 2 := ⟨k1 - 2, by omega⟩
        exact ⟨2 ^ u, by ring⟩) hA
    have := dvd_add h2 h4z; simpa using this
  -- the third root
  set C := (2 * 2 ^ (k1 + 1) - A - B) % 2 ^ (k1 + 1) with hCdef
  have hClt : C < 2 ^ (k1 + 1) := Nat.mod_lt _ hpos
  have hsum : (A + B + C) % 2 ^ (k1 + 1) = 0 := by
    rw [hCdef, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : A + B + (2 * 2 ^ (k1 + 1) - A - B) = 2 * 2 ^ (k1 + 1) := by omega
    rw [this]; simp
  refine ⟨A, B, C, hAlt, hBlt, hClt, hA8, hB4, ?_, ?_, ?_, ?_, hsum⟩
  · have h8 : 4 ∣ 2 ^ (k1 + 1) := by
      obtain ⟨u, rfl⟩ : ∃ u, k1 = u + 1 := ⟨k1 - 1, by omega⟩
      exact ⟨2 ^ u, by ring⟩
    have hP4 : 2 ^ (k1 + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h8
    rw [hCdef, Nat.mod_mod_of_dvd _ h8]
    omega
  · simpa using dvd_trans (pow_dvd_pow 2 (by omega)) hA
  · simpa using dvd_trans (pow_dvd_pow 2 (by omega)) hB
  · -- C ≡ −A − B (mod 2^(k1+1));  C³ − C ≡ A³ − A (mod 2^(k1+1))
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (C : ℤ) = -A - B + 2 ^ (k1 + 1) * q := by
      refine ⟨((A + B + C) / 2 ^ (k1 + 1) : ℕ), ?_⟩
      have := Nat.mod_add_div (A + B + C) (2 ^ (k1 + 1))
      rw [hsum, zero_add] at this
      have h' : ((2 ^ (k1 + 1) * ((A + B + C) / 2 ^ (k1 + 1)) : ℕ) : ℤ) = A + B + C := by
        exact_mod_cast this
      push_cast at h' ⊢; linarith
    have h6A := six_mul_tet_int A
    have h6B := six_mul_tet_int B
    have h6C := six_mul_tet_int C
    obtain ⟨ra, hra⟩ := hA
    obtain ⟨rb, hrb⟩ := hB
    -- E = A² + AB + B² − 1 is divisible by 2^(k1+1) ... via (A − B) E = 6(tetA − tetB)
    have hE : (2 : ℤ) ^ k1 ∣ (A : ℤ) ^ 2 + A * B + (B : ℤ) ^ 2 - 1 := by
      have hprod : ((A : ℤ) - B) * ((A : ℤ) ^ 2 + A * B + (B : ℤ) ^ 2 - 1)
          = 2 ^ k1 * (6 * ra - 12 * rb) := by
        rw [pow_succ] at hrb
        linear_combination - h6A + h6B + 6 * hra - 6 * hrb
      have hodd : IsCoprime (2 ^ k1 : ℤ) ((A : ℤ) - B) := by
        apply IsCoprime.pow_left
        obtain ⟨t, ht⟩ : ∃ t : ℤ, (A : ℤ) - B = 2 * t + 1 := ⟨((A : ℤ) - B - 1) / 2, by omega⟩
        rw [ht]; exact ⟨-t, 1, by ring⟩
      exact hodd.dvd_of_dvd_mul_left ⟨_, hprod⟩
    obtain ⟨re, hre⟩ := hE
    obtain ⟨j, rfl⟩ : ∃ j, k1 = j + 1 := ⟨k1 - 1, by omega⟩
    show (2 : ℤ) ^ (j + 1 + 1 - 2) ∣ _
    rw [show j + 1 + 1 - 2 = j by omega]
    apply pow_dvd_of_three_mul
    refine ⟨3 * ra + ((C : ℤ) - A) * (re + 2 * q * (-(A : ℤ) - 2 * B + 2 ^ (j + 1 + 1) * q)) / 2 * 0
      + (6 * ra + ((C : ℤ) - A) * (re + 2 * q * (-(A : ℤ) - 2 * B + 2 ^ (j + 1 + 1) * q))) * 1 - 3 * ra
      - ((C : ℤ) - A) * (re + 2 * q * (-(A : ℤ) - 2 * B + 2 ^ (j + 1 + 1) * q)) * 0, ?_⟩
    have key : 6 * ((tet C : ℤ) - n)
        = 2 ^ (j + 1) * (6 * ra + ((C : ℤ) - A) * (re + 2 * q * (-(A : ℤ) - 2 * B + 2 ^ (j + 1 + 1) * q))) := by
      have e1 : (C : ℤ) ^ 3 - C - ((A : ℤ) ^ 3 - A)
          = ((C : ℤ) - A) * ((A : ℤ) ^ 2 + A * B + (B : ℤ) ^ 2 - 1
            + 2 ^ (j + 1 + 1) * q * (-(A : ℤ) - 2 * B + 2 ^ (j + 1 + 1) * q)) := by
        rw [hq]; ring
      rw [hre] at e1
      have : (2 : ℤ) ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 := pow_succ 2 (j + 1)
      rw [this] at e1
      linear_combination h6C - h6A + 6 * hra + e1
    have : (2 : ℤ) ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    rw [this] at key
    linarith

end Tetrahedral

namespace Tetrahedral

/-- The low part of an even root solves the congruence the checker enumerates. -/
lemma lowroot_even (ω n L K : ℕ) (hLK : L ≤ K) (h : (2 : ℤ) ^ K ∣ (tet ω : ℤ) - n) :
    (2 : ℤ) ^ L ∣ (tet (ω % 2 ^ (L + 1)) : ℤ) - n := by
  have h1 := tet_mod_reduce_even ω L
  have h2 : (2 : ℤ) ^ L ∣ (tet ω : ℤ) - n := dvd_trans (pow_dvd_pow 2 hLK) h
  have := dvd_add h1 h2; simpa using this

/-- The low part of an odd root solves the congruence the checker enumerates. -/
lemma lowroot_odd (ω n L K : ℕ) (hL : 1 ≤ L) (hLK : L ≤ K) (hω : ω % 2 = 1)
    (h : (2 : ℤ) ^ K ∣ (tet ω : ℤ) - n) :
    (2 : ℤ) ^ L ∣ (tet (ω % 2 ^ L) : ℤ) - n := by
  have h1 := tet_mod_reduce_odd ω L hL hω
  have h2 : (2 : ℤ) ^ L ∣ (tet ω : ℤ) - n := dvd_trans (pow_dvd_pow 2 hLK) h
  have := dvd_add h1 h2; simpa using this

end Tetrahedral
