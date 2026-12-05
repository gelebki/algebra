import Proofs.Uniform.ThreeRoots

/-!
# The root cell of a state

For roots `A, B, C < 2^K` with `2^K ∣ A + B + C`, `B` odd, and `H = 2^a` (`a + 5 ≤ K`):
writing `X = (X mod H) + H·Ω_X`, `Ω_X = I_X + 32·Z_X` (`I_X < 32`), there are `cs ∈ {1,2}` and
`g ∈ {1,2}` with

* `(A mod H) + (B mod H) + (C mod H) = cs·H`,
* `cs + I_A + I_B + I_C = 32 g`,
* `2^(K-a-5) ∣ g + Z_A + Z_B + Z_C`.
-/

namespace Tetrahedral

theorem root_cell (a K A B C : ℕ) (hK : a + 5 ≤ K) (hB : B % 2 = 1) (ha : 1 ≤ a)
    (hsum : (A + B + C) % 2 ^ K = 0) :
    ∃ cs g : ℕ, (cs = 1 ∨ cs = 2) ∧ (g = 1 ∨ g = 2) ∧
      A % 2 ^ a + B % 2 ^ a + C % 2 ^ a = cs * 2 ^ a ∧
      cs + (A / 2 ^ a) % 32 + (B / 2 ^ a) % 32 + (C / 2 ^ a) % 32 = 32 * g ∧
      2 ^ (K - a - 5) ∣ g + A / 2 ^ a / 32 + B / 2 ^ a / 32 + C / 2 ^ a / 32 := by
  set H := 2 ^ a with hH
  have hHpos : 0 < H := by positivity
  have h2H : 2 ∣ H := ⟨2 ^ (a - 1), by rw [hH, ← pow_succ']; congr 1; omega⟩
  -- decomposition
  have dA := Nat.mod_add_div A H
  have dB := Nat.mod_add_div B H
  have dC := Nat.mod_add_div C H
  set lA := A % H; set lB := B % H; set lC := C % H
  set OA := A / H; set OB := B / H; set OC := C / H
  have lAlt : lA < H := Nat.mod_lt _ hHpos
  have lBlt : lB < H := Nat.mod_lt _ hHpos
  have lClt : lC < H := Nat.mod_lt _ hHpos
  have lBodd : lB % 2 = 1 := by
    show B % H % 2 = 1
    rw [Nat.mod_mod_of_dvd B h2H]; exact hB
  -- 2^K = H * 2^(K-a)
  obtain ⟨M, hM⟩ : 2 ^ K ∣ A + B + C := Nat.dvd_of_mod_eq_zero hsum
  have hKa : 2 ^ K = H * 2 ^ (K - a) := by rw [hH, ← pow_add]; congr 1; omega
  -- Σλ ≡ 0 mod H
  have hdist : H * (OA + OB + OC) = H * OA + H * OB + H * OC := by ring
  have hsumL : H ∣ lA + lB + lC := by
    have e : lA + lB + lC = (A + B + C) - H * (OA + OB + OC) := by omega
    rw [e]
    apply Nat.dvd_sub
    · rw [hM, hKa, mul_assoc]; exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  obtain ⟨cs, hcs⟩ := hsumL
  have hcs12 : cs = 1 ∨ cs = 2 := by
    have h1 : 0 < cs := by
      rcases Nat.eq_zero_or_pos cs with h | h
      · rw [h, mul_zero] at hcs; omega
      · exact h
    have h3 : cs < 3 := by
      by_contra h; push_neg at h
      have : H * 3 ≤ H * cs := Nat.mul_le_mul_left _ h
      omega
    omega
  -- cs + ΣΩ = M·2^(K−a)
  have hΩ : cs + (OA + OB + OC) = M * 2 ^ (K - a) := by
    have e1 : H * (cs + (OA + OB + OC)) = H * (M * 2 ^ (K - a)) := by
      have : A + B + C = H * cs + H * (OA + OB + OC) := by rw [← hcs]; omega
      rw [mul_add, ← this, hM, hKa]; ring
    exact Nat.eq_of_mul_eq_mul_left hHpos e1
  -- split Ω = I + 32 Z
  have dOA := Nat.mod_add_div OA 32
  have dOB := Nat.mod_add_div OB 32
  have dOC := Nat.mod_add_div OC 32
  have h32 : 2 ^ (K - a) = 32 * 2 ^ (K - a - 5) := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
  set P := 2 ^ (K - a - 5)
  have hmain : cs + (OA % 32 + OB % 32 + OC % 32) + 32 * (OA / 32 + OB / 32 + OC / 32)
      = 32 * (M * P) := by
    rw [← mul_assoc, mul_comm 32 M, mul_assoc, ← h32, ← hΩ]; omega
  have hI : (cs + OA % 32 + OB % 32 + OC % 32) % 32 = 0 := by omega
  obtain ⟨g, hg⟩ : 32 ∣ cs + OA % 32 + OB % 32 + OC % 32 := Nat.dvd_of_mod_eq_zero hI
  have hA32 : OA % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hB32 : OB % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hC32 : OC % 32 < 32 := Nat.mod_lt _ (by norm_num)
  refine ⟨cs, g, hcs12, by omega, by rw [hcs, mul_comm], hg, ?_⟩
  refine ⟨M, ?_⟩
  have h1 : 32 * g + 32 * (OA / 32 + OB / 32 + OC / 32) = 32 * (M * P) := by
    rw [← hg]; omega
  have h2 : 32 * (g + (OA / 32 + OB / 32 + OC / 32)) = 32 * (M * P) := by rw [mul_add]; exact h1
  have h3 := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 32) h2
  rw [mul_comm P M, ← h3]; ring

end Tetrahedral
