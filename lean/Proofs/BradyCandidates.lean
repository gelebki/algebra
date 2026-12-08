import Proofs.BradyForm

/-!
# The four Brady candidates from one target

`C = 765219T³ − 91T`. Let `T·m₀ = n − C − Q(6a)`, `uⱼ = 6(a + 5Tj)` and `T·mⱼ = n − C − Q(uⱼ)`. Then:

* **`candidate_relation`:** `mⱼ = m₀ + 5j − 540a²j − 2700aTj² − 4500T²j³` (for `T ≠ 0`).
* **`candidate_mod4`, `candidate_mod5`:** `mⱼ ≡ m₀ + j (mod 4)` and `mⱼ ≡ m₀ (mod 5)`.

Among `j = 0, 1, 2, 3` exactly one `mⱼ` is `≡ 2 (mod 4)` and exactly one is `≡ 3 (mod 4)`.
-/

namespace Weyl

lemma Q_six (t : ℤ) : Q (6 * t) = 36 * t ^ 3 - t := by
  have h := six_Q (6 * t); linarith [show (6 * t) ^ 3 - 6 * t = 6 * (36 * t ^ 3 - t) by ring]

theorem candidate_relation (n C T a j m₀ mj : ℤ) (hT : T ≠ 0)
    (h0 : T * m₀ = n - C - Q (6 * a)) (hj : T * mj = n - C - Q (6 * (a + 5 * T * j))) :
    mj = m₀ + 5 * j - 540 * a ^ 2 * j - 2700 * a * T * j ^ 2 - 4500 * T ^ 2 * j ^ 3 := by
  rw [Q_six] at h0 hj
  apply mul_left_cancel₀ hT
  linear_combination hj - h0

theorem candidate_mod4 (a T j m₀ : ℤ) :
    (m₀ + 5 * j - 540 * a ^ 2 * j - 2700 * a * T * j ^ 2 - 4500 * T ^ 2 * j ^ 3) % 4 = (m₀ + j) % 4 := by
  have : m₀ + 5 * j - 540 * a ^ 2 * j - 2700 * a * T * j ^ 2 - 4500 * T ^ 2 * j ^ 3 =
      (m₀ + j) + 4 * (j - 135 * a ^ 2 * j - 675 * a * T * j ^ 2 - 1125 * T ^ 2 * j ^ 3) := by ring
  rw [this, Int.add_mul_emod_self_left]

theorem candidate_mod5 (a T j m₀ : ℤ) :
    (m₀ + 5 * j - 540 * a ^ 2 * j - 2700 * a * T * j ^ 2 - 4500 * T ^ 2 * j ^ 3) % 5 = m₀ % 5 := by
  have : m₀ + 5 * j - 540 * a ^ 2 * j - 2700 * a * T * j ^ 2 - 4500 * T ^ 2 * j ^ 3 =
      m₀ + 5 * (j - 108 * a ^ 2 * j - 540 * a * T * j ^ 2 - 900 * T ^ 2 * j ^ 3) := by ring
  rw [this, Int.add_mul_emod_self_left]

end Weyl
