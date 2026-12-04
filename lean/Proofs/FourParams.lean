import Proofs.FourWindow

/-!
# Almost-all-4: auxiliary bounds for the asymptotic analysis

* `Bd w c a x`: `0 ≤ x ≤ c·w^a`, with a small calculus (sums, products, square roots);
* `tauK`: `τ(n) ≤ K·y` whenever `n ≤ y⁶⁰⁰` (the divisor bound with `m = 600`);
* `log_le_w`: `1 + log x ≤ (c + k + 1)·w` for `x ≤ c·w^k`.
-/

set_option linter.mathlibStandardSet false

namespace Weyl

open Finset

/-- `0 ≤ x ≤ c·w^a`. -/
def Bd (w c : ℝ) (a : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ c * w ^ a

namespace Bd

variable {w c c₁ c₂ x y : ℝ} {a b : ℕ}

lemma c_nonneg (hw : 0 < w) (h : Bd w c a x) : 0 ≤ c := by
  have h1 := le_trans h.1 h.2
  have hp : 0 < w ^ a := pow_pos hw a
  by_contra hc; push Not at hc
  have : c * w ^ a < 0 := mul_neg_of_neg_of_pos hc hp
  linarith

lemma mono (hw : 1 ≤ w) (hab : a ≤ b) (h : Bd w c a x) : Bd w c b x := by
  refine ⟨h.1, le_trans h.2 ?_⟩
  have := c_nonneg (by linarith) h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hab) this

lemma add (hw : 1 ≤ w) (h1 : Bd w c₁ a x) (h2 : Bd w c₂ b y) : Bd w (c₁ + c₂) (max a b) (x + y) := by
  have g1 := mono hw (le_max_left a b) h1
  have g2 := mono hw (le_max_right a b) h2
  exact ⟨add_nonneg h1.1 h2.1, by have := g1.2; have := g2.2; linarith⟩

lemma mul (hw : 1 ≤ w) (h1 : Bd w c₁ a x) (h2 : Bd w c₂ b y) : Bd w (c₁ * c₂) (a + b) (x * y) := by
  have hc1 := c_nonneg (by linarith) h1
  refine ⟨mul_nonneg h1.1 h2.1, ?_⟩
  calc x * y ≤ (c₁ * w ^ a) * (c₂ * w ^ b) :=
        mul_le_mul h1.2 h2.2 h2.1 (mul_nonneg hc1 (by positivity))
    _ = c₁ * c₂ * w ^ (a + b) := by ring

lemma le (h : Bd w c a y) (hx : 0 ≤ x) (hxy : x ≤ y) : Bd w c a x := ⟨hx, le_trans hxy h.2⟩

lemma of_eq (h : Bd w c a y) (hxy : x = y) : Bd w c a x := hxy ▸ h

lemma sqrt (hw : 1 ≤ w) (h : Bd w c (2 * a) x) : Bd w (Real.sqrt c) a (Real.sqrt x) := by
  have hc := c_nonneg (by linarith) h
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  calc Real.sqrt x ≤ Real.sqrt (c * w ^ (2 * a)) := Real.sqrt_le_sqrt h.2
    _ = Real.sqrt c * w ^ a := by
        rw [Real.sqrt_mul hc, pow_mul', Real.sqrt_sq (by positivity)]

lemma const (h0 : 0 ≤ x) (h : x ≤ c) : Bd w c 0 x := ⟨h0, by simpa using h⟩

lemma wpow (hw : 0 ≤ w) (a : ℕ) : Bd w 1 a (w ^ a) := ⟨by positivity, by simp⟩

lemma pow (hw : 1 ≤ w) (h : Bd w c a x) (n : ℕ) : Bd w (c ^ n) (a * n) (x ^ n) := by
  induction n with
  | zero => exact const (by simp) (by simp)
  | succ n ih =>
    have := mul hw ih h
    rw [← pow_succ, ← pow_succ, show a * n + a = a * (n + 1) by ring] at this
    exact this

lemma cmul (hw : 1 ≤ w) (k : ℝ) (hk : 0 ≤ k) (h : Bd w c a x) : Bd w (k * c) a (k * x) := by
  have := mul hw (const (w := w) hk le_rfl) h
  simpa using this

end Bd

/-- `1 + log x ≤ (c + k + 1)·w` for `0 < x ≤ c·w^k`, `c, w ≥ 1`. -/
lemma log_le_w (x c w : ℝ) (k : ℕ) (hx : 0 < x) (hxc : x ≤ c * w ^ k) (hc : 1 ≤ c) (hw : 1 ≤ w) :
    1 + Real.log x ≤ (c + k + 1) * w := by
  have h1 : Real.log x ≤ Real.log (c * w ^ k) := Real.log_le_log hx hxc
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have h2 := Real.log_le_sub_one_of_pos (show 0 < c by linarith)
  have h3 := Real.log_le_sub_one_of_pos (show 0 < w by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 : (k : ℝ) * Real.log w ≤ k * (w - 1) := mul_le_mul_of_nonneg_left h3 hk
  nlinarith

lemma Bd_log (x c w : ℝ) (k : ℕ) (hx : 1 ≤ x) (hxc : x ≤ c * w ^ k) (hc : 1 ≤ c) (hw : 1 ≤ w) :
    Bd w (c + k + 1) 1 (1 + Real.log x) := by
  refine ⟨by have := Real.log_nonneg hx; linarith, ?_⟩
  rw [pow_one]; exact log_le_w x c w k (by linarith) hxc hc hw

/-- `(w^n)^{3/4+1/40} = w^m` when `31n = 40m`. -/
lemma rpow_w (w : ℝ) (hw : 0 ≤ w) (n m : ℕ) (h : 31 * n = 40 * m) :
    (w ^ n) ^ ((3 : ℝ) / 4 + 1 / 40) = w ^ m := by
  rw [← Real.rpow_natCast_mul hw, ← Real.rpow_natCast]
  congr 1
  have : (31 * n : ℝ) = 40 * m := by exact_mod_cast h
  linarith

/-- The divisor bound with exponent `m`, in the form `τ(n) ≤ K·y` for `n ≤ y^m`. -/
lemma tauK_gen (m : ℕ) (hm : 0 < m) : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, n ≠ 0 → ∀ y : ℝ, 0 ≤ y →
    (n : ℝ) ≤ y ^ m → (n.divisors.card : ℝ) ≤ K * y := by
  set C : ℕ := (m.factorial * 2 ^ m) ^ (2 ^ m) with hC
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  refine ⟨max 1 ((C : ℝ) ^ ((m : ℝ)⁻¹)), le_max_left _ _, fun n hn y hy hny => ?_⟩
  set K := max 1 ((C : ℝ) ^ ((m : ℝ)⁻¹))
  have hK0 : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  have hKm : (C : ℝ) ≤ K ^ m := by
    have h1 : ((C : ℝ) ^ ((m : ℝ)⁻¹)) ^ m = C := Real.rpow_inv_natCast_pow hC0 hm.ne'
    rw [← h1]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) m
  have hdb := Divisor.divisor_bound m n hn
  have hdb' : ((n.divisors.card : ℝ)) ^ m ≤ C * n := by rw [hC]; exact_mod_cast hdb
  have : ((n.divisors.card : ℝ)) ^ m ≤ (K * y) ^ m := by
    rw [mul_pow]
    calc ((n.divisors.card : ℝ)) ^ m ≤ C * n := hdb'
      _ ≤ K ^ m * y ^ m := mul_le_mul hKm hny (Nat.cast_nonneg _) (by positivity)
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) hm.ne').mp this

lemma tauK : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, n ≠ 0 → ∀ y : ℝ, 0 ≤ y →
    (n : ℝ) ≤ y ^ 600 → (n.divisors.card : ℝ) ≤ K * y := tauK_gen 600 (by norm_num)

end Weyl

#print axioms Weyl.tauK
#print axioms Weyl.Bd.sqrt
