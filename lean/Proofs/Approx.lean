import Proofs.TwistedWeyl
import Proofs.KusminLandau

/-!
# Major-arc approximation with a Weyl-strength error term

For `G(α) = ∑_{X₁ ≤ x ≤ X₂} e(α·Q(x))`, `q ≥ 1` and `|β|·X₂² ≤ 1/(12q)`:

  ‖G(a/q + β) − S(q, a)·G(β)‖ ≤ 48·σ·q·(1 + log 6q) ≤ 144·σ·q·(1 + log q),

where `σ` bounds every twisted complete sum `‖Ŝ(q, a, b)‖`. Proof: expand the `6q`-periodic phase
`e(aQ(x)/q)` in additive characters mod `6q` (finite Fourier inversion); the `b = 0` coefficient is
`S(q, a)`, and each remaining character gives a sum `∑ e(βQ(x) + bx/(6q))` whose phase has
monotone derivative in `[δ_b, 1 − δ_b]`, bounded by Kusmin–Landau.

Combined with `‖Ŝ‖⁴ ≤ C_s·q^{1/10}/q` this gives the error `≤ 144·C_s^{1/4}·q^{31/40}·(1 + log q)`.

We also record the first-derivative bound `‖G(β)‖ ≤ 4/(|β|·X₁²)` for `0 < |β|·X₂² ≤ 1/2`.
-/

namespace Weyl

open Complex Finset

/-- `G(α) = ∑_{X₁ ≤ x ≤ X₂} e(α·Q(x))`. -/
noncomputable def GQ (α : ℝ) (X₁ X₂ : ℤ) : ℂ := ∑ x ∈ Icc X₁ X₂, e (α * (Q x : ℝ))

lemma Q_succ_sub (n : ℤ) : (Q (n + 1) : ℝ) - Q n = (n : ℝ) * (n + 1) / 2 := by
  have h1 : (6 : ℝ) * Q (n + 1) = ((n : ℝ) + 1) ^ 3 - (n + 1) := by
    have := six_Q (n + 1); exact_mod_cast this
  have h2 : (6 : ℝ) * Q n = (n : ℝ) ^ 3 - n := by
    have := six_Q n; exact_mod_cast this
  linear_combination (h1 - h2) / 6

/-! ### Finite Fourier expansion of the periodic phase -/

/-- `e(aQ(x)/q) = ∑_{b < 6q} Ŝ(q, a, −b)·e(bx/(6q))`. -/
lemma fourier_phase (q : ℕ) (hq : 0 < q) (a x : ℤ) :
    e ((a : ℝ) / q * (Q x : ℝ)) =
      ∑ b ∈ range (6 * q), Stw q a (-(b : ℤ)) * e ((b : ℝ) * x / (6 * q)) := by
  set M := 6 * q with hM
  have hM0 : 0 < M := by omega
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM0
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have step1 : ∀ b : ℕ, Stw q a (-(b : ℤ)) * e ((b : ℝ) * x / (6 * q)) =
      ∑ r ∈ range M, (1 / (M : ℂ)) * (e ((a : ℝ) / q * (Q r : ℝ)) *
        e ((b : ℝ) / (M : ℕ) * ((x - (r : ℤ) : ℤ) : ℝ))) := by
    intro b
    rw [Stw, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← e_add, ← e_add]
    simp only [M]
    push_cast
    congr 2
    field_simp
    ring
  rw [sum_congr rfl fun b _ => step1 b, sum_comm]
  have step2 : ∀ r ∈ range M, ∑ b ∈ range M, (1 / (M : ℂ)) * (e ((a : ℝ) / q * (Q r : ℝ)) *
      e ((b : ℝ) / (M : ℕ) * ((x - (r : ℤ) : ℤ) : ℝ))) =
      (1 / (M : ℂ)) * e ((a : ℝ) / q * (Q r : ℝ)) *
        (if (M : ℤ) ∣ (x - (r : ℤ)) then (M : ℂ) else 0) := by
    intro r _
    rw [← orth M hM0 (x - r), mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [sum_congr rfl step2]
  set r₀ := (x % (M : ℤ)).toNat
  have hr0 : ((r₀ : ℕ) : ℤ) = x % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
  have hr0M : r₀ < M := by
    have := Int.emod_lt_of_pos x hMz; omega
  rw [sum_eq_single r₀]
  · have hdvd : (M : ℤ) ∣ x - ((r₀ : ℕ) : ℤ) := by
      rw [hr0, Int.emod_def]; exact ⟨x / M, by ring⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hdvd), hr0]
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    rw [mul_comm (1 / (M : ℂ)), mul_assoc, one_div_mul_cancel hMc, mul_one]
    exact e_period q hq a x
  · intro r hr hne
    refine (congrArg _ (ite_eq_right_of_eq_false _ _ (eq_false ?_))).trans (mul_zero _)
    rintro ⟨k, hk⟩
    apply hne
    have hrM := mem_range.mp hr
    have : x % (M : ℤ) = r := by
      rw [show x = r + M * k by omega, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · intro h; exact absurd (mem_range.mpr hr0M) h

/-- **The approximation identity.** `G(a/q + β) − S(q, a)·G(β) = ∑_{b=1}^{6q−1} Ŝ(q, a, −b)·H_b`
with `H_b = ∑_x e(βQ(x) + bx/(6q))`. -/
lemma approx_identity (q : ℕ) (hq : 0 < q) (a : ℤ) (X₁ X₂ : ℤ) (β : ℝ) :
    GQ ((a : ℝ) / q + β) X₁ X₂ - Scomp q a * GQ β X₁ X₂ =
      ∑ b ∈ range (6 * q - 1), Stw q a (-((b + 1 : ℕ) : ℤ)) *
        ∑ x ∈ Icc X₁ X₂, e (β * (Q x : ℝ) + ((b + 1 : ℕ) : ℝ) * x / (6 * q)) := by
  have h1 : GQ ((a : ℝ) / q + β) X₁ X₂ = ∑ b ∈ range (6 * q), Stw q a (-(b : ℤ)) *
      ∑ x ∈ Icc X₁ X₂, e (β * (Q x : ℝ) + (b : ℝ) * x / (6 * q)) := by
    have hx : ∀ x : ℤ, e (((a : ℝ) / q + β) * (Q x : ℝ)) = ∑ b ∈ range (6 * q),
        Stw q a (-(b : ℤ)) * e ((b : ℝ) * x / (6 * q)) * e (β * (Q x : ℝ)) := by
      intro x; rw [add_mul, e_add, fourier_phase q hq a x, sum_mul]
    rw [GQ, sum_congr rfl (fun x _ => hx x), sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← e_add, add_comm (β * (Q x : ℝ))]
  rw [h1, show range (6 * q) = range (6 * q - 1 + 1) by congr 1; omega, sum_range_succ']
  have h0 : Stw q a (-((0 : ℕ) : ℤ)) * ∑ x ∈ Icc X₁ X₂, e (β * (Q x : ℝ) + ((0 : ℕ) : ℝ) * x /
      (6 * q)) = Scomp q a * GQ β X₁ X₂ := by
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, add_zero, Stw_zero, GQ]
  rw [h0]; ring

/-! ### Kusmin–Landau for each `H_b` -/

/-- For `1 ≤ b ≤ 6q − 1` and `|β|·X₂² ≤ 1/(12q)`:
`‖∑_x e(βQ(x) + bx/(6q))‖ ≤ 24q·(1/b + 1/(6q − b))`. -/
lemma H_bound (q : ℕ) (hq : 0 < q) (X₁ X₂ : ℤ) (hX₁ : 0 ≤ X₁) (β : ℝ)
    (hβ : |β| * (X₂ : ℝ) ^ 2 ≤ 1 / (12 * q)) (b : ℕ) (hb1 : 1 ≤ b) (hb2 : b + 1 ≤ 6 * q) :
    ‖∑ x ∈ Icc X₁ X₂, e (β * (Q x : ℝ) + (b : ℝ) * x / (6 * q))‖ ≤
      4 * (6 * q) * (1 / (b : ℝ) + 1 / (6 * q - b)) := by
  set M : ℝ := 6 * q with hMdef
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hM : 0 < M := by positivity
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbM : (b : ℝ) + 1 ≤ M := by
    have : ((b + 1 : ℕ) : ℝ) ≤ ((6 * q : ℕ) : ℝ) := by exact_mod_cast hb2
    push_cast at this; simpa [hMdef] using this
  set g : ℤ → ℝ := fun x => β * (Q x : ℝ) + (b : ℝ) * x / M
  have hgd : ∀ n : ℤ, g (n + 1) - g n = β * ((n : ℝ) * (n + 1) / 2) + b / M := by
    intro n
    have := Q_succ_sub n
    simp only [g]; push_cast
    rw [← this]; field_simp; ring
  set mn : ℝ := min (b : ℝ) (M - b)
  have hmn1 : 1 ≤ mn := le_min hbr (by linarith)
  have hmnb : mn ≤ b := min_le_left _ _
  have hmnM : mn ≤ M - b := min_le_right _ _
  set δ : ℝ := mn / (2 * M)
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    simp only [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hKL := kusmin_landau g X₁ X₂ 0 δ hδ hδ2 ?_ ?_
  · -- `2/δ = 4M/mn ≤ 4M(1/b + 1/(M − b))`
    have he : ∑ x ∈ Icc X₁ X₂, e (β * (Q x : ℝ) + (b : ℝ) * x / (6 * q)) =
        ∑ x ∈ Icc X₁ X₂, e (g x) := rfl
    rw [he]
    refine le_trans hKL ?_
    have h1 : 2 / δ = 4 * M * (1 / mn) := by simp only [δ]; field_simp; ring
    rw [h1]
    gcongr
    have hMb : 0 < M - b := by linarith
    rcases min_choice (b : ℝ) (M - b) with h | h
    · rw [show mn = b from h]; have : 0 < 1 / (M - b) := by positivity
      linarith
    · rw [show mn = M - b from h]; have : 0 < 1 / (b : ℝ) := by positivity
      linarith
  · intro n hn1 hn2
    rw [hgd]
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
    have hn1' : (n : ℝ) + 1 ≤ X₂ := by exact_mod_cast (show n + 1 ≤ X₂ by omega)
    set s : ℝ := β * ((n : ℝ) * (n + 1) / 2) * M
    have hs : |s| ≤ 1 / 4 := by
      simp only [s]
      rw [abs_mul, abs_mul, abs_of_pos hM,
        abs_of_nonneg (div_nonneg (mul_nonneg hn0 (by linarith)) (by norm_num) :
          (0 : ℝ) ≤ (n : ℝ) * (n + 1) / 2)]
      have hnn : (n : ℝ) * (n + 1) ≤ (X₂ : ℝ) ^ 2 := by nlinarith
      have : |β| * ((n : ℝ) * (n + 1) / 2) ≤ 1 / (12 * q) / 2 := by
        have := mul_le_mul_of_nonneg_left hnn (abs_nonneg β)
        linarith
      calc |β| * ((n : ℝ) * (n + 1) / 2) * M ≤ 1 / (12 * q) / 2 * M := by gcongr
        _ = 1 / 4 := by simp only [hMdef]; field_simp; ring
    have hu : β * ((n : ℝ) * (n + 1) / 2) + b / M = (s + b) / M := by
      simp only [s]; field_simp
    rw [hu]
    have hs' := abs_le.mp hs
    push_cast
    constructor
    · simp only [δ]
      rw [zero_add, div_le_div_iff₀ (by positivity) hM]
      nlinarith
    · have : (s + b) / M + mn / (2 * M) = (2 * s + 2 * b + mn) / (2 * M) := by
        field_simp
      have h2 : (2 * s + 2 * b + mn) / (2 * M) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      simp only [δ]; linarith
  · have hmono : ∀ n : ℤ, (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) = β * ((n : ℝ) + 1) := by
      intro n
      rw [show n + 2 = n + 1 + 1 by ring, hgd (n + 1), hgd n]; push_cast; ring
    rcases le_or_gt 0 β with hb | hb
    · left; intro n hn1 _
      have := hmono n
      have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
      nlinarith
    · right; intro n hn1 _
      have := hmono n
      have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
      nlinarith

/-- `∑_{b=1}^{m} (1/b + 1/(m + 1 − b)) = 2·H_m`. -/
lemma sum_recip_pair (m : ℕ) :
    ∑ b ∈ range m, (1 / ((b + 1 : ℕ) : ℝ) + 1 / ((m : ℝ) + 1 - ((b + 1 : ℕ) : ℝ))) =
      2 * (harmonic m : ℝ) := by
  have hH : (harmonic m : ℝ) = ∑ b ∈ range m, 1 / ((b : ℝ) + 1) := by
    simp [harmonic]
  rw [sum_add_distrib, hH, two_mul]
  congr 1
  · exact sum_congr rfl fun b _ => by push_cast; ring
  · rw [← sum_range_reflect (fun b => 1 / ((b : ℝ) + 1)) m]
    refine sum_congr rfl fun b hb => ?_
    have := mem_range.mp hb
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring_nf

lemma log_six_le_two : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

/-- **Major-arc approximation.** For `q ≥ 1`, `0 ≤ X₁`, `|β|·X₂² ≤ 1/(12q)`, and `σ` bounding all
twisted complete sums `‖Ŝ(q, a, b)‖`:
`‖G(a/q + β) − S(q, a)·G(β)‖ ≤ 48·σ·q·(1 + log 6q)`. -/
theorem major_approx (q : ℕ) (hq : 0 < q) (a : ℤ) (X₁ X₂ : ℤ) (hX₁ : 0 ≤ X₁) (β : ℝ)
    (hβ : |β| * (X₂ : ℝ) ^ 2 ≤ 1 / (12 * q)) (σ : ℝ) (hσ : ∀ b : ℤ, ‖Stw q a b‖ ≤ σ) :
    ‖GQ ((a : ℝ) / q + β) X₁ X₂ - Scomp q a * GQ β X₁ X₂‖ ≤
      48 * σ * q * (1 + Real.log (6 * q)) := by
  have hσ0 : 0 ≤ σ := le_trans (norm_nonneg _) (hσ 0)
  rw [approx_identity q hq a X₁ X₂ β]
  set m := 6 * q - 1
  have hm : (m : ℝ) + 1 = 6 * q := by
    have : m + 1 = 6 * q := by omega
    exact_mod_cast this
  have hterm : ∀ b ∈ range m, ‖Stw q a (-((b + 1 : ℕ) : ℤ)) *
      ∑ x ∈ Icc X₁ X₂, e (β * (Q x : ℝ) + ((b + 1 : ℕ) : ℝ) * x / (6 * q))‖ ≤
      σ * (4 * (6 * q) * (1 / ((b + 1 : ℕ) : ℝ) + 1 / ((m : ℝ) + 1 - ((b + 1 : ℕ) : ℝ)))) := by
    intro b hb
    have hbm := mem_range.mp hb
    rw [norm_mul, hm]
    exact mul_le_mul (hσ _) (H_bound q hq X₁ X₂ hX₁ β hβ (b + 1) (by omega) (by omega))
      (norm_nonneg _) hσ0
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum hterm) ?_)
  rw [← mul_sum, ← mul_sum, sum_recip_pair]
  have hH := harmonic_le_one_add_log m
  have hlog : Real.log m ≤ Real.log (6 * q) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (by exact_mod_cast hpos) (by linarith)
  have hq0 : (0 : ℝ) ≤ q := by positivity
  calc σ * (4 * (6 * q) * (2 * (harmonic m : ℝ)))
      ≤ σ * (4 * (6 * q) * (2 * (1 + Real.log (6 * q)))) := by gcongr; linarith
    _ = 48 * σ * q * (1 + Real.log (6 * q)) := by ring

/-- The same with `1 + log 6q ≤ 3·(1 + log q)`: `‖G(a/q + β) − S(q, a)·G(β)‖ ≤ 144·σ·q·(1 + log q)`. -/
theorem major_approx' (q : ℕ) (hq : 0 < q) (a : ℤ) (X₁ X₂ : ℤ) (hX₁ : 0 ≤ X₁) (β : ℝ)
    (hβ : |β| * (X₂ : ℝ) ^ 2 ≤ 1 / (12 * q)) (σ : ℝ) (hσ : ∀ b : ℤ, ‖Stw q a b‖ ≤ σ) :
    ‖GQ ((a : ℝ) / q + β) X₁ X₂ - Scomp q a * GQ β X₁ X₂‖ ≤
      144 * σ * q * (1 + Real.log q) := by
  have h := major_approx q hq a X₁ X₂ hX₁ β hβ σ hσ
  have hσ0 : 0 ≤ σ := le_trans (norm_nonneg _) (hσ 0)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hl6 : Real.log (6 * q) = Real.log 6 + Real.log q :=
    Real.log_mul (by norm_num) hqr.ne'
  have h6 := log_six_le_two
  refine le_trans h ?_
  rw [hl6]
  have : 1 + (Real.log 6 + Real.log q) ≤ 3 * (1 + Real.log q) := by linarith
  calc 48 * σ * q * (1 + (Real.log 6 + Real.log q)) ≤ 48 * σ * q * (3 * (1 + Real.log q)) := by
        gcongr
    _ = 144 * σ * q * (1 + Real.log q) := by ring

/-- **Major-arc approximation, explicit.** For `gcd(a, q) = 1`, `0 ≤ X₁` and `|β|·X₂² ≤ 1/(12q)`:
`‖G(a/q + β) − S(q, a)·G(β)‖ ≤ 144·(C_s·q^{1/10}/q)^{1/4}·q·(1 + log q)`. -/
theorem major_approx_Cs (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) (X₁ X₂ : ℤ)
    (hX₁ : 0 ≤ X₁) (β : ℝ) (hβ : |β| * (X₂ : ℝ) ^ 2 ≤ 1 / (12 * q)) :
    ‖GQ ((a : ℝ) / q + β) X₁ X₂ - Scomp q a * GQ β X₁ X₂‖ ≤
      144 * (Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q)) ^ ((1 : ℝ) / 4) * q * (1 + Real.log q) :=
  major_approx' q hq a X₁ X₂ hX₁ β hβ _ (fun b => Stw_norm_le q hq a b hcop)

/-- **Major-arc approximation, power form.** Under the same hypotheses,
`‖G(a/q + β) − S(q, a)·G(β)‖ ≤ 144·C_s^{1/4}·q^{3/4 + 1/40}·(1 + log q)`. -/
theorem major_approx_pow (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) (X₁ X₂ : ℤ)
    (hX₁ : 0 ≤ X₁) (β : ℝ) (hβ : |β| * (X₂ : ℝ) ^ 2 ≤ 1 / (12 * q)) :
    ‖GQ ((a : ℝ) / q + β) X₁ X₂ - Scomp q a * GQ β X₁ X₂‖ ≤
      144 * Cs ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) * (1 + Real.log q) := by
  have h := major_approx_Cs q hq a hcop X₁ X₂ hX₁ β hβ
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q)) ^ ((1 : ℝ) / 4) * q =
      Cs ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) := by
    rw [Real.mul_rpow Cs_pos.le (by positivity), mul_assoc]
    congr 1
    rw [← Real.rpow_sub_one hqr.ne', ← Real.rpow_mul hqr.le]
    rw [← Real.rpow_add_one hqr.ne']
    norm_num
  calc _ ≤ 144 * (Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q)) ^ ((1 : ℝ) / 4) * q * (1 + Real.log q) := h
    _ = 144 * ((Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q)) ^ ((1 : ℝ) / 4) * q) * (1 + Real.log q) := by
        ring
    _ = _ := by rw [e1]; ring

/-! ### The first-derivative bound for `G(β)` -/

/-- **First-derivative bound.** For `1 ≤ X₁ ≤ X₂`, `β ≠ 0` and `|β|·X₂² ≤ 1/2`:
`‖G(β)‖ ≤ 4/(|β|·X₁²)`. -/
theorem GQ_first_deriv (X₁ X₂ : ℤ) (hX₁ : 1 ≤ X₁) (hX : X₁ ≤ X₂) (β : ℝ) (hβ0 : β ≠ 0)
    (hβ : |β| * (X₂ : ℝ) ^ 2 ≤ 1 / 2) :
    ‖GQ β X₁ X₂‖ ≤ 4 / (|β| * (X₁ : ℝ) ^ 2) := by
  have hX1r : (1 : ℝ) ≤ X₁ := by exact_mod_cast hX₁
  have hXr : (X₁ : ℝ) ≤ X₂ := by exact_mod_cast hX
  have hab : 0 < |β| := abs_pos.mpr hβ0
  set g : ℤ → ℝ := fun x => β * (Q x : ℝ)
  have hgd : ∀ n : ℤ, g (n + 1) - g n = β * ((n : ℝ) * (n + 1) / 2) := by
    intro n; simp only [g]; rw [← mul_sub, Q_succ_sub]
  set δ : ℝ := |β| * (X₁ : ℝ) ^ 2 / 2
  have hδ : 0 < δ := by positivity
  have hX12 : (X₁ : ℝ) ^ 2 ≤ (X₂ : ℝ) ^ 2 := by nlinarith
  have hδ4 : δ ≤ 1 / 4 := by
    simp only [δ]
    have := mul_le_mul_of_nonneg_left hX12 hab.le
    linarith
  have hδ2 : δ ≤ 1 / 2 := by linarith
  have hmono : ∀ n : ℤ, (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) = β * ((n : ℝ) + 1) := by
    intro n
    rw [show n + 2 = n + 1 + 1 by ring, hgd (n + 1), hgd n]; push_cast; ring
  -- bounds for `n(n+1)` on `[X₁, X₂)`
  have hnn : ∀ n : ℤ, X₁ ≤ n → n < X₂ →
      (X₁ : ℝ) ^ 2 ≤ (n : ℝ) * (n + 1) ∧ (n : ℝ) * (n + 1) ≤ (X₂ : ℝ) ^ 2 := by
    intro n h1 h2
    have a1 : (X₁ : ℝ) ≤ n := by exact_mod_cast h1
    have a2 : (n : ℝ) + 1 ≤ X₂ := by exact_mod_cast (show n + 1 ≤ X₂ by omega)
    constructor <;> nlinarith
  have hfin : 2 / δ = 4 / (|β| * (X₁ : ℝ) ^ 2) := by simp only [δ]; field_simp; ring
  have he : GQ β X₁ X₂ = ∑ x ∈ Icc X₁ X₂, e (g x) := rfl
  rw [he, ← hfin]
  rcases lt_or_gt_of_ne hβ0 with hneg | hpos
  · -- `β < 0`: `u ∈ [−1 + δ, −δ]`
    rw [abs_of_neg hneg] at hβ
    have hδ' : δ = -β * (X₁ : ℝ) ^ 2 / 2 := by simp only [δ]; rw [abs_of_neg hneg]
    refine kusmin_landau g X₁ X₂ (-1) δ hδ hδ2 (fun n h1 h2 => ?_) (Or.inr fun n h1 _ => ?_)
    · rw [hgd]
      obtain ⟨b1, b2⟩ := hnn n h1 h2
      push_cast
      constructor
      · have := mul_le_mul_of_nonneg_left b2 (show 0 ≤ -β by linarith)
        nlinarith
      · rw [hδ']
        have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ -β by linarith)
        nlinarith
    · have := hmono n
      have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
      nlinarith
  · -- `β > 0`: `u ∈ [δ, 1/4]`
    rw [abs_of_pos hpos] at hβ
    have hδ' : δ = β * (X₁ : ℝ) ^ 2 / 2 := by simp only [δ]; rw [abs_of_pos hpos]
    refine kusmin_landau g X₁ X₂ 0 δ hδ hδ2 (fun n h1 h2 => ?_) (Or.inl fun n h1 _ => ?_)
    · rw [hgd]
      obtain ⟨b1, b2⟩ := hnn n h1 h2
      push_cast
      constructor
      · rw [hδ']
        have := mul_le_mul_of_nonneg_left b1 hpos.le
        nlinarith
      · have := mul_le_mul_of_nonneg_left b2 hpos.le
        nlinarith
    · have := hmono n
      have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
      nlinarith

end Weyl

#print axioms Weyl.major_approx
#print axioms Weyl.major_approx'
#print axioms Weyl.major_approx_Cs
#print axioms Weyl.major_approx_pow
#print axioms Weyl.GQ_first_deriv
