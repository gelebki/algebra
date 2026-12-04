import Proofs.MainTerm
import Proofs.MixedMoment
import Proofs.Approx

/-!
# Almost-all-4: the decomposition `r₄ = R_w + E` and the main term

For `x₁, x₂ ∈ [a₁, a₂]` and `y₁, y₂ ∈ [1, R]` let

  r₄(n) = #{(x₁, x₂, y₁, y₂) : Q(x₁) + Q(x₂) + Q(y₁) + Q(y₂) = n}.

* `r4_eq`: `r₄(n) = R_w(n) + E(n)` with the Fejér weights `wt` of `Decomp`.
* `Rw4_main`: `|R_w(n) − 𝔖⁴(n)·J₄(n)| ≤ #Fr·(2L/N)·2YR(Y+R)·E`, given a uniform bound `E` on the
  near-rational approximation errors of `f_A` and `f_B`; `Rw4_main_explicit` supplies
  `E` from `major_approx_pow`.
* `J4w_lower`: `J₄(n)` is real and `≥ (L/(4N))·#{z : |ΣQ(z) − n|·6L ≤ N}`.
* `count_lower`: the lattice-point count is `≥ R²·(⌊P/10⌋ + 1)·⌊h/P²⌋` in the range
  `a₁ = ⌊P/2⌋ + 1`, `a₂ = P`, `10R ≤ P`, `0.07P³ ≤ n ≤ 0.18P³`, `200h ≤ P³`.
-/

namespace Weyl

open Complex Finset

/-! ### The count and its Fourier formula

`F4m`, `Ew4m`, `SS4m` are verbatim copies of `F4`/`Ew4` (`Proofs.FourError`) and `SS4`
(`Proofs.LocalDensity4`); they agree with those by `rfl`. They are copied because
`Proofs.FourError` and `Proofs.LocalDensity4` cannot be imported together (both define `Weyl.F4`). -/

/-- `F(α) = f_A(α)²·f_B(α)²` (copy of `F4`). -/
noncomputable def F4m (a₁ a₂ : ℤ) (R : ℕ) (α : ℝ) : ℂ := fA a₁ a₂ α ^ 2 * fQ α R ^ 2

/-- The error term (copy of `Ew4`). -/
noncomputable def Ew4m (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) : ℂ :=
  ∑ j ∈ range N, ((1 - wt N Λ₀ L j : ℝ) * F4m a₁ a₂ R ((j : ℝ) / N) / N) * e (-((j : ℝ) / N * n))

/-- The truncated four-variable singular series (copy of `SS4`). -/
noncomputable def SS4m (P n : ℕ) : ℂ :=
  ∑ p ∈ Fr P, Scomp p.1 p.2 ^ 4 * e (-((p.2 : ℝ) / p.1 * n))

/-- The box `[a₁, a₂]² × [1, R]²`. -/
abbrev Box4 (a₁ a₂ : ℤ) (R : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  Icc a₁ a₂ ×ˢ Icc a₁ a₂ ×ˢ I R ×ˢ I R

/-- `Q(x₁) + Q(x₂) + Q(y₁) + Q(y₂)`. -/
def S4 (z : ℤ × ℤ × ℤ × ℤ) : ℤ := Q z.1 + Q z.2.1 + Q z.2.2.1 + Q z.2.2.2

/-- `r₄(n)`. -/
def r4 (a₁ a₂ : ℤ) (R : ℕ) (n : ℤ) : ℕ := #{z ∈ Box4 a₁ a₂ R | S4 z = n}

lemma F4_eq (a₁ a₂ : ℤ) (R : ℕ) (α : ℝ) :
    F4m a₁ a₂ R α = ∑ z ∈ Box4 a₁ a₂ R, e (α * (S4 z : ℝ)) := by
  rw [F4m, sq, sq, fA, fQ]
  simp only [sum_product, S4, Int.cast_add, mul_add, e_add]
  simp only [← mul_sum, ← sum_mul]
  ring

lemma S4_range (a₁ a₂ : ℤ) (R : ℕ) (ha : 1 ≤ a₁) (z : ℤ × ℤ × ℤ × ℤ) (hz : z ∈ Box4 a₁ a₂ R) :
    0 ≤ S4 z ∧ S4 z ≤ 2 * a₂ ^ 3 + 2 * (R : ℤ) ^ 3 := by
  simp only [Box4, mem_product, mem_Icc] at hz
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩ := hz
  have q1 := Q_nonneg z.1 (by omega)
  have q2 := Q_nonneg z.2.1 (by omega)
  have q3 := Q_nonneg z.2.2.1 (by omega)
  have q4 := Q_nonneg z.2.2.2 (by omega)
  have u1 := six_Q z.1
  have u2 := six_Q z.2.1
  have u3 := Q_le z.2.2.1 R (by omega) h6
  have u4 := Q_le z.2.2.2 R (by omega) h8
  have c1 : z.1 ^ 3 ≤ a₂ ^ 3 := pow_le_pow_left₀ (by omega) h2 3
  have c2 : z.2.1 ^ 3 ≤ a₂ ^ 3 := pow_le_pow_left₀ (by omega) h4 3
  unfold S4
  constructor <;> nlinarith

/-- **Fourier formula.** `N·r₄(n) = ∑_{j<N} F(j/N)·e(−jn/N)`. -/
lemma r4_fourier (a₁ a₂ : ℤ) (R N : ℕ) (ha : 1 ≤ a₁) (hN : 2 * a₂ ^ 3 + 2 * (R : ℤ) ^ 3 < N)
    (n : ℕ) (hn : n < N) :
    (N : ℂ) * (r4 a₁ a₂ R n : ℂ) =
      ∑ j ∈ range N, F4m a₁ a₂ R ((j : ℝ) / N) * e (-((j : ℝ) / N * n)) := by
  have hN0 : 0 < N := by omega
  simp only [F4_eq, sum_mul]
  rw [sum_comm]
  rw [r4, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun z hz => ?_
  have hb := S4_range a₁ a₂ R ha z hz
  have hlt : |S4 z - (n : ℤ)| < N := by
    rw [abs_lt]; constructor <;> omega
  have := orth_zero N hN0 (S4 z - n) hlt
  rw [show ∑ j ∈ range N, e ((j : ℝ) / N * ((S4 z : ℤ) : ℝ)) *
      e (-((j : ℝ) / N * n)) = ∑ j ∈ range N, e ((j : ℝ) / N * ((S4 z - n : ℤ) : ℝ)) from
    sum_congr rfl fun j _ => by rw [← e_add]; congr 1; push_cast; ring, this]
  split_ifs with h1 h2 h2 <;> first | omega | simp

/-- The weighted major-arc part for `F = f_A²f_B²`. -/
noncomputable def Rw4 (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j ∈ range N, (wt N Λ₀ L j : ℂ) * F4m a₁ a₂ R ((j : ℝ) / N) *
    e (-((j : ℝ) / N * n))

/-- **Decomposition.** `r₄(n) = R_w(n) + E(n)`. -/
theorem r4_eq (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) (ha : 1 ≤ a₁)
    (hN : 2 * a₂ ^ 3 + 2 * (R : ℤ) ^ 3 < N) (hn : n < N) :
    (r4 a₁ a₂ R n : ℂ) = Rw4 a₁ a₂ R N Λ₀ L n + Ew4m a₁ a₂ R N Λ₀ L n := by
  have h := r4_fourier a₁ a₂ R N ha hN n hn
  have hN0' : 0 < N := by omega
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN0'.ne'
  have : (r4 a₁ a₂ R n : ℂ) = (1 / (N : ℂ)) * ((N : ℂ) * r4 a₁ a₂ R n) := by field_simp
  rw [this, h, Rw4, Ew4m, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast; field_simp; ring

/-! ### The main term -/

lemma fA_add_int (a₁ a₂ : ℤ) (α : ℝ) (k : ℤ) : fA a₁ a₂ (α + k) = fA a₁ a₂ α := by
  unfold fA
  refine sum_congr rfl fun x _ => ?_
  rw [add_mul, e_add, e_int_mul, mul_one]

lemma F4m_ι (a₁ a₂ : ℤ) (R N q a : ℕ) (m : ℤ) (hN : 0 < N) (hq : 0 < q) (hqN : q ∣ N) :
    F4m a₁ a₂ R ((ι N q a m : ℝ) / N) = F4m a₁ a₂ R ((a : ℝ) / q + (m : ℝ) / N) := by
  obtain ⟨k, hk⟩ := ι_div N q a m hN hq hqN
  have h1 : fA a₁ a₂ ((ι N q a m : ℝ) / N) = fA a₁ a₂ ((a : ℝ) / q + (m : ℝ) / N) := by
    rw [hk, sub_eq_add_neg, show -(k : ℝ) = ((-k : ℤ) : ℝ) by push_cast; ring, fA_add_int]
  rw [F4m, F4m, h1, fQ_ι N q a m hN hq hqN]

/-- `R_w(n)` as a sum over arcs. -/
lemma Rw4_arcs (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) (hN : 0 < N) (hdiv : ∀ q, 1 ≤ q → q ≤ Λ₀ → q ∣ N) :
    Rw4 a₁ a₂ R N Λ₀ L n = ∑ x ∈ Ix Λ₀ L, ((cnt L x.2 : ℂ) / ((N : ℂ) * L)) *
      F4m a₁ a₂ R ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) *
        e (-(((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) * n)) := by
  unfold Rw4 wt
  push_cast
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hp, -⟩ := mem_product.mp hx
  simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
  have hq : 0 < x.1.1 := hp.1.1.1
  have hqN := hdiv _ hp.1.1.1 hp.1.1.2
  rw [sum_eq_single (ι N x.1.1 x.1.2 x.2)]
  · rw [if_pos rfl, F4m_ι a₁ a₂ R N _ _ _ hN hq hqN, e_ι N _ _ _ hN hq hqN]
    push_cast; ring
  · intro j _ hj
    rw [if_neg (Ne.symm hj)]; simp
  · intro h
    exact absurd (mem_range.mpr (ι_lt N _ _ _ hN)) h

/-- The Fejér-weighted `q = 1` term (the singular integral). -/
noncomputable def J4w (a₁ a₂ : ℤ) (R N L n : ℕ) : ℂ :=
  (1 / ((N : ℂ) * L)) * ∑ m ∈ Ioo (-(L : ℤ)) L,
    (cnt L m : ℂ) * F4m a₁ a₂ R ((m : ℝ) / N) * e (-((m : ℝ) / N * n))

lemma fm_norm_fA_le (a₁ a₂ : ℤ) (h : a₁ ≤ a₂ + 1) (α : ℝ) :
    ‖fA a₁ a₂ α‖ ≤ ((a₂ - a₁ + 1 : ℤ) : ℝ) := by
  unfold fA
  calc _ ≤ ∑ x ∈ Icc a₁ a₂, ‖e (α * (Q x : ℝ))‖ := norm_sum_le _ _
    _ = (Icc a₁ a₂).card := by simp [norm_e]
    _ = ((a₂ - a₁ + 1 : ℤ) : ℝ) := by
        rw [Int.card_Icc]
        have : ((a₂ + 1 - a₁).toNat : ℤ) = a₂ - a₁ + 1 := by omega
        exact_mod_cast this

/-- `‖u²v² − u'²v'²‖ ≤ 2YR(Y + R)·E`. -/
lemma fm_sq_sq_sub (u u' v v' : ℂ) (Y R E : ℝ) (hu : ‖u‖ ≤ Y) (hu' : ‖u'‖ ≤ Y) (hv : ‖v‖ ≤ R)
    (hv' : ‖v'‖ ≤ R) (hdu : ‖u - u'‖ ≤ E) (hdv : ‖v - v'‖ ≤ E) :
    ‖u ^ 2 * v ^ 2 - u' ^ 2 * v' ^ 2‖ ≤ 2 * Y * R * (Y + R) * E := by
  have hY : 0 ≤ Y := le_trans (norm_nonneg _) hu
  have hR : 0 ≤ R := le_trans (norm_nonneg _) hv
  have hE : 0 ≤ E := le_trans (norm_nonneg _) hdu
  have e1 : u ^ 2 * v ^ 2 - u' ^ 2 * v' ^ 2 =
      (u - u') * (u + u') * v ^ 2 + u' ^ 2 * ((v - v') * (v + v')) := by ring
  have h1 : ‖u + u'‖ ≤ 2 * Y := by linarith [norm_add_le u u']
  have h2 : ‖v + v'‖ ≤ 2 * R := by linarith [norm_add_le v v']
  rw [e1]
  refine le_trans (norm_add_le _ _) ?_
  simp only [norm_mul, norm_pow]
  have a1 : ‖u - u'‖ * ‖u + u'‖ * ‖v‖ ^ 2 ≤ E * (2 * Y) * R ^ 2 :=
    mul_le_mul (mul_le_mul hdu h1 (norm_nonneg _) hE) (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (by positivity) (by positivity)
  have a2 : ‖u'‖ ^ 2 * (‖v - v'‖ * ‖v + v'‖) ≤ Y ^ 2 * (E * (2 * R)) :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu' 2) (mul_le_mul hdv h2 (norm_nonneg _) hE)
      (by positivity) (by positivity)
  nlinarith

/-- **Main term.** If on every arc `a/q + m/N` (`q ≤ Λ₀`, `|m| < L`) both `f_A` and `f_B` are
within `E` of `S(q, a)·f(m/N)`, then `|R_w(n) − 𝔖⁴(n)·J₄(n)| ≤ #Fr·(2L/N)·2YR(Y + R)·E`
with `Y = a₂ − a₁ + 1`. -/
theorem Rw4_main (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) (hN : 0 < N) (hL : 0 < L) (h12 : a₁ ≤ a₂ + 1)
    (hdiv : ∀ q, 1 ≤ q → q ≤ Λ₀ → q ∣ N) (E : ℝ)
    (hEA : ∀ p ∈ Fr Λ₀, ∀ m : ℤ, |m| < L →
      ‖fA a₁ a₂ ((p.2 : ℝ) / p.1 + (m : ℝ) / N) - Scomp p.1 p.2 * fA a₁ a₂ ((m : ℝ) / N)‖ ≤ E)
    (hEB : ∀ p ∈ Fr Λ₀, ∀ m : ℤ, |m| < L →
      ‖fQ ((p.2 : ℝ) / p.1 + (m : ℝ) / N) R - Scomp p.1 p.2 * fQ ((m : ℝ) / N) R‖ ≤ E) :
    ‖Rw4 a₁ a₂ R N Λ₀ L n - SS4m Λ₀ n * J4w a₁ a₂ R N L n‖ ≤
      (Fr Λ₀).card * (2 * (L : ℝ) / N) *
        (2 * ((a₂ - a₁ + 1 : ℤ) : ℝ) * R * (((a₂ - a₁ + 1 : ℤ) : ℝ) + R) * E) := by
  set Y : ℝ := ((a₂ - a₁ + 1 : ℤ) : ℝ)
  set Err : ℝ := 2 * Y * R * (Y + R) * E
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hprod : SS4m Λ₀ n * J4w a₁ a₂ R N L n = ∑ x ∈ Ix Λ₀ L, ((cnt L x.2 : ℂ) / ((N : ℂ) * L)) *
      ((Scomp x.1.1 x.1.2 * fA a₁ a₂ ((x.2 : ℝ) / N)) ^ 2 *
        (Scomp x.1.1 x.1.2 * fQ ((x.2 : ℝ) / N) R) ^ 2) *
        e (-(((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) * n)) := by
    rw [SS4m, J4w, sum_mul, sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have he : e (-((p.2 : ℝ) / p.1 * n)) * e (-((m : ℝ) / N * n)) =
        e (-(((p.2 : ℝ) / p.1 + (m : ℝ) / N) * n)) := by rw [← e_add]; congr 1; ring
    rw [← he, F4m]; ring
  rw [Rw4_arcs a₁ a₂ R N Λ₀ L n hN hdiv, hprod, ← sum_sub_distrib]
  have hterm : ∀ x ∈ Ix Λ₀ L, ‖((cnt L x.2 : ℂ) / ((N : ℂ) * L)) *
      F4m a₁ a₂ R ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) *
        e (-(((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) * n)) -
      ((cnt L x.2 : ℂ) / ((N : ℂ) * L)) *
        ((Scomp x.1.1 x.1.2 * fA a₁ a₂ ((x.2 : ℝ) / N)) ^ 2 *
          (Scomp x.1.1 x.1.2 * fQ ((x.2 : ℝ) / N) R) ^ 2) *
        e (-(((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) * n))‖ ≤
      (cnt L x.2 : ℝ) / (N * L) * Err := by
    intro x hx
    obtain ⟨hp, hm⟩ := mem_product.mp hx
    have hm' : |x.2| < L := abs_lt.mpr (mem_Ioo.mp hm)
    have hp' := hp
    simp only [Fr, mem_filter, mem_product, mem_Icc] at hp'
    have hS := norm_Scomp_le x.1.1 hp'.1.1.1 x.1.2
    have hu := fm_norm_fA_le a₁ a₂ h12 ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N)
    have hu' : ‖Scomp x.1.1 x.1.2 * fA a₁ a₂ ((x.2 : ℝ) / N)‖ ≤ Y := by
      rw [norm_mul]
      calc ‖Scomp x.1.1 x.1.2‖ * ‖fA a₁ a₂ ((x.2 : ℝ) / N)‖ ≤ 1 * Y :=
            mul_le_mul hS (fm_norm_fA_le a₁ a₂ h12 _) (norm_nonneg _) (by norm_num)
        _ = Y := one_mul _
    have hv := norm_fQ_le ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) R
    have hv' : ‖Scomp x.1.1 x.1.2 * fQ ((x.2 : ℝ) / N) R‖ ≤ R := by
      rw [norm_mul]
      calc ‖Scomp x.1.1 x.1.2‖ * ‖fQ ((x.2 : ℝ) / N) R‖ ≤ 1 * R :=
            mul_le_mul hS (norm_fQ_le _ _) (norm_nonneg _) (by norm_num)
        _ = R := one_mul _
    have h4 := fm_sq_sq_sub _ _ _ _ Y R E hu hu' hv hv' (hEA x.1 hp x.2 hm') (hEB x.1 hp x.2 hm')
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_e, mul_one]
    have hc : ‖((cnt L x.2 : ℂ) / ((N : ℂ) * L))‖ = (cnt L x.2 : ℝ) / (N * L) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    rw [hc, F4m]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  by_cases hF : (Fr Λ₀).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hF
    simp [Ix, hF]
  have hErr : 0 ≤ Err := by
    obtain ⟨p, hp⟩ := hF
    have h0 := hEA p hp 0 (by simp [hL])
    have hE : 0 ≤ E := le_trans (norm_nonneg _) h0
    have hY : 0 ≤ Y := le_trans (norm_nonneg _) (fm_norm_fA_le a₁ a₂ h12 0)
    positivity
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum hterm) ?_)
  rw [← sum_mul, sum_product]
  apply mul_le_mul_of_nonneg_right _ hErr
  have hm : ∀ p ∈ Fr Λ₀, ∑ m ∈ Ioo (-(L : ℤ)) L, (cnt L m : ℝ) / (N * L) ≤ 2 * (L : ℝ) / N := by
    intro p _
    calc ∑ m ∈ Ioo (-(L : ℤ)) L, (cnt L m : ℝ) / (N * L) ≤ ∑ _m ∈ Ioo (-(L : ℤ)) L, (L : ℝ) / (N * L) :=
          sum_le_sum fun m _ => div_le_div_of_nonneg_right (by exact_mod_cast cnt_le L m) (by positivity)
      _ = ((Ioo (-(L : ℤ)) L).card : ℝ) * ((L : ℝ) / (N * L)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * ((L : ℝ) / (N * L)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Int.card_Ioo]
          have : ((L : ℤ) - -(L : ℤ) - 1).toNat ≤ 2 * L := by omega
          exact_mod_cast this
      _ = 2 * (L : ℝ) / N := by field_simp
  calc ∑ p ∈ Fr Λ₀, ∑ m ∈ Ioo (-(L : ℤ)) L, (cnt L (p, m).2 : ℝ) / (N * L)
      ≤ ∑ _p ∈ Fr Λ₀, 2 * (L : ℝ) / N := sum_le_sum hm
    _ = (Fr Λ₀).card * (2 * (L : ℝ) / N) := by rw [sum_const, nsmul_eq_mul]

/-- The uniform near-rational approximation error at level `Λ₀` (from `major_approx_pow`). -/
noncomputable def Eapx (Λ₀ : ℕ) : ℝ :=
  144 * Cs ^ ((1 : ℝ) / 4) * (Λ₀ : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) * (1 + Real.log Λ₀)

lemma arc_approx (X₁ X₂ : ℤ) (N Λ₀ L : ℕ) (hN : 0 < N) (hX₁ : 0 ≤ X₁)
    (hLX : (12 * Λ₀ * L : ℝ) * (X₂ : ℝ) ^ 2 ≤ N) (p : ℕ × ℕ) (hp : p ∈ Fr Λ₀) (m : ℤ)
    (hm : |m| < L) :
    ‖GQ ((p.2 : ℝ) / p.1 + (m : ℝ) / N) X₁ X₂ - Scomp p.1 p.2 * GQ ((m : ℝ) / N) X₁ X₂‖ ≤
      Eapx Λ₀ := by
  simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
  obtain ⟨⟨⟨hq1, hqΛ⟩, -⟩, -, hcop⟩ := hp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : (1 : ℝ) ≤ p.1 := by exact_mod_cast hq1
  have hqΛr : (p.1 : ℝ) ≤ Λ₀ := by exact_mod_cast hqΛ
  have hcop' : IsCoprime (p.2 : ℤ) (p.1 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hβ : |(m : ℝ) / N| * (X₂ : ℝ) ^ 2 ≤ 1 / (12 * p.1) := by
    have hmL : |(m : ℝ)| ≤ L := by
      have : (|m| : ℤ) ≤ L := hm.le
      have h2 : ((|m| : ℤ) : ℝ) ≤ ((L : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2
    rw [abs_div, abs_of_pos hNr, div_mul_eq_mul_div, div_le_div_iff₀ hNr (by positivity)]
    have hX : 0 ≤ (X₂ : ℝ) ^ 2 := sq_nonneg _
    have h1 : |(m : ℝ)| * (X₂ : ℝ) ^ 2 * (12 * p.1) ≤ L * (X₂ : ℝ) ^ 2 * (12 * Λ₀) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hmL hX) (by linarith) (by positivity)
        (by positivity)
    nlinarith
  have h := major_approx_pow p.1 (by omega) (p.2 : ℤ) hcop' X₁ X₂ hX₁ ((m : ℝ) / N) hβ
  simp only [Int.cast_natCast] at h
  refine le_trans h ?_
  unfold Eapx
  have hc : (0 : ℝ) ≤ 3 / 4 + 1 / 40 := by norm_num
  have h1 : (p.1 : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) ≤ (Λ₀ : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) :=
    Real.rpow_le_rpow (by linarith) hqΛr hc
  have h2 : 1 + Real.log p.1 ≤ 1 + Real.log Λ₀ := by
    have := Real.log_le_log (by linarith) hqΛr; linarith
  have h3 : 0 ≤ 1 + Real.log p.1 := by have := Real.log_nonneg hqr; linarith
  have hCs : 0 ≤ 144 * Cs ^ ((1 : ℝ) / 4) := by have := Cs_pos; positivity
  have := mul_le_mul h1 h2 h3 (by positivity)
  calc 144 * Cs ^ ((1 : ℝ) / 4) * (p.1 : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) * (1 + Real.log p.1)
      = 144 * Cs ^ ((1 : ℝ) / 4) * ((p.1 : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) * (1 + Real.log p.1)) := by
        ring
    _ ≤ 144 * Cs ^ ((1 : ℝ) / 4) * ((Λ₀ : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) * (1 + Real.log Λ₀)) :=
        mul_le_mul_of_nonneg_left this hCs
    _ = _ := by ring

/-- **Main term, explicit.** With `12·Λ₀·L·a₂² ≤ N` and `12·Λ₀·L·R² ≤ N`,
`|R_w(n) − 𝔖⁴(n)·J₄(n)| ≤ #Fr·(2L/N)·2YR(Y + R)·E(Λ₀)`, `E(Λ₀) = 144·C_s^{1/4}·Λ₀^{3/4+1/40}·(1 + log Λ₀)`. -/
theorem Rw4_main_explicit (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) (hN : 0 < N) (hL : 0 < L) (ha : 1 ≤ a₁)
    (h12 : a₁ ≤ a₂ + 1) (hdiv : ∀ q, 1 ≤ q → q ≤ Λ₀ → q ∣ N)
    (hLA : (12 * Λ₀ * L : ℝ) * (a₂ : ℝ) ^ 2 ≤ N) (hLB : (12 * Λ₀ * L : ℝ) * (R : ℝ) ^ 2 ≤ N) :
    ‖Rw4 a₁ a₂ R N Λ₀ L n - SS4m Λ₀ n * J4w a₁ a₂ R N L n‖ ≤
      (Fr Λ₀).card * (2 * (L : ℝ) / N) *
        (2 * ((a₂ - a₁ + 1 : ℤ) : ℝ) * R * (((a₂ - a₁ + 1 : ℤ) : ℝ) + R) * Eapx Λ₀) :=
  Rw4_main a₁ a₂ R N Λ₀ L n hN hL h12 hdiv (Eapx Λ₀)
    (fun p hp m hm => arc_approx a₁ a₂ N Λ₀ L hN (by omega) hLA p hp m hm)
    (fun p hp m hm => arc_approx 1 R N Λ₀ L hN (by norm_num) (by exact_mod_cast hLB) p hp m hm)

end Weyl


#print axioms Weyl.r4_eq
#print axioms Weyl.Rw4_main_explicit
