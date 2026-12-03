import Proofs.Arcs

/-!
# Major arcs: the weighted decomposition `r₅ = R_w + E`

Each frequency `j < N` gets a weight `w(j) ∈ [0, 1]`: on the arc `ι(q, a, m)` it is the Fejér
weight `cnt(L, m)/L ≥ 1 − |m|/L`, and off the arcs it is `0`. Then

  r₅(n) = R_w(n) + E(n),  R_w(n) = (1/N)∑_j w(j) f(j/N)⁵ e(−jn/N),  E(n) = (1/N)∑_j (1 − w(j)) f(j/N)⁵ e(−jn/N).
-/

namespace Weyl

open Complex Finset

/-! ### Periodicity -/

lemma e_int_mul (k n : ℤ) : e ((k : ℝ) * n) = 1 := (e_eq_one_iff _).mpr ⟨k * n, by push_cast; ring⟩

lemma fQ_add_int (α : ℝ) (k : ℤ) (X : ℕ) : fQ (α + k) X = fQ α X := by
  unfold fQ
  refine sum_congr rfl fun x _ => ?_
  rw [add_mul, e_add, e_int_mul, mul_one]

/-- `ι(q, a, m)/N = a/q + m/N − k` for an integer `k`. -/
lemma ι_div (N q a : ℕ) (m : ℤ) (hN : 0 < N) (hq : 0 < q) (hqN : q ∣ N) :
    ∃ k : ℤ, (ι N q a m : ℝ) / N = (a : ℝ) / q + (m : ℝ) / N - k := by
  obtain ⟨u, hu⟩ := hqN
  have hNq : N / q = u := by rw [hu, Nat.mul_div_cancel_left _ hq]
  have h := ι_cast N q a m hN
  rw [hNq] at h
  set z : ℤ := ((a * u : ℕ) : ℤ) + m
  refine ⟨z / N, ?_⟩
  have hdm := Int.mul_ediv_add_emod z N
  have hι : ((ι N q a m : ℤ) : ℝ) = (z : ℝ) - N * ((z / N : ℤ) : ℝ) := by
    rw [h]; have := congrArg (fun w : ℤ => (w : ℝ)) hdm; push_cast at this ⊢; linarith
  have hz : (z : ℝ) = (a : ℝ) * u + m := by simp only [z]; push_cast; ring
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hNu : (N : ℝ) = q * u := by exact_mod_cast hu
  rw [show ((ι N q a m : ℤ) : ℝ) = (ι N q a m : ℝ) from rfl] at hι
  rw [hι, hz, hNu]
  have hur : (u : ℝ) ≠ 0 := by
    intro h0; apply hNr; rw [hNu, h0, mul_zero]
  field_simp

lemma fQ_ι (N q a : ℕ) (m : ℤ) (hN : 0 < N) (hq : 0 < q) (hqN : q ∣ N) (X : ℕ) :
    fQ ((ι N q a m : ℝ) / N) X = fQ ((a : ℝ) / q + (m : ℝ) / N) X := by
  obtain ⟨k, hk⟩ := ι_div N q a m hN hq hqN
  rw [hk, sub_eq_add_neg, show -(k : ℝ) = ((-k : ℤ) : ℝ) by push_cast; ring, fQ_add_int]

lemma e_ι (N q a : ℕ) (m : ℤ) (hN : 0 < N) (hq : 0 < q) (hqN : q ∣ N) (n : ℕ) :
    e (-((ι N q a m : ℝ) / N * n)) = e (-(((a : ℝ) / q + (m : ℝ) / N) * n)) := by
  obtain ⟨k, hk⟩ := ι_div N q a m hN hq hqN
  rw [hk, show -((((a : ℝ) / q + (m : ℝ) / N) - k) * n) =
      -(((a : ℝ) / q + (m : ℝ) / N) * n) + (k : ℝ) * (n : ℤ) by push_cast; ring, e_add,
    e_int_mul, mul_one]

/-! ### Fejér counts -/

lemma cnt_ge (L : ℕ) (m : ℤ) (hm : |m| < L) : L - m.natAbs ≤ cnt L m := by
  unfold cnt
  set T := {p ∈ range L ×ˢ range L | (p.1 : ℤ) - p.2 = m}
  have hmaps : ∀ k ∈ range (L - m.natAbs),
      (k + (if 0 ≤ m then m.natAbs else 0), k + (if 0 ≤ m then 0 else m.natAbs)) ∈ T := by
    intro k hk
    have hk' := mem_range.mp hk
    simp only [T, mem_filter, mem_product, mem_range]
    have hm' : m.natAbs < L := by rw [Int.abs_eq_natAbs] at hm; exact_mod_cast hm
    by_cases h : 0 ≤ m
    · simp only [h, ite_true]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [h, ite_false]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn (fun k => (k + (if 0 ≤ m then m.natAbs else 0),
      k + (if 0 ≤ m then 0 else m.natAbs))) (range (L - m.natAbs) : Set ℕ) := by
    intro k _ k' _ he
    simp only [Prod.mk.injEq] at he
    omega
  have := card_le_card_of_injOn _ hmaps hinj
  simpa using this

/-! ### The weights -/

/-- Arc indices `((q, a), m)`. -/
abbrev Ix (P L : ℕ) : Finset ((ℕ × ℕ) × ℤ) := Fr P ×ˢ Ioo (-(L : ℤ)) L

/-- The weight of frequency `j`. -/
noncomputable def wt (N P L : ℕ) (j : ℕ) : ℝ :=
  ∑ x ∈ Ix P L, if ι N x.1.1 x.1.2 x.2 = j then (cnt L x.2 : ℝ) / L else 0

section
variable (N P L : ℕ) (hN : 0 < N) (hdiv : ∀ q, 1 ≤ q → q ≤ P → q ∣ N) (hsep : 2 * L * P ^ 2 < N)
include hN hdiv hsep

lemma ι_injOn : Set.InjOn (fun x : (ℕ × ℕ) × ℤ => ι N x.1.1 x.1.2 x.2) ↑(Ix P L) := by
  intro x hx x' hx' he
  simp only [coe_product, Set.mem_prod, mem_coe, mem_Ioo] at hx hx'
  have hm : |x.2| < L := abs_lt.mpr hx.2
  have hm' : |x'.2| < L := abs_lt.mpr hx'.2
  obtain ⟨h1, h2⟩ := ι_inj N P L hN hdiv hsep x.1 x'.1 hx.1 hx'.1 x.2 x'.2 hm hm' he
  exact Prod.ext h1 h2

/-- On an arc, the weight is the Fejér weight. -/
lemma wt_on (x : (ℕ × ℕ) × ℤ) (hx : x ∈ Ix P L) :
    wt N P L (ι N x.1.1 x.1.2 x.2) = (cnt L x.2 : ℝ) / L := by
  unfold wt
  rw [sum_eq_single x]
  · simp
  · intro y hy hne
    rw [if_neg]
    intro he
    exact hne (ι_injOn N P L hN hdiv hsep hy hx he)
  · intro h; exact absurd hx h
end

lemma wt_off (N P L j : ℕ) (h : ∀ x ∈ Ix P L, ι N x.1.1 x.1.2 x.2 ≠ j) : wt N P L j = 0 := by
  unfold wt
  exact sum_eq_zero fun x hx => by rw [if_neg (h x hx)]

lemma wt_nonneg (N P L j : ℕ) : 0 ≤ wt N P L j := by
  unfold wt
  exact sum_nonneg fun x _ => by split_ifs <;> positivity

lemma wt_le_one (N P L : ℕ) (hN : 0 < N) (hdiv : ∀ q, 1 ≤ q → q ≤ P → q ∣ N)
    (hsep : 2 * L * P ^ 2 < N) (j : ℕ) : wt N P L j ≤ 1 := by
  by_cases h : ∃ x ∈ Ix P L, ι N x.1.1 x.1.2 x.2 = j
  · obtain ⟨x, hx, rfl⟩ := h
    rw [wt_on N P L hN hdiv hsep x hx]
    rcases Nat.eq_zero_or_pos L with hL | hL
    · simp [hL]
    · rw [div_le_one (by exact_mod_cast hL)]; exact_mod_cast cnt_le L x.2
  · push Not at h
    rw [wt_off N P L j h]; norm_num

/-! ### The decomposition and Parseval -/

/-- The weighted major-arc part. -/
noncomputable def Rw (X N P L n : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j ∈ range N, (wt N P L j : ℂ) * fQ ((j : ℝ) / N) X ^ 5 * e (-((j : ℝ) / N * n))

/-- The error `E(n) = r₅(n) − R_w(n)`. -/
noncomputable def Ew (X N P L n : ℕ) : ℂ :=
  ∑ j ∈ range N, ((1 - wt N P L j : ℝ) * fQ ((j : ℝ) / N) X ^ 5 / N) * e (-((j : ℝ) / N * n))

lemma rs_eq (X N P L n : ℕ) (hN : 5 * X ^ 3 < N) (hn : n < N) :
    (rs 5 X n : ℂ) = Rw X N P L n + Ew X N P L n := by
  have h := rs_fourier 5 X N hN n hn
  have hN0' : 0 < N := by omega
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN0'.ne'
  have : (rs 5 X n : ℂ) = (1 / (N : ℂ)) * ((N : ℂ) * rs 5 X n) := by field_simp
  rw [this, h, Rw, Ew, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast; field_simp; ring

/-- `∑_{n<N} |E(n)|² = (1/N)·∑_j (1 − w(j))²·|f(j/N)|¹⁰`. -/
lemma Ew_parseval (X N P L : ℕ) (hN : 0 < N) :
    ∑ n ∈ range N, ‖Ew X N P L n‖ ^ 2 =
      (1 / (N : ℝ)) * ∑ j ∈ range N, (1 - wt N P L j) ^ 2 * ‖fQ ((j : ℝ) / N) X‖ ^ 10 := by
  unfold Ew
  rw [parseval N hN (range N) subset_rfl, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast, norm_pow, Real.norm_eq_abs,
    div_pow, mul_pow, sq_abs, ← pow_mul]
  field_simp

/-! ### Bounding the error on the arcs -/

lemma pow10_add (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : (u + v) ^ 10 ≤ 2 ^ 10 * (u ^ 10 + v ^ 10) := by
  rcases le_total u v with h | h
  · have : u + v ≤ 2 * v := by linarith
    calc (u + v) ^ 10 ≤ (2 * v) ^ 10 := pow_le_pow_left₀ (by linarith) this 10
      _ = 2 ^ 10 * v ^ 10 := by ring
      _ ≤ 2 ^ 10 * (u ^ 10 + v ^ 10) := by nlinarith [pow_nonneg hu 10]
  · have : u + v ≤ 2 * u := by linarith
    calc (u + v) ^ 10 ≤ (2 * u) ^ 10 := pow_le_pow_left₀ (by linarith) this 10
      _ = 2 ^ 10 * u ^ 10 := by ring
      _ ≤ 2 ^ 10 * (u ^ 10 + v ^ 10) := by nlinarith [pow_nonneg hv 10]

lemma norm_fQ_le (α : ℝ) (X : ℕ) : ‖fQ α X‖ ≤ X := by
  unfold fQ
  refine le_trans (norm_sum_le _ _) ?_
  simp [norm_e]

/-- The uniform error of the near-rational approximation on the arcs. -/
noncomputable def errB (X N P L : ℕ) : ℝ :=
  Real.pi * ((L : ℝ) / N) * (6 * P) * ((X : ℝ) + 6 * P) ^ 3 + 12 * P

lemma arc_point (X N P L q a : ℕ) (m : ℤ) (hN : 0 < N) (hq : 1 ≤ q) (hqP : q ≤ P)
    (hm : |m| < L) :
    ‖fQ ((a : ℝ) / q + (m : ℝ) / N) X‖ ≤ ‖Scomp q a‖ * ‖fQ ((m : ℝ) / N) X‖ + errB X N P L := by
  have h := near_rational X q (by omega) (a : ℤ) ((m : ℝ) / N)
  simp only [Int.cast_natCast] at h
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hβ : |(m : ℝ) / N| ≤ (L : ℝ) / N := by
    rw [abs_div, abs_of_pos hNr]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm.le) hNr.le
  have hL' : ((6 * q * (X / (6 * q) + 1) : ℕ) : ℝ) ≤ (X : ℝ) + 6 * P := by
    have h1 := Nat.mul_div_le X (6 * q)
    have : 6 * q * (X / (6 * q) + 1) ≤ X + 6 * q := by rw [Nat.mul_add, mul_one]; omega
    have : ((6 * q * (X / (6 * q) + 1) : ℕ) : ℝ) ≤ (X : ℝ) + 6 * q := by exact_mod_cast this
    have hqP' : (q : ℝ) ≤ P := by exact_mod_cast hqP
    linarith
  have hqP' : (q : ℝ) ≤ P := by exact_mod_cast hqP
  have hE : Real.pi * |(m : ℝ) / N| * (6 * q) * ((6 * q * (X / (6 * q) + 1) : ℕ) : ℝ) ^ 3 + 12 * q
      ≤ errB X N P L := by
    unfold errB
    have h3 : ((6 * q * (X / (6 * q) + 1) : ℕ) : ℝ) ^ 3 ≤ ((X : ℝ) + 6 * P) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hL' 3
    have : Real.pi * |(m : ℝ) / N| * (6 * q) * ((6 * q * (X / (6 * q) + 1) : ℕ) : ℝ) ^ 3 ≤
        Real.pi * ((L : ℝ) / N) * (6 * P) * ((X : ℝ) + 6 * P) ^ 3 := by
      gcongr
    linarith
  calc ‖fQ ((a : ℝ) / q + (m : ℝ) / N) X‖
      = ‖(fQ ((a : ℝ) / q + (m : ℝ) / N) X - Scomp q a * fQ ((m : ℝ) / N) X) +
          Scomp q a * fQ ((m : ℝ) / N) X‖ := by ring_nf
    _ ≤ ‖fQ ((a : ℝ) / q + (m : ℝ) / N) X - Scomp q a * fQ ((m : ℝ) / N) X‖ +
          ‖Scomp q a * fQ ((m : ℝ) / N) X‖ := norm_add_le _ _
    _ ≤ errB X N P L + ‖Scomp q a‖ * ‖fQ ((m : ℝ) / N) X‖ := by
          rw [norm_mul]; exact add_le_add (le_trans h hE) le_rfl
    _ = _ := by ring

/-- The `m`-sum near `0`: `∑_{|m|<L} (m/L)²·|f(m/N)|¹⁰ ≤ 2L·X²·(2c₁² + 2c₂²·(N/L)²)`. -/
noncomputable def Bm (X N L : ℕ) (D : ℝ) : ℝ :=
  2 * L * (X : ℝ) ^ 2 * (2 * ((2 * X + 1) * ((4 * X + 2) * X)) ^ 2 +
    2 * ((2 * X + 1) * (4 * D) * (1 + Real.log ((X : ℝ) ^ 2)) / 2) ^ 2 * ((N : ℝ) / L) ^ 2)

lemma m_sum (X N L : ℕ) (hN : 0 < N) (hL : 0 < L) (hLX : L * (2 * X ^ 2) ≤ N)
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    ∑ m ∈ Ioo (-(L : ℤ)) L, ((m : ℝ) / L) ^ 2 * ‖fQ ((m : ℝ) / N) X‖ ^ 10 ≤ Bm X N L D := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set c1 : ℝ := (2 * X + 1) * ((4 * X + 2) * X)
  set c2 : ℝ := (2 * X + 1) * (4 * D) * (1 + Real.log ((X : ℝ) ^ 2)) / 2
  have hc1 : 0 ≤ c1 := by positivity
  have hlog : 0 ≤ Real.log ((X : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ X := by exact_mod_cast h
                                nlinarith)
  have hc2 : 0 ≤ c2 := by positivity
  have hterm : ∀ m ∈ Ioo (-(L : ℤ)) L, ((m : ℝ) / L) ^ 2 * ‖fQ ((m : ℝ) / N) X‖ ^ 10 ≤
      (X : ℝ) ^ 2 * (2 * c1 ^ 2 + 2 * c2 ^ 2 * ((N : ℝ) / L) ^ 2) := by
    intro m hm
    have hm' : |m| < L := abs_lt.mpr (mem_Ioo.mp hm)
    by_cases h0 : m = 0
    · subst h0; simp; positivity
    · have hmr : (0 : ℝ) < |(m : ℝ)| := by
        rw [abs_pos]; exact_mod_cast h0
      have hβ0 : 0 < |(m : ℝ) / N| := by rw [abs_div, abs_of_pos hNr]; positivity
      have hβ : |(m : ℝ) / N| * (2 * (X : ℝ) ^ 2) ≤ 1 := by
        rw [abs_div, abs_of_pos hNr, div_mul_eq_mul_div, div_le_one hNr]
        have : (|(m : ℝ)|) ≤ L := by exact_mod_cast hm'.le
        have h2 : ((L * (2 * X ^ 2) : ℕ) : ℝ) ≤ N := by exact_mod_cast hLX
        push_cast at h2
        nlinarith [sq_nonneg (X : ℝ)]
      have hsb := small_beta ((m : ℝ) / N) X hβ0 hβ D hD0 hD
      have hB : ‖fQ ((m : ℝ) / N) X‖ ^ 4 ≤ c1 + c2 * ((N : ℝ) / |(m : ℝ)|) := by
        refine le_trans hsb (le_of_eq ?_)
        rw [abs_div, abs_of_pos hNr]
        simp only [c1, c2]; field_simp
      have hf := norm_fQ_le ((m : ℝ) / N) X
      have hsplit : ‖fQ ((m : ℝ) / N) X‖ ^ 10 =
          ‖fQ ((m : ℝ) / N) X‖ ^ 2 * (‖fQ ((m : ℝ) / N) X‖ ^ 4) ^ 2 := by ring
      have hq : ((m : ℝ) / L) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        have : |(m : ℝ)| ≤ L := by exact_mod_cast hm'.le
        nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
      have hB2 : (‖fQ ((m : ℝ) / N) X‖ ^ 4) ^ 2 ≤ (c1 + c2 * ((N : ℝ) / |(m : ℝ)|)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB 2
      have hsq : (c1 + c2 * ((N : ℝ) / |(m : ℝ)|)) ^ 2 ≤
          2 * c1 ^ 2 + 2 * (c2 * ((N : ℝ) / |(m : ℝ)|)) ^ 2 := by
        nlinarith [sq_nonneg (c1 - c2 * ((N : ℝ) / |(m : ℝ)|))]
      have hmid : ((m : ℝ) / L) ^ 2 * (c2 * ((N : ℝ) / |(m : ℝ)|)) ^ 2 = c2 ^ 2 * ((N : ℝ) / L) ^ 2 := by
        rw [div_pow, mul_pow, div_pow, ← sq_abs (m : ℝ)]; field_simp
      calc ((m : ℝ) / L) ^ 2 * ‖fQ ((m : ℝ) / N) X‖ ^ 10
          = ‖fQ ((m : ℝ) / N) X‖ ^ 2 * (((m : ℝ) / L) ^ 2 * (‖fQ ((m : ℝ) / N) X‖ ^ 4) ^ 2) := by
            rw [hsplit]; ring
        _ ≤ (X : ℝ) ^ 2 * (((m : ℝ) / L) ^ 2 * (2 * c1 ^ 2 + 2 * (c2 * ((N : ℝ) / |(m : ℝ)|)) ^ 2)) := by
            apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf 2) _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left (le_trans hB2 hsq) (by positivity)
        _ = (X : ℝ) ^ 2 * (2 * c1 ^ 2 * ((m : ℝ) / L) ^ 2 + 2 * (((m : ℝ) / L) ^ 2 *
              (c2 * ((N : ℝ) / |(m : ℝ)|)) ^ 2)) := by ring
        _ ≤ (X : ℝ) ^ 2 * (2 * c1 ^ 2 + 2 * c2 ^ 2 * ((N : ℝ) / L) ^ 2) := by
            rw [hmid]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
  calc ∑ m ∈ Ioo (-(L : ℤ)) L, ((m : ℝ) / L) ^ 2 * ‖fQ ((m : ℝ) / N) X‖ ^ 10
      ≤ ∑ _m ∈ Ioo (-(L : ℤ)) L, (X : ℝ) ^ 2 * (2 * c1 ^ 2 + 2 * c2 ^ 2 * ((N : ℝ) / L) ^ 2) :=
        sum_le_sum hterm
    _ = ((Ioo (-(L : ℤ)) L).card : ℝ) * ((X : ℝ) ^ 2 * (2 * c1 ^ 2 + 2 * c2 ^ 2 * ((N : ℝ) / L) ^ 2)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * L) * ((X : ℝ) ^ 2 * (2 * c1 ^ 2 + 2 * c2 ^ 2 * ((N : ℝ) / L) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Int.card_Ioo]
        have : ((L : ℤ) - -(L : ℤ) - 1).toNat ≤ 2 * L := by omega
        exact_mod_cast this
    _ = Bm X N L D := by simp only [Bm, c1, c2]; ring

/-- `∑_{|m|<L} (m/L)² ≤ 2L`. -/
lemma m_sq_sum (L : ℕ) : ∑ m ∈ Ioo (-(L : ℤ)) L, ((m : ℝ) / L) ^ 2 ≤ 2 * L := by
  have hterm : ∀ m ∈ Ioo (-(L : ℤ)) L, ((m : ℝ) / L) ^ 2 ≤ 1 := by
    intro m hm
    have hm' : |m| < L := abs_lt.mpr (mem_Ioo.mp hm)
    have hL : (0 : ℝ) < L := by
      have : (0 : ℤ) < L := lt_of_le_of_lt (abs_nonneg m) hm'
      exact_mod_cast this
    rw [div_pow, div_le_one (by positivity)]
    have : |(m : ℝ)| ≤ L := by exact_mod_cast hm'.le
    nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
  calc ∑ m ∈ Ioo (-(L : ℤ)) L, ((m : ℝ) / L) ^ 2 ≤ ∑ _m ∈ Ioo (-(L : ℤ)) L, (1 : ℝ) :=
        sum_le_sum hterm
    _ = ((Ioo (-(L : ℤ)) L).card : ℝ) := by simp
    _ ≤ 2 * L := by
        rw [Int.card_Ioo]
        have : ((L : ℤ) - -(L : ℤ) - 1).toNat ≤ 2 * L := by omega
        exact_mod_cast this

/-- **The error term.** With arcs `q ≤ P`, Fejér half-width `L`, Dirichlet parameter `K`:

  `(1/N)·∑_j (1 − w(j))²·|f(j/N)|¹⁰ ≤ √(Bminor)·J₄(X) + (2¹⁰/N)·(Σ₁₀·B_m + #Fr·2L·err¹⁰)`,

where `Σ₁₀ = ∑_{a/q} |S(q, a)|¹⁰`. -/
theorem Ew_bound (X N P L K : ℕ) (hN5 : 5 * X ^ 3 < N) (hdiv : ∀ q, 1 ≤ q → q ≤ P → q ∣ N)
    (hsep : 2 * L * P ^ 2 < N) (hKL : (N : ℝ) / K < L) (hP : 0 < P) (hPK : P ≤ K) (hL : 0 < L)
    (hLX : L * (2 * X ^ 2) ≤ N) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    (1 / (N : ℝ)) * ∑ j ∈ range N, (1 - wt N P L j) ^ 2 * ‖fQ ((j : ℝ) / N) X‖ ^ 10 ≤
      Real.sqrt (Bminor X P K D) * J4 X + 2 ^ 10 / N *
        ((∑ p ∈ Fr P, ‖Scomp p.1 p.2‖ ^ 10) * Bm X N L D +
          (Fr P).card * (2 * L) * errB X N P L ^ 10) := by
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set h : ℕ → ℝ := fun j => (1 - wt N P L j) ^ 2 * ‖fQ ((j : ℝ) / N) X‖ ^ 10
  have hh0 : ∀ j, 0 ≤ h j := fun j => by positivity
  rw [← sum_sdiff (Maj_subset N P K)]
  -- minor frequencies
  have hminor : (1 / (N : ℝ)) * ∑ j ∈ range N \ Maj N P K, h j ≤
      Real.sqrt (Bminor X P K D) * J4 X := by
    have hU := minor_bound 5 X N (by norm_num) hN5 (Maj N P K) (Real.sqrt (Bminor X P K D))
      (Real.sqrt_nonneg _) (by
        intro j hj
        have h4 := minor_weyl N X P K hP (lt_of_lt_of_le hP hPK) D hD0 hD j hj
        rw [Real.le_sqrt (by positivity) (le_trans (by positivity) h4)]
        calc (‖fQ ((j : ℝ) / N) X‖ ^ 2) ^ 2 = ‖fQ ((j : ℝ) / N) X‖ ^ 4 := by ring
          _ ≤ Bminor X P K D := h4)
    simp only [show 5 - 4 = 1 from rfl, pow_one, show 2 * 5 = 10 from rfl] at hU
    refine le_trans ?_ hU
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun j _ => ?_
    have hw0 := wt_nonneg N P L j
    have hw1 := wt_le_one N P L hN hdiv hsep j
    have : (1 - wt N P L j) ^ 2 ≤ 1 := by nlinarith
    calc h j = (1 - wt N P L j) ^ 2 * ‖fQ ((j : ℝ) / N) X‖ ^ 10 := rfl
      _ ≤ 1 * ‖fQ ((j : ℝ) / N) X‖ ^ 10 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  -- major frequencies: each lies on a unique arc
  set ι' : (ℕ × ℕ) × ℤ → ℕ := fun x => ι N x.1.1 x.1.2 x.2
  have hsub : Maj N P K ⊆ (Ix P L).image ι' := by
    intro j hj
    obtain ⟨p, hp, m, hm, hι⟩ := cover_maj N P K L hN hdiv hKL j hj
    exact mem_image.mpr ⟨(p, m), mem_product.mpr ⟨hp, mem_Ioo.mpr (abs_lt.mp hm)⟩, hι⟩
  have hmaj : ∑ j ∈ Maj N P K, h j ≤ ∑ x ∈ Ix P L,
      ((x.2 : ℝ) / L) ^ 2 * ‖fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X‖ ^ 10 := by
    calc ∑ j ∈ Maj N P K, h j ≤ ∑ j ∈ (Ix P L).image ι', h j :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hh0 _
      _ = ∑ x ∈ Ix P L, h (ι' x) := sum_image (ι_injOn N P L hN hdiv hsep)
      _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hp, hm⟩ := mem_product.mp hx
          have hm' : |x.2| < L := abs_lt.mpr (mem_Ioo.mp hm)
          simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
          have hq : 0 < x.1.1 := hp.1.1.1
          have hqN : x.1.1 ∣ N := hdiv _ hp.1.1.1 hp.1.1.2
          simp only [h, ι']
          rw [wt_on N P L hN hdiv hsep x hx, fQ_ι N _ _ _ hN hq hqN]
          have hc := cnt_ge L x.2 hm'
          have hcL := cnt_le L x.2
          have h1 : 0 ≤ 1 - (cnt L x.2 : ℝ) / L := by
            rw [sub_nonneg, div_le_one hLr]; exact_mod_cast hcL
          have h2 : 1 - (cnt L x.2 : ℝ) / L ≤ |(x.2 : ℝ)| / L := by
            rw [show 1 - (cnt L x.2 : ℝ) / L = ((L : ℝ) - cnt L x.2) / L by field_simp]
            apply div_le_div_of_nonneg_right _ hLr.le
            have : ((L - x.2.natAbs : ℕ) : ℝ) ≤ cnt L x.2 := by exact_mod_cast hc
            have hna : ((x.2.natAbs : ℕ) : ℝ) = |(x.2 : ℝ)| := by
              rw [Nat.cast_natAbs, Int.cast_abs]
            have hle : x.2.natAbs ≤ L := by
              have : |x.2| = (x.2.natAbs : ℤ) := Int.abs_eq_natAbs x.2
              omega
            rw [Nat.cast_sub hle, hna] at this
            linarith
          have h3 : (1 - (cnt L x.2 : ℝ) / L) ^ 2 ≤ ((x.2 : ℝ) / L) ^ 2 := by
            rw [div_pow, ← sq_abs (x.2 : ℝ), ← div_pow]
            exact pow_le_pow_left₀ h1 h2 2
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
  -- the arcs
  have harc : ∑ x ∈ Ix P L, ((x.2 : ℝ) / L) ^ 2 * ‖fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X‖ ^ 10
      ≤ 2 ^ 10 * ((∑ p ∈ Fr P, ‖Scomp p.1 p.2‖ ^ 10) * Bm X N L D +
          (Fr P).card * (2 * L) * errB X N P L ^ 10) := by
    have herr0 : 0 ≤ errB X N P L := by unfold errB; positivity
    have hpt : ∀ x ∈ Ix P L, ((x.2 : ℝ) / L) ^ 2 * ‖fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X‖ ^ 10
        ≤ 2 ^ 10 * (‖Scomp x.1.1 x.1.2‖ ^ 10 * (((x.2 : ℝ) / L) ^ 2 * ‖fQ ((x.2 : ℝ) / N) X‖ ^ 10) +
          ((x.2 : ℝ) / L) ^ 2 * errB X N P L ^ 10) := by
      intro x hx
      obtain ⟨hp, hm⟩ := mem_product.mp hx
      have hm' : |x.2| < L := abs_lt.mpr (mem_Ioo.mp hm)
      simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
      have hap := arc_point X N P L x.1.1 x.1.2 x.2 hN hp.1.1.1 hp.1.1.2 hm'
      have hpw := pow10_add (‖Scomp x.1.1 x.1.2‖ * ‖fQ ((x.2 : ℝ) / N) X‖) (errB X N P L)
        (by positivity) herr0
      have h10 : ‖fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X‖ ^ 10 ≤
          2 ^ 10 * ((‖Scomp x.1.1 x.1.2‖ * ‖fQ ((x.2 : ℝ) / N) X‖) ^ 10 + errB X N P L ^ 10) :=
        le_trans (pow_le_pow_left₀ (norm_nonneg _) hap 10) hpw
      calc ((x.2 : ℝ) / L) ^ 2 * ‖fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X‖ ^ 10
          ≤ ((x.2 : ℝ) / L) ^ 2 * (2 ^ 10 * ((‖Scomp x.1.1 x.1.2‖ * ‖fQ ((x.2 : ℝ) / N) X‖) ^ 10 +
              errB X N P L ^ 10)) := mul_le_mul_of_nonneg_left h10 (by positivity)
        _ = _ := by ring
    refine le_trans (sum_le_sum hpt) ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_add_distrib, sum_product, sum_product]
    apply add_le_add
    · rw [sum_mul]
      refine sum_le_sum fun p _ => ?_
      dsimp only
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (m_sum X N L hN hL hLX D hD0 hD) (by positivity)
    · calc ∑ p ∈ Fr P, ∑ m ∈ Ioo (-(L : ℤ)) L, ((m : ℝ) / L) ^ 2 * errB X N P L ^ 10
          = ∑ _p ∈ Fr P, (∑ m ∈ Ioo (-(L : ℤ)) L, ((m : ℝ) / L) ^ 2) * errB X N P L ^ 10 := by
            refine sum_congr rfl fun p _ => ?_; rw [sum_mul]
        _ ≤ ∑ _p ∈ Fr P, (2 * L) * errB X N P L ^ 10 :=
            sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (m_sq_sum L) (by positivity)
        _ = (Fr P).card * (2 * L) * errB X N P L ^ 10 := by rw [sum_const, nsmul_eq_mul]; ring
  rw [mul_add]
  have h1 : (1 / (N : ℝ)) * ∑ j ∈ Maj N P K, h j ≤ (1 / (N : ℝ)) * (2 ^ 10 *
      ((∑ p ∈ Fr P, ‖Scomp p.1 p.2‖ ^ 10) * Bm X N L D + (Fr P).card * (2 * L) * errB X N P L ^ 10)) :=
    mul_le_mul_of_nonneg_left (le_trans hmaj harc) (by positivity)
  have h2 : (1 / (N : ℝ)) * (2 ^ 10 *
      ((∑ p ∈ Fr P, ‖Scomp p.1 p.2‖ ^ 10) * Bm X N L D + (Fr P).card * (2 * L) * errB X N P L ^ 10)) =
      2 ^ 10 / N * ((∑ p ∈ Fr P, ‖Scomp p.1 p.2‖ ^ 10) * Bm X N L D +
        (Fr P).card * (2 * L) * errB X N P L ^ 10) := by ring
  linarith [hminor, h1, h2]

end Weyl

#print axioms Weyl.Ew_bound

#print axioms Weyl.wt_le_one
