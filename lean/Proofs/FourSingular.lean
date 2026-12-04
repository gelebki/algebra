import Proofs.FourMain

/-!
# Almost-all-4: the singular integral `J₄(n)` and its lower bound

* `J4w_eq`: `J₄(n) = ∑_{z ∈ [a₁,a₂]²×[1,R]²} (1/(NL))·|∑_{k<L} e(k(ΣQ(z) − n)/N)|²`, so `J₄(n)` is
  real (`J4w_im`) and
* `J4w_lower`: `Re J₄(n) ≥ (L/(4N))·#{z : |ΣQ(z) − n|·6L ≤ N}`.
* `count4`, `count_lower`: lattice-point counts; `J4w_lower_explicit` combines them:
  for `a₁ = ⌊P/2⌋ + 1`, `a₂ = P`, `10R ≤ P`, `0.07P³ ≤ n ≤ 0.18P³`, `200h ≤ P³`, `6Lh ≤ N`:
  `Re J₄(n) ≥ (L/(4N))·R²·(⌊P/10⌋ + 1)·⌊h/P²⌋`.
-/

namespace Weyl

open Complex Finset

/-- `J₄(n)` as a sum of nonnegative reals. -/
lemma J4w_eq (a₁ a₂ : ℤ) (R N L n : ℕ) :
    J4w a₁ a₂ R N L n = ∑ z ∈ Box4 a₁ a₂ R, (((1 / ((N : ℝ) * L)) *
      ‖∑ k ∈ range L, e ((((S4 z : ℤ) : ℝ) - n) / N * k)‖ ^ 2 : ℝ) : ℂ) := by
  rw [J4w, mul_sum]
  simp only [F4_eq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_mul, fejer, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_assoc (cnt L m : ℂ), show e ((m : ℝ) / N * ((S4 z : ℤ) : ℝ)) *
      e (-((m : ℝ) / N * n)) = e ((((S4 z : ℤ) : ℝ) - n) / N * m) by
    rw [← e_add]; congr 1; ring]
  push_cast; ring

/-- `J₄(n)` is real. -/
lemma J4w_im (a₁ a₂ : ℤ) (R N L n : ℕ) : (J4w a₁ a₂ R N L n).im = 0 := by
  rw [J4w_eq, Complex.im_sum]
  exact sum_eq_zero fun z _ => Complex.ofReal_im _

/-- **Lower bound.** `Re J₄(n) ≥ (L/(4N))·#{z : |ΣQ(z) − n|·6L ≤ N}`. -/
lemma J4w_lower (a₁ a₂ : ℤ) (R N L n : ℕ) (hN : 0 < N) (hL : 0 < L) :
    (L : ℝ) / (4 * N) * #{z ∈ Box4 a₁ a₂ R | |(((S4 z : ℤ) : ℝ) - n)| * (6 * L) ≤ N} ≤
      (J4w a₁ a₂ R N L n).re := by
  rw [J4w_eq, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
  refine sum_le_sum fun z _ => ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hnn : 0 ≤ (1 / ((N : ℝ) * L)) *
      ‖∑ k ∈ range L, e ((((S4 z : ℤ) : ℝ) - n) / N * k)‖ ^ 2 := by positivity
  split_ifs with h
  · have hθ : |(((S4 z : ℤ) : ℝ) - n) / N| * L ≤ 1 / 6 := by
      rw [abs_div, abs_of_pos hNr, div_mul_eq_mul_div, div_le_div_iff₀ hNr (by norm_num)]
      linarith
    have hl := fejer_lower L _ hθ
    have h2 : ((L : ℝ) / 2) ^ 2 ≤
        ‖∑ k ∈ range L, e ((((S4 z : ℤ) : ℝ) - n) / N * k)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hl 2
    calc (L : ℝ) / (4 * N) * 1 = (1 / ((N : ℝ) * L)) * ((L : ℝ) / 2) ^ 2 := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · simpa using hnn

/-! ### Counting -/

/-- `Q` is strictly increasing on `[1, ∞)`. -/
lemma fm_Q_lt (x y : ℤ) (hx : 1 ≤ x) (hxy : x < y) : Q x < Q y := by
  have h1 := Q_mono x y (by omega) hxy.le
  rcases eq_or_lt_of_le h1 with h | h
  · have := Q_inj x y hx (by omega) h; omega
  · exact h

/-- **One variable in `[a₁, X]`.** If `Q(a₁) ≤ u` and `u + 2h ≤ Q(X)`, some run of `⌊h/X²⌋`
consecutive `x ∈ [a₁, X]` has `u ≤ Q(x) ≤ u + 2h`. -/
lemma hitA (a₁ : ℤ) (X h : ℕ) (ha : 1 ≤ a₁) (hX : 1 ≤ X) (u : ℤ) : ∃ x₀ : ℤ, Q a₁ ≤ u →
    u + 2 * h ≤ Q X → ∀ i : ℕ, i < h / X ^ 2 →
      x₀ + i ∈ Icc a₁ (X : ℤ) ∧ u ≤ Q (x₀ + i) ∧ Q (x₀ + i) ≤ u + 2 * h := by
  obtain ⟨x₀, hx₀⟩ := hit X h hX u
  refine ⟨x₀, fun h1 h2 i hi => ?_⟩
  have hQa := Q_nonneg a₁ (by omega)
  obtain ⟨hI, hlo, hhi⟩ := hx₀ (by omega) h2 i hi
  refine ⟨?_, hlo, hhi⟩
  simp only [mem_Icc] at hI ⊢
  refine ⟨?_, hI.2⟩
  by_contra hc
  push Not at hc
  have := fm_Q_lt (x₀ + i) a₁ hI.1 hc
  omega

/-- **Lattice points.** If `a₁ ≤ b ≤ X`, `Q(a₁) + Q(b) + 2Q(R) + h ≤ n ≤ Q(X) + Q(a₁) − h`, then
at least `(b − a₁ + 1)·R²·⌊h/X²⌋` points `z ∈ [a₁, X]²×[1,R]²` have `|ΣQ(z) − n| ≤ h`. -/
lemma count4 (a₁ b : ℤ) (X R h : ℕ) (n : ℤ) (ha : 1 ≤ a₁) (hX : 1 ≤ X) (hb : b ≤ X)
    (hlo : Q a₁ + Q b + 2 * Q R + h ≤ n) (hhi : n + h ≤ Q X + Q a₁) :
    (b + 1 - a₁).toNat * R * R * (h / X ^ 2) ≤
      #{z ∈ Box4 a₁ X R | |S4 z - n| ≤ h} := by
  classical
  choose x₀ hx₀ using hitA a₁ X h ha hX
  set D : Finset ((ℤ × ℤ × ℤ) × ℕ) := (Icc a₁ b ×ˢ I R ×ˢ I R) ×ˢ range (h / X ^ 2)
  set φ : (ℤ × ℤ × ℤ) × ℕ → ℤ × ℤ × ℤ × ℤ := fun p =>
    (x₀ (n - h - (Q p.1.1 + Q p.1.2.1 + Q p.1.2.2)) + p.2, p.1.1, p.1.2.1, p.1.2.2)
  have hmaps : ∀ p ∈ D, φ p ∈ {z ∈ Box4 a₁ X R | |S4 z - n| ≤ h} := by
    intro p hp
    simp only [D, mem_product, mem_Icc, mem_range] at hp
    obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, hi⟩ := hp
    have q2a := Q_mono a₁ p.1.1 (by omega) h1
    have q2b := Q_mono p.1.1 b (by omega) h2
    have q3a := Q_nonneg p.1.2.1 (by omega)
    have q3b := Q_mono p.1.2.1 R (by omega) h4
    have q4a := Q_nonneg p.1.2.2 (by omega)
    have q4b := Q_mono p.1.2.2 R (by omega) h6
    obtain ⟨hI, hl, hr⟩ := hx₀ (n - h - (Q p.1.1 + Q p.1.2.1 + Q p.1.2.2)) (by omega) (by omega)
      p.2 hi
    rw [mem_filter]
    simp only [φ, Box4, mem_product, mem_Icc, S4]
    simp only [mem_Icc] at hI
    refine ⟨⟨hI, ⟨h1, by omega⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, ?_⟩
    rw [abs_le]; constructor <;> omega
  have hinj : Set.InjOn φ ↑D := by
    intro p _ p' _ he
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3, h4⟩ := he
    have hp1 : p.1 = p'.1 := Prod.ext h2 (Prod.ext h3 h4)
    rw [hp1] at h1
    exact Prod.ext hp1 (by omega)
  have := card_le_card_of_injOn φ hmaps hinj
  have hD : #D = (b + 1 - a₁).toNat * R * R * (h / X ^ 2) := by
    simp only [D, card_product, Int.card_Icc, card_range]
    have : ((R : ℤ) + 1 - 1).toNat = R := by omega
    rw [this]; ring
  rw [hD] at this
  exact this

/-- **Lattice points, explicit range.** For `P ≥ 100`, `a₁ = ⌊P/2⌋ + 1`, `a₂ = P`, `10R ≤ P`,
`7P³ ≤ 100n ≤ 18P³` and `200h ≤ P³`:
`#{z : |ΣQ(z) − n| ≤ h} ≥ R²·(⌊P/10⌋ + 1)·⌊h/P²⌋`. -/
theorem count_lower (P R h : ℕ) (n : ℤ) (hP : 100 ≤ P) (hR : 10 * R ≤ P)
    (hn1 : 7 * (P : ℤ) ^ 3 ≤ 100 * n) (hn2 : 100 * n ≤ 18 * (P : ℤ) ^ 3)
    (hh : 200 * h ≤ P ^ 3) :
    R ^ 2 * (P / 10 + 1) * (h / P ^ 2) ≤
      #{z ∈ Box4 ((P / 2 + 1 : ℕ) : ℤ) P R | |S4 z - n| ≤ h} := by
  set s := P / 2
  set t := P / 10
  have hs1 : 2 * s ≤ P := Nat.mul_div_le P 2
  have hs2 : P < 2 * s + 2 := by omega
  have ht1 : 10 * t ≤ P := Nat.mul_div_le P 10
  set a : ℤ := ((s + 1 : ℕ) : ℤ)
  set b : ℤ := a + t
  have hc := count4 a b P R h n (by simp [a]) (by omega) (by simp only [b, a]; push_cast; omega)
  have hbt : (b + 1 - a).toNat = t + 1 := by simp only [b]; omega
  rw [hbt] at hc
  have hRR : R ^ 2 * (t + 1) * (h / P ^ 2) = (t + 1) * R * R * (h / P ^ 2) := by ring
  rw [hRR]
  -- the cubic inequalities
  have ePr : (P : ℤ) ≥ 100 := by exact_mod_cast hP
  have eA := six_Q a
  have eB := six_Q b
  have eR := six_Q R
  have eP := six_Q P
  have ha0 : (1 : ℤ) ≤ a := by simp [a]
  have h2a : 2 * a ≤ (P : ℤ) + 2 := by simp only [a]; push_cast; omega
  have h2a' : (P : ℤ) < 2 * a := by simp only [a]; push_cast; omega
  have h10b : 10 * b ≤ 6 * (P : ℤ) + 10 := by simp only [b, a]; push_cast; omega
  have hb0 : 0 ≤ b := by simp only [b]; omega
  have h10R : 10 * (R : ℤ) ≤ P := by exact_mod_cast hR
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have hhz : 200 * (h : ℤ) ≤ (P : ℤ) ^ 3 := by exact_mod_cast hh
  have hh0 : (0 : ℤ) ≤ h := by positivity
  have cA : 8 * a ^ 3 ≤ ((P : ℤ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by omega) h2a 3; nlinarith
  have cB : 1000 * b ^ 3 ≤ (6 * (P : ℤ) + 10) ^ 3 := by
    have := pow_le_pow_left₀ (by omega) h10b 3; nlinarith
  have cR : 1000 * (R : ℤ) ^ 3 ≤ (P : ℤ) ^ 3 := by
    have := pow_le_pow_left₀ (by omega) h10R 3; nlinarith
  have cA' : (P : ℤ) ^ 3 ≤ 8 * a ^ 3 := by
    have := pow_le_pow_left₀ (by omega) h2a'.le 3; nlinarith
  have hlo : Q a + Q b + 2 * Q R + h ≤ n := by
    have hb3 : 0 ≤ b := hb0
    nlinarith [sq_nonneg (P : ℤ), mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ P) (by omega : (0 : ℤ) ≤ P))
      (by omega : (0 : ℤ) ≤ P - 100)]
  have hhi : n + h ≤ Q P + Q a := by
    nlinarith [sq_nonneg (P : ℤ), mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ P) (by omega : (0 : ℤ) ≤ P))
      (by omega : (0 : ℤ) ≤ P - 100)]
  exact hc hlo hhi

/-- **Singular integral, explicit lower bound.** With `a₁ = ⌊P/2⌋ + 1`, `a₂ = P`, `P ≥ 100`,
`10R ≤ P`, `7P³ ≤ 100n ≤ 18P³`, `200h ≤ P³` and `6Lh ≤ N`:
`J₄(n)` is real and `Re J₄(n) ≥ (L/(4N))·R²·(⌊P/10⌋ + 1)·⌊h/P²⌋`. -/
theorem J4w_lower_explicit (P R N L h n : ℕ) (hN : 0 < N) (hL : 0 < L) (hP : 100 ≤ P)
    (hR : 10 * R ≤ P) (hn1 : 7 * P ^ 3 ≤ 100 * n) (hn2 : 100 * n ≤ 18 * P ^ 3)
    (hh : 200 * h ≤ P ^ 3) (hLh : 6 * L * h ≤ N) :
    (L : ℝ) / (4 * N) * ((R ^ 2 * (P / 10 + 1) * (h / P ^ 2) : ℕ) : ℝ) ≤
      (J4w ((P / 2 + 1 : ℕ) : ℤ) P R N L n).re := by
  have hc := count_lower P R h n hP hR (by exact_mod_cast hn1) (by exact_mod_cast hn2) hh
  have hsub : {z ∈ Box4 ((P / 2 + 1 : ℕ) : ℤ) P R | |S4 z - (n : ℤ)| ≤ h} ⊆
      {z ∈ Box4 ((P / 2 + 1 : ℕ) : ℤ) P R | |(((S4 z : ℤ) : ℝ) - n)| * (6 * L) ≤ N} := by
    intro z hz
    simp only [mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    have h1 : |(((S4 z : ℤ) : ℝ) - n)| ≤ h := by
      have : ((|S4 z - (n : ℤ)| : ℤ) : ℝ) ≤ ((h : ℤ) : ℝ) := by exact_mod_cast hz.2
      push_cast at this ⊢; exact this
    have h2 : (6 * L * h : ℝ) ≤ N := by exact_mod_cast hLh
    have hLr : (0 : ℝ) ≤ 6 * L := by positivity
    nlinarith [abs_nonneg ((((S4 z : ℤ) : ℝ) - n))]
  have h3 := card_le_card hsub
  have h4 := J4w_lower ((P / 2 + 1 : ℕ) : ℤ) P R N L n hN hL
  have h5 : ((R ^ 2 * (P / 10 + 1) * (h / P ^ 2) : ℕ) : ℝ) ≤
      #{z ∈ Box4 ((P / 2 + 1 : ℕ) : ℤ) P R | |(((S4 z : ℤ) : ℝ) - n)| * (6 * L) ≤ N} := by
    exact_mod_cast le_trans hc h3
  exact le_trans (mul_le_mul_of_nonneg_left h5 (by positivity)) h4

end Weyl

#print axioms Weyl.J4w_im
#print axioms Weyl.J4w_lower
#print axioms Weyl.count_lower
#print axioms Weyl.J4w_lower_explicit
