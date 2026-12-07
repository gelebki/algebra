import Proofs.SixDyadic

/-!
# The seven-term template reduction

`Q(x) = (x³ − x)/6`. Fix `h ≥ 1`, an index `r ≥ 0` and `R` with `n = Q(r) + hR`. A template is a triple `(a, b, c)`
of positive integers. Write `A = a³ + b³ + c³`, `B = a + b + c`, and let `m ≤ a, b, c` with `m ≥ 1`.

* **`seven_of_template`:** suppose `3R = h²A − B + 3M` (so `M` is an integer), `M = ax² + by² + cz²` and
  `0 ≤ M ≤ m³h²`. Then `|x| ≤ ah`, `|y| ≤ bh`, `|z| ≤ ch` (the box is automatic), and
  `n = Q(r) + Σ (Q(ah + x) + Q(ah − x))` is a sum of at most seven tetrahedral numbers, with indices
  `r, ah ± x, bh ± y, ch ± z`, all nonnegative.
* **`three_dvd_template`:** for `h = 2ᵏ`, `3 ∣ h²A − B`, so `M = R − (h²A − B)/3` is an integer.
* **`rep112`, `rep122`:** `2M = p² + q² + w² → M = x² + y² + 2z²`, and `M = p² + q² + w² → M = x² + 2y² + 2z²`.
  These are elementary changes of variables that reduce the rows `(1,1,2)` and `(1,2,2)` to the three-square
  theorem.
* **`seven_of_111_mod8`, `seven_of_122_mod8`:** the rows `(1,1,1)` and `(1,2,2)`, using the repository's
  kernel-checked 8m+3 three-square theorem. They need `M ≡ 3 (mod 8)`. The full Legendre theorem, which is not in
  Mathlib, would give every `M ≠ 4ˢ(8t + 7)`.
-/

namespace Weyl

open Simplex

lemma abs_le_of_template {a h x M m : ℤ} (ha : 0 < a) (hh : 0 ≤ h) (hm : 0 < m) (hma : m ≤ a)
    (hx : a * x ^ 2 ≤ M) (hM : M ≤ m ^ 3 * h ^ 2) : |x| ≤ a * h := by
  have h1 : m ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hm.le hma 3
  have h2 : a * x ^ 2 ≤ a * (a * h) ^ 2 := by
    calc a * x ^ 2 ≤ m ^ 3 * h ^ 2 := hx.trans hM
      _ ≤ a ^ 3 * h ^ 2 := by nlinarith [sq_nonneg h]
      _ = a * (a * h) ^ 2 := by ring
  have h3 : x ^ 2 ≤ (a * h) ^ 2 := le_of_mul_le_mul_left h2 ha
  have := sq_le_sq.mp h3
  rwa [abs_of_nonneg (by positivity : 0 ≤ a * h)] at this

/-- **The template reduction.** -/
theorem seven_of_template (n r h a b c m : ℕ) (R M x y z : ℤ) (hm : 1 ≤ m) (hma : m ≤ a) (hmb : m ≤ b)
    (hmc : m ≤ c) (hn : (n : ℤ) = Q r + h * R)
    (hR : 3 * R = (h : ℤ) ^ 2 * (a ^ 3 + b ^ 3 + c ^ 3) - (a + b + c) + 3 * M)
    (hrep : M = a * x ^ 2 + b * y ^ 2 + c * z ^ 2) (_hM0 : 0 ≤ M) (hMc : M ≤ (m : ℤ) ^ 3 * h ^ 2) :
    SumOfAtMost 3 7 n := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hx := abs_le_of_template (a := a) (h := h) (x := x) (M := M) (m := m) (by exact_mod_cast (show 0 < a by omega))
    (by positivity) hm' (by exact_mod_cast hma) (by rw [hrep]; nlinarith [sq_nonneg y, sq_nonneg z]) hMc
  have hy := abs_le_of_template (a := b) (h := h) (x := y) (M := M) (m := m) (by exact_mod_cast (show 0 < b by omega))
    (by positivity) hm' (by exact_mod_cast hmb) (by rw [hrep]; nlinarith [sq_nonneg x, sq_nonneg z]) hMc
  have hz := abs_le_of_template (a := c) (h := h) (x := z) (M := M) (m := m) (by exact_mod_cast (show 0 < c by omega))
    (by positivity) hm' (by exact_mod_cast hmc) (by rw [hrep]; nlinarith [sq_nonneg x, sq_nonneg y]) hMc
  rw [abs_le] at hx hy hz
  set ah : ℤ := (a : ℤ) * h; set bh : ℤ := (b : ℤ) * h; set ch : ℤ := (c : ℤ) * h
  have e1 := pair_even ah x; have e2 := pair_even bh y; have e3 := pair_even ch z
  have q1 := six_Q ah; have q2 := six_Q bh; have q3 := six_Q ch
  have := Tetrahedral.sumOfAtMost_of_tets
    [r, (ah + x).toNat, (ah - x).toNat, (bh + y).toNat, (bh - y).toNat, (ch + z).toNat, (ch - z).toNat] n ?_
  · simpa using this
  have hz' : ((([r, (ah + x).toNat, (ah - x).toNat, (bh + y).toNat, (bh - y).toNat, (ch + z).toNat,
      (ch - z).toNat].map Tetrahedral.tet).sum : ℕ) : ℤ) = n := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [tet_eq_Q', Int.toNat_of_nonneg (show (0 : ℤ) ≤ ah + x by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ ah - x by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ bh + y by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ bh - y by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ ch + z by linarith),
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ ch - z by linarith)]
    have key : 3 * ((h : ℤ) * R) = 3 * ((Q ah + Q ah) + (Q bh + Q bh) + (Q ch + Q ch) + h * M) := by
      have : 3 * ((h : ℤ) * R) = h * (3 * R) := by ring
      rw [this, hR]; simp only [ah, bh, ch] at q1 q2 q3; linear_combination (-1 : ℤ) * q1 - q2 - q3
    rw [hn]
    have hhR : (h : ℤ) * R = (Q ah + Q ah) + (Q bh + Q bh) + (Q ch + Q ch) + h * M := by linarith
    rw [hhR, hrep]
    linear_combination e1 + e2 + e3
  exact_mod_cast hz'

/-- **Integrality** for dyadic `h`. -/
theorem three_dvd_template (k a b c : ℕ) :
    (3 : ℤ) ∣ ((2 : ℤ) ^ k) ^ 2 * (a ^ 3 + b ^ 3 + c ^ 3) - (a + b + c) := by
  have h4 : (3 : ℤ) ∣ ((2 : ℤ) ^ k) ^ 2 - 1 := by
    rw [← pow_mul, pow_mul']
    have := sub_dvd_pow_sub_pow ((2 : ℤ) ^ 2) 1 k
    simpa using this
  have ha := six_dvd (a : ℤ); have hb := six_dvd (b : ℤ); have hc := six_dvd (c : ℤ)
  have : ((2 : ℤ) ^ k) ^ 2 * (a ^ 3 + b ^ 3 + c ^ 3) - (a + b + c) =
      (((2 : ℤ) ^ k) ^ 2 - 1) * (a ^ 3 + b ^ 3 + c ^ 3) + ((a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c)) := by ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_right h4 _)
    (dvd_add (dvd_add ((dvd_trans ⟨2, by norm_num⟩ ha)) (dvd_trans ⟨2, by norm_num⟩ hb)) (dvd_trans ⟨2, by norm_num⟩ hc))

lemma half_pair (M p q w : ℤ) (hpq : Even (p + q)) (hw : Even w) (h : 2 * M = p ^ 2 + q ^ 2 + w ^ 2) :
    ∃ x y z : ℤ, M = x ^ 2 + y ^ 2 + 2 * z ^ 2 := by
  obtain ⟨s, hs⟩ := hpq; obtain ⟨t, ht⟩ := hw
  refine ⟨s, p - s, t, ?_⟩
  have hq : q = s + s - p := by linarith
  rw [hq, ht] at h; linarith [h]

/-- **Row (1,1,2) reduces to three squares.** -/
theorem rep112 (M p q w : ℤ) (h : 2 * M = p ^ 2 + q ^ 2 + w ^ 2) : ∃ x y z : ℤ, M = x ^ 2 + y ^ 2 + 2 * z ^ 2 := by
  rcases Int.even_or_odd p with hp | hp <;> rcases Int.even_or_odd q with hq | hq <;>
    rcases Int.even_or_odd w with hw | hw
  · exact half_pair M p q w (hp.add hq) hw h
  · exfalso; obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; obtain ⟨c, hc⟩ := hw; subst ha hb hc
    have : (2 : ℤ) * M = 2 * (2 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 + 2 * c) + 1 := by linarith [h]
    omega
  · exfalso; obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; obtain ⟨c, hc⟩ := hw; subst ha hb hc
    have : (2 : ℤ) * M = 2 * (2 * a ^ 2 + 2 * b ^ 2 + 2 * b + 2 * c ^ 2) + 1 := by linarith [h]
    omega
  · exact half_pair M q w p (hq.add_odd hw) hp (by linarith [h])
  · exfalso; obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; obtain ⟨c, hc⟩ := hw; subst ha hb hc
    have : (2 : ℤ) * M = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * c ^ 2) + 1 := by linarith [h]
    omega
  · exact half_pair M p w q (hp.add_odd hw) hq (by linarith [h])
  · exact half_pair M p q w (hp.add_odd hq) hw h
  · exfalso; obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; obtain ⟨c, hc⟩ := hw; subst ha hb hc
    have : (2 : ℤ) * M = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 2 * c ^ 2 + 2 * c + 1) + 1 := by linarith [h]
    omega

lemma pair_to_two (M p q w : ℤ) (hpq : Even (p + q)) (h : M = p ^ 2 + q ^ 2 + w ^ 2) :
    ∃ x y z : ℤ, M = x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 := by
  obtain ⟨s, hs⟩ := hpq
  refine ⟨w, s, p - s, ?_⟩
  have hq : q = s + s - p := by linarith
  rw [h, hq]; ring

/-- **Row (1,2,2) reduces to three squares.** -/
theorem rep122 (M p q w : ℤ) (h : M = p ^ 2 + q ^ 2 + w ^ 2) : ∃ x y z : ℤ, M = x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 := by
  rcases Int.even_or_odd p with hp | hp <;> rcases Int.even_or_odd q with hq | hq
  · exact pair_to_two M p q w (hp.add hq) h
  · rcases Int.even_or_odd w with hw | hw
    · exact pair_to_two M p w q (hp.add hw) (by rw [h]; ring)
    · exact pair_to_two M q w p (hq.add_odd hw) (by rw [h]; ring)
  · rcases Int.even_or_odd w with hw | hw
    · exact pair_to_two M q w p (hq.add hw) (by rw [h]; ring)
    · exact pair_to_two M p w q (hp.add_odd hw) (by rw [h]; ring)
  · exact pair_to_two M p q w (hp.add_odd hq) h

/-- **Row (1,1,1), kernel-checked instance:** `M ≡ 3 (mod 8)`, `0 ≤ M ≤ h²`, `3R = 3h² − 3 + 3M`. -/
theorem seven_of_111_mod8 (n r h : ℕ) (R : ℤ) (M : ℕ) (hn : (n : ℤ) = Q r + h * R) (hR : R = (h : ℤ) ^ 2 - 1 + M)
    (hM8 : M % 8 = 3) (hMc : M ≤ h ^ 2) : SumOfAtMost 3 7 n := by
  obtain ⟨p, q, w, hpqw⟩ := ThreeSquares.threeSquares83 (M / 8)
  have hM : (M : ℤ) = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + (w : ℤ) ^ 2 := by
    have : p ^ 2 + q ^ 2 + w ^ 2 = M := by rw [hpqw]; omega
    exact_mod_cast this.symm
  refine seven_of_template n r h 1 1 1 1 R M p q w le_rfl le_rfl le_rfl le_rfl hn ?_ ?_ (by positivity) ?_
  · rw [hR]; push_cast; ring
  · rw [hM]; push_cast; ring
  · have : (M : ℤ) ≤ (h : ℤ) ^ 2 := by exact_mod_cast hMc
    simpa using this

/-- **Row (1,2,2), kernel-checked instance:** `M ≡ 3 (mod 8)`, `0 ≤ M ≤ h²`, `3R = 17h² − 5 + 3M`. -/
theorem seven_of_122_mod8 (n r h : ℕ) (R : ℤ) (M : ℕ) (hn : (n : ℤ) = Q r + h * R)
    (hR : 3 * R = 17 * (h : ℤ) ^ 2 - 5 + 3 * M) (hM8 : M % 8 = 3) (hMc : M ≤ h ^ 2) : SumOfAtMost 3 7 n := by
  obtain ⟨p, q, w, hpqw⟩ := ThreeSquares.threeSquares83 (M / 8)
  have hM : (M : ℤ) = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + (w : ℤ) ^ 2 := by
    have : p ^ 2 + q ^ 2 + w ^ 2 = M := by rw [hpqw]; omega
    exact_mod_cast this.symm
  obtain ⟨x, y, z, hxyz⟩ := rep122 M p q w hM
  refine seven_of_template n r h 1 2 2 1 R M x y z le_rfl le_rfl (by norm_num) (by norm_num) hn ?_ ?_
    (by positivity) ?_
  · rw [hR]; push_cast; ring
  · rw [hxyz]; push_cast; ring
  · have : (M : ℤ) ≤ (h : ℤ) ^ 2 := by exact_mod_cast hMc
    simpa using this

end Weyl
