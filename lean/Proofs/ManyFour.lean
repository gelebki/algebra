import Proofs.AlmostFive

/-!
# Many numbers are sums of four tetrahedral numbers

**Theorem.** For every `ε > 0` there is `c > 0` such that, for all large `N`, at least `c·N^{1−ε}`
of the numbers `n < N` are sums of at most four tetrahedral numbers.

Proof: `∑ r₄(n) = X⁴` (every 4-tuple is counted once), `∑ r₄(n)² = J₄(X) ≪ X⁵·τ²` (Parseval and
Hua's lemma), and Cauchy–Schwarz gives `#{n : r₄(n) > 0} ≥ (∑ r₄)² / ∑ r₄² ≫ X³/τ²`.
-/

set_option linter.mathlibStandardSet false

namespace Weyl

open Complex Finset

lemma card_Box (s X : ℕ) : (Box s X).card = X ^ s := by
  rw [Fintype.card_piFinset]
  simp [I, Int.card_Icc]

/-- `∑_{n<N} r_s(n) = X^s`. -/
lemma sum_rs (s X N : ℕ) (hN : s * X ^ 3 < N) :
    ∑ n ∈ range N, rs s X (n : ℕ) = X ^ s := by
  rw [← card_Box s X]
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin s → ℤ => (∑ i, Q (x i)).toNat) (t := range N)]
  · refine sum_congr rfl fun n _ => ?_
    unfold rs
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      have := (sumQ_range s X x hx).1
      omega
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      rw [← h]
      exact (Int.toNat_of_nonneg (sumQ_range s X x hx).1).symm
  · intro x hx
    have h := sumQ_range s X x hx
    apply Finset.mem_coe.mpr
    rw [mem_range]
    show (∑ i, Q (x i)).toNat < N
    have : (∑ i, Q (x i)) < N := by
      have : (s : ℤ) * X ^ 3 < N := by exact_mod_cast hN
      linarith [h.2]
    omega

/-- `∑_{n<N} r₄(n)² = J₄(X)`. -/
lemma sum_rs_sq (X N : ℕ) (hN : 4 * X ^ 3 < N) :
    ∑ n ∈ range N, ((rs 4 X (n : ℕ) : ℝ)) ^ 2 = J4 X := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hpt : ∀ n ∈ range N, ((rs 4 X (n : ℕ) : ℝ)) ^ 2 =
      ‖∑ j ∈ range N, (fQ ((j : ℝ) / N) X ^ 4 / N) * e (-((j : ℝ) / N * n))‖ ^ 2 := by
    intro n hn
    have h := rs_fourier 4 X N hN n (mem_range.mp hn)
    have : ∑ j ∈ range N, (fQ ((j : ℝ) / N) X ^ 4 / N) * e (-((j : ℝ) / N * n)) =
        (rs 4 X n : ℂ) := by
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      rw [← mul_right_inj' hNc, h, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      field_simp
    rw [this, Complex.norm_natCast]
  rw [sum_congr rfl hpt, parseval N hN0 (range N) subset_rfl]
  have h8 := eighth_moment X N hN
  have : ∑ j ∈ range N, ‖fQ ((j : ℝ) / N) X ^ 4 / (N : ℂ)‖ ^ 2 =
      (1 / (N : ℝ) ^ 2) * ∑ j ∈ range N, ‖fQ ((j : ℝ) / N) X‖ ^ 8 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    field_simp
  rw [this, h8]
  field_simp

/-- **Cauchy–Schwarz count.** `X⁸ ≤ #{n < N : r₄(n) ≠ 0} · J₄(X)`. -/
theorem count_four (X N : ℕ) (hN : 4 * X ^ 3 < N) :
    ((X : ℝ) ^ 4) ^ 2 ≤ (#{n ∈ range N | rs 4 X (n : ℕ) ≠ 0} : ℝ) * J4 X := by
  set S := (range N).filter (fun n => rs 4 X (n : ℕ) ≠ 0)
  have h1 : ∑ n ∈ range N, ((rs 4 X (n : ℕ) : ℝ)) = ∑ n ∈ S, ((rs 4 X (n : ℕ) : ℝ)) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h]; simp
  have h2 : ∑ n ∈ S, ((rs 4 X (n : ℕ) : ℝ)) ^ 2 ≤ ∑ n ∈ range N, ((rs 4 X (n : ℕ) : ℝ)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun n => ((rs 4 X (n : ℕ) : ℝ)))
  have hsum : ∑ n ∈ range N, ((rs 4 X (n : ℕ) : ℝ)) = (X : ℝ) ^ 4 := by
    have := sum_rs 4 X N (by omega)
    exact_mod_cast this
  rw [← hsum, h1]
  refine le_trans hcs ?_
  rw [sum_rs_sq X N hN] at h2
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- Hua's lemma in the form `J₄ ≤ 66·X⁵·T²` when `T ≥ 1` bounds every `τ(n)`, `n ≤ 4X³`. -/
lemma J4_le_T (X T : ℕ) (hX : 1 ≤ X) (hT : 1 ≤ T)
    (hτ : ∀ n, 1 ≤ n → n ≤ 4 * X ^ 3 → n.divisors.card ≤ T) :
    (J4 X : ℝ) ≤ 66 * (X : ℝ) ^ 5 * (T : ℝ) ^ 2 := by
  have hD : ∀ n, 1 ≤ n → n ≤ X ^ 3 → n.divisors.card ≤ T := fun n h1 h2 => hτ n h1 (by omega)
  have hD₂ : ∀ n, 1 ≤ n → n ≤ 4 * X ^ 3 → E n ≤ T ^ 2 := fun n h1 h2 =>
    le_trans (E_le_sq n) (Nat.pow_le_pow_left (hτ n h1 h2) 2)
  refine le_trans (hua X T (T ^ 2) hD hD₂) ?_
  push_cast
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set x : ℝ := (X : ℝ) with hxd
  set t : ℝ := (T : ℝ) with htd
  have a1 : 2 * x + 1 ≤ 3 * x := by linarith
  have a2 : (4 * x + 2) * x ≤ 6 * x ^ 2 := by nlinarith
  have a3 : x * x + x * x * (2 * t) ≤ 3 * x ^ 2 * t ^ 2 := by
    have : 1 + 2 * t ≤ 3 * t ^ 2 := by nlinarith
    have : x * x * (1 + 2 * t) ≤ x * x * (3 * t ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  calc (2 * x + 1) * ((4 * x + 2) * x * (x * x + x * x * (2 * t)) + 4 * x ^ 4 * t ^ 2)
      ≤ (3 * x) * ((6 * x ^ 2) * (3 * x ^ 2 * t ^ 2) + 4 * x ^ 4 * t ^ 2) := by
        apply mul_le_mul a1 _ (by positivity) (by positivity)
        have := mul_le_mul a2 a3 (by positivity) (by positivity)
        linarith
    _ = 66 * x ^ 5 * t ^ 2 := by ring

/-- **Many sums of four, in terms of `X`.** For every `m ≥ 2` there is `C > 0` with
`X^{3m−6} ≤ C · #{n < N : r₄(n) ≠ 0}^m` whenever `4X³ < N`. -/
theorem count_four_power (m : ℕ) (hm : 2 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ X N : ℕ, 1 ≤ X →
    4 * X ^ 3 < N →
    (X : ℝ) ^ (3 * m - 6) ≤ C * (#{n ∈ range N | rs 4 X (n : ℕ) ≠ 0} : ℝ) ^ m := by
  obtain ⟨C0, hC0⟩ : ∃ C : ℕ, ∀ n, n ≠ 0 → n.divisors.card ^ m ≤ C * n :=
    ⟨_, fun n hn => Divisor.divisor_bound m n hn⟩
  refine ⟨66 ^ m * (16 * ((C0 : ℝ) + 1) ^ 2), by positivity, fun X N hX hN => ?_⟩
  set cnt : ℝ := (#{n ∈ range N | rs 4 X (n : ℕ) ≠ 0} : ℝ)
  -- the divisor maximum
  set T := (range (4 * X ^ 3 + 1)).sup (fun n => n.divisors.card) with hTd
  have hτ : ∀ n, 1 ≤ n → n ≤ 4 * X ^ 3 → n.divisors.card ≤ T := fun n _ h2 =>
    le_sup (f := fun n => n.divisors.card) (mem_range.mpr (by omega))
  have hT1 : 1 ≤ T := by
    have := hτ 1 le_rfl (by have := Nat.one_le_pow 3 X hX; omega)
    simpa using this
  obtain ⟨n0, hn0, hT0⟩ := exists_mem_eq_sup (range (4 * X ^ 3 + 1)) ⟨0, by simp⟩
    (fun n => n.divisors.card)
  have hn0' : n0 ≠ 0 := by
    rintro rfl
    rw [← hTd] at hT0; simp at hT0; omega
  have hTm : (T : ℝ) ^ m ≤ ((C0 : ℝ) + 1) * (4 * (X : ℝ) ^ 3) := by
    rw [← hTd] at hT0
    have h := hC0 n0 hn0'
    rw [← hT0] at h
    have hle : n0 ≤ 4 * X ^ 3 := by have := mem_range.mp hn0; omega
    have : (T : ℝ) ^ m ≤ (C0 : ℝ) * n0 := by exact_mod_cast h
    have h2 : (n0 : ℝ) ≤ 4 * (X : ℝ) ^ 3 := by exact_mod_cast hle
    have : (C0 : ℝ) * n0 ≤ ((C0 : ℝ) + 1) * (4 * (X : ℝ) ^ 3) :=
      mul_le_mul (by linarith) h2 (Nat.cast_nonneg _) (by positivity)
    linarith
  -- Cauchy–Schwarz and Hua
  have h1 := count_four X N hN
  have h2 := J4_le_T X T hX hT1 hτ
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  have h3 : (X : ℝ) ^ 3 ≤ 66 * cnt * (T : ℝ) ^ 2 := by
    have : ((X : ℝ) ^ 4) ^ 2 ≤ cnt * (66 * (X : ℝ) ^ 5 * (T : ℝ) ^ 2) :=
      le_trans h1 (mul_le_mul_of_nonneg_left h2 hcnt0)
    have e1 : ((X : ℝ) ^ 4) ^ 2 = (X : ℝ) ^ 5 * (X : ℝ) ^ 3 := by ring
    have e2 : cnt * (66 * (X : ℝ) ^ 5 * (T : ℝ) ^ 2) = (X : ℝ) ^ 5 * (66 * cnt * (T : ℝ) ^ 2) := by
      ring
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have h4 : ((X : ℝ) ^ 3) ^ m ≤ (66 * cnt) ^ m * ((T : ℝ) ^ m) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h3 m
    calc ((X : ℝ) ^ 3) ^ m ≤ (66 * cnt * (T : ℝ) ^ 2) ^ m := this
      _ = (66 * cnt) ^ m * ((T : ℝ) ^ m) ^ 2 := by ring
  have h5 : ((T : ℝ) ^ m) ^ 2 ≤ (((C0 : ℝ) + 1) * (4 * (X : ℝ) ^ 3)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hTm 2
  have h6 : ((X : ℝ) ^ 3) ^ m ≤ (66 * cnt) ^ m * (((C0 : ℝ) + 1) * (4 * (X : ℝ) ^ 3)) ^ 2 :=
    le_trans h4 (mul_le_mul_of_nonneg_left h5 (by positivity))
  have e3 : ((X : ℝ) ^ 3) ^ m = (X : ℝ) ^ (3 * m - 6) * (X : ℝ) ^ 6 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have e4 : (66 * cnt) ^ m * (((C0 : ℝ) + 1) * (4 * (X : ℝ) ^ 3)) ^ 2 =
      (66 ^ m * (16 * ((C0 : ℝ) + 1) ^ 2) * cnt ^ m) * (X : ℝ) ^ 6 := by
    rw [mul_pow]; ring
  rw [e3, e4] at h6
  exact le_of_mul_le_mul_right h6 (by positivity)

end Weyl

namespace Tetrahedral

open Simplex Finset

lemma sum4_of_rs (X n : ℕ) (h : Weyl.rs 4 X (n : ℤ) ≠ 0) : SumOfAtMost 3 4 n := by
  unfold Weyl.rs at h
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp h
  obtain ⟨hxB, hxs⟩ := mem_filter.mp hx
  have hpos : ∀ i, 0 ≤ x i := by
    intro i
    have := (Fintype.mem_piFinset.mp hxB) i
    have := (mem_Icc.mp this).1
    omega
  have := sumOfAtMost_of_tets (List.ofFn fun i => (x i).toNat) n ?_
  · simpa using this
  rw [List.map_ofFn, List.sum_ofFn]
  have : ((∑ i, (tet ∘ fun i => (x i).toNat) i : ℕ) : ℤ) = n := by
    push_cast
    rw [← hxs]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp]
    rw [Weyl.tet_eq_Q, Int.toNat_of_nonneg (hpos i)]
  exact_mod_cast this

/-- **Many numbers are sums of four tetrahedral numbers.** For every `m ≥ 2` there is `c > 0`
such that for all `N ≥ 5`, `#{n < N : n is a sum of ≤ 4 tetrahedral numbers}^m ≥ c · N^{m−2}`;
that is, the count is at least `c^{1/m}·N^{1−2/m}`. -/
theorem many_four (m : ℕ) (hm : 2 ≤ m) : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 5 ≤ N →
    c * (N : ℝ) ^ (m - 2) ≤ (#{n ∈ range N | SumOfAtMost 3 4 n} : ℝ) ^ m := by
  obtain ⟨C, hC, hCX⟩ := Weyl.count_four_power m hm
  refine ⟨1 / (C * 40 ^ (m - 2)), by positivity, fun N hN => ?_⟩
  have hex : ∃ X, N < 5 * (X + 1) ^ 3 := ⟨N, by
    have : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega⟩
  classical
  set X := Nat.find hex with hXd
  have hXN : N < 5 * (X + 1) ^ 3 := Nat.find_spec hex
  have hX1 : 1 ≤ X := by
    by_contra h
    push Not at h
    have : X = 0 := by omega
    rw [this] at hXN; omega
  have hlow : 5 * X ^ 3 ≤ N := by
    have hmin := Nat.find_min hex (show X - 1 < X by omega)
    push Not at hmin
    rwa [show X - 1 + 1 = X by omega] at hmin
  have h1 := hCX X N hX1 (by have : 0 < X ^ 3 := by positivity
                             omega)
  have hsub : {n ∈ range N | Weyl.rs 4 X (n : ℕ) ≠ 0} ⊆ {n ∈ range N | SumOfAtMost 3 4 n} := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h1, sum4_of_rs X n h2⟩
  have hcard : (#{n ∈ range N | Weyl.rs 4 X (n : ℕ) ≠ 0} : ℝ) ≤
      #{n ∈ range N | SumOfAtMost 3 4 n} := by exact_mod_cast card_le_card hsub
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard m
  -- N ≤ 40 X³
  have hN40 : (N : ℝ) ≤ 40 * (X : ℝ) ^ 3 := by
    have : (X + 1) ^ 3 ≤ 8 * X ^ 3 := by
      have : X + 1 ≤ 2 * X := by omega
      calc (X + 1) ^ 3 ≤ (2 * X) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * X ^ 3 := by ring
    have : N ≤ 40 * X ^ 3 := by omega
    exact_mod_cast this
  have hNm : (N : ℝ) ^ (m - 2) ≤ 40 ^ (m - 2) * (X : ℝ) ^ (3 * m - 6) := by
    calc (N : ℝ) ^ (m - 2) ≤ (40 * (X : ℝ) ^ 3) ^ (m - 2) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hN40 _
      _ = 40 ^ (m - 2) * (X : ℝ) ^ (3 * m - 6) := by
          rw [mul_pow, ← pow_mul]; congr 2; omega
  have hC40 : 0 < C * 40 ^ (m - 2) := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC40]
  calc (N : ℝ) ^ (m - 2) ≤ 40 ^ (m - 2) * (X : ℝ) ^ (3 * m - 6) := hNm
    _ ≤ 40 ^ (m - 2) * (C * (#{n ∈ range N | Weyl.rs 4 X (n : ℕ) ≠ 0} : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 40 ^ (m - 2) * (C * (#{n ∈ range N | SumOfAtMost 3 4 n} : ℝ) ^ m) := by gcongr
    _ = _ := by ring

end Tetrahedral

#print axioms Weyl.count_four
#print axioms Tetrahedral.many_four
