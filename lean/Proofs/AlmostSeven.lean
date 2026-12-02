import Proofs.WatsonEight

/-!
# Almost every natural number is a sum of seven tetrahedral numbers

**Theorem.** The proportion of `n < N` that are *not* sums of at most seven tetrahedral numbers
tends to `0`.

Idea. Watson's six-term lemma (`watson_six`): if `p` is an odd prime, `p ∣ N` and
`p³/8 < N < p³/4`, then `N` is a sum of six tetrahedral numbers. So `n` is a sum of seven as
soon as `n ≡ tet z (mod p)` for one prime `p` with `p³ ≈ 5n` and one small `z < p/2`.

For a single prime this happens for at least a sixth of all residues (a cubic takes each value at
most three times). Different primes behave independently (Chinese remainder theorem), so with `K`
primes the exceptions form a proportion `O(1/K)`; this is a second-moment (Cauchy–Schwarz)
estimate. The prime number theorem (in Mathlib) supplies as many primes as we like in the short
range `p³ ∈ (4.8Y, 6.6Y]`.
-/

namespace Tetrahedral

open Simplex Finset

/-! ### Counting in an interval -/

/-- Numbers `≡ v (mod M)` in `[Y, Y + L)`: between `L/M − 1` and `L/M + 1`. -/
lemma cnt_bounds (Y L M v : ℕ) (hM : 0 < M) :
    (L : ℝ) / M - 1 ≤ (#{n ∈ Ico Y (Y + L) | n ≡ v [MOD M]} : ℝ) ∧
    (#{n ∈ Ico Y (Y + L) | n ≡ v [MOD M]} : ℝ) ≤ L / M + 1 := by
  have h := Nat.Ico_filter_modEq_card Y (Y + L) hM v
  set c := #{n ∈ Ico Y (Y + L) | n ≡ v [MOD M]}
  set s : ℚ := (((Y + L : ℕ) : ℚ) - v) / M
  set t : ℚ := ((Y : ℚ) - v) / M
  have hst : s - t = (L : ℚ) / M := by
    simp only [s, t]; push_cast; field_simp; ring
  have h1 := Int.ceil_lt_add_one s
  have h2 := Int.le_ceil s
  have h3 := Int.ceil_lt_add_one t
  have h4 := Int.le_ceil t
  have hLM : (0 : ℚ) ≤ L / M := by positivity
  have hc : (c : ℚ) = ((max (⌈s⌉ - ⌈t⌉) 0 : ℤ) : ℚ) := by exact_mod_cast h
  have up : (c : ℚ) ≤ L / M + 1 := by
    rw [hc]; push_cast
    apply max_le
    · linarith
    · linarith
  have lo : (L : ℚ) / M - 1 ≤ c := by
    rw [hc]; push_cast
    exact le_trans (by linarith) (le_max_left _ _)
  constructor
  · have : ((L / M - 1 : ℚ) : ℝ) ≤ ((c : ℚ) : ℝ) := by exact_mod_cast lo
    push_cast at this; exact this
  · have : ((c : ℚ) : ℝ) ≤ ((L / M + 1 : ℚ) : ℝ) := by exact_mod_cast up
    push_cast at this; exact this

/-! ### The second-moment estimate -/

/-- **Second moment.** `S` is a finite set of conditions `n ≡ res a (mod md a)`; two different
conditions are either incompatible (same modulus, different residue) or have coprime moduli.
With `U = ∑ 1/md a` and `B = #S`, the number of `n ∈ [Y, Y+L)` meeting no condition is at most
`L/U + B/U² + B²/U² + 2B/U`. -/
theorem second_moment {β : Type*} [DecidableEq β] (S : Finset β) (md res : β → ℕ) (Y L : ℕ)
    (hpos : ∀ a ∈ S, 0 < md a)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (md a = md b ∧ res a % md a ≠ res b % md b) ∨ Nat.Coprime (md a) (md b))
    (U : ℝ) (hU : U = ∑ a ∈ S, 1 / (md a : ℝ)) (hU0 : 0 < U) :
    (#{n ∈ Ico Y (Y + L) | ∀ a ∈ S, ¬ n ≡ res a [MOD md a]} : ℝ) ≤
      L / U + (#S : ℝ) / U ^ 2 + (#S : ℝ) ^ 2 / U ^ 2 + 2 * #S / U := by
  classical
  set I := Ico Y (Y + L) with hI
  set B : ℝ := (#S : ℝ) with hB
  -- indicator of a condition, and the number of conditions met
  let e : β → ℕ → ℝ := fun a n => if n ≡ res a [MOD md a] then 1 else 0
  let X : ℕ → ℝ := fun n => ∑ a ∈ S, e a n
  have he0 : ∀ a n, 0 ≤ e a n := fun a n => by simp only [e]; split_ifs <;> norm_num
  have hX0 : ∀ n, 0 ≤ X n := fun n => sum_nonneg fun a _ => he0 a n
  have hcard : (#I : ℝ) = L := by simp [hI]
  -- first moment
  have hS1 : (L : ℝ) * U - B ≤ ∑ n ∈ I, X n := by
    have e1 : ∑ n ∈ I, X n = ∑ a ∈ S, (#{n ∈ I | n ≡ res a [MOD md a]} : ℝ) := by
      simp only [X, e]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_boole]
    rw [e1, hU, hB, mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_le_sum fun a ha => ?_
    have := (cnt_bounds Y L (md a) (res a) (hpos a ha)).1
    push_cast
    calc (L : ℝ) * (1 / md a) - 1 = L / md a - 1 := by ring
      _ ≤ _ := this
  -- second moment
  have hpair : ∀ a ∈ S, ∀ b ∈ S, ∑ n ∈ I, e a n * e b n ≤
      (if a = b then (L : ℝ) / md a + 1 else 0) + (L / (md a * md b) + 1) := by
    intro a ha b hb
    have hsum : ∑ n ∈ I, e a n * e b n =
        (#{n ∈ I | n ≡ res a [MOD md a] ∧ n ≡ res b [MOD md b]} : ℝ) := by
      simp only [e, ite_zero_mul_ite_zero, mul_one]
      rw [sum_boole]
    rw [hsum]
    have hpa := hpos a ha
    have hpb := hpos b hb
    have hnn : (0 : ℝ) ≤ L / (md a * md b) + 1 := by positivity
    by_cases hab : a = b
    · subst hab
      simp only [and_self, ite_true]
      have := (cnt_bounds Y L (md a) (res a) hpa).2
      linarith
    · simp only [hab, ite_false, zero_add]
      rcases hsep a ha b hb hab with ⟨hm, hr⟩ | hcop
      · have : {n ∈ I | n ≡ res a [MOD md a] ∧ n ≡ res b [MOD md b]} = ∅ := by
          rw [filter_eq_empty_iff]
          rintro n - ⟨h1, h2⟩
          rw [← hm] at h2
          have h3 : res a % md a = res b % md a := h1.symm.trans h2
          exact hr (by rw [h3, hm])
        rw [this]; simpa using hnn
      · obtain ⟨t, ht1, ht2⟩ := Nat.chineseRemainder hcop (res a) (res b)
        have hsub : {n ∈ I | n ≡ res a [MOD md a] ∧ n ≡ res b [MOD md b]} ⊆
            {n ∈ I | n ≡ t [MOD md a * md b]} := by
          intro n hn
          simp only [mem_filter] at hn ⊢
          refine ⟨hn.1, (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨hn.2.1.trans ht1.symm, hn.2.2.trans ht2.symm⟩⟩
        have hc := (cnt_bounds Y L (md a * md b) t (Nat.mul_pos hpa hpb)).2
        have := card_le_card hsub
        have : (#{n ∈ I | n ≡ res a [MOD md a] ∧ n ≡ res b [MOD md b]} : ℝ) ≤
            #{n ∈ I | n ≡ t [MOD md a * md b]} := by exact_mod_cast this
        push_cast at hc
        linarith
  have hS2 : ∑ n ∈ I, X n ^ 2 ≤ L * U + B + L * U ^ 2 + B ^ 2 := by
    have e2 : ∑ n ∈ I, X n ^ 2 = ∑ a ∈ S, ∑ b ∈ S, ∑ n ∈ I, e a n * e b n := by
      simp only [X, sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
    rw [e2]
    calc ∑ a ∈ S, ∑ b ∈ S, ∑ n ∈ I, e a n * e b n
        ≤ ∑ a ∈ S, ∑ b ∈ S, ((if a = b then (L : ℝ) / md a + 1 else 0) +
            (L / (md a * md b) + 1)) :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => hpair a ha b hb
      _ = L * U + B + L * U ^ 2 + B ^ 2 := by
          simp only [sum_add_distrib, sum_ite_eq, hU, hB, sq, mul_sum, sum_mul,
            card_eq_sum_ones, Nat.cast_sum]
          rw [show ∑ a ∈ S, (if a ∈ S then (L : ℝ) / md a + 1 else 0) =
              ∑ a ∈ S, ((L : ℝ) / md a + 1) from sum_congr rfl fun a ha => by simp [ha]]
          simp only [sum_add_distrib, Nat.cast_one]
          have : ∀ a b : β, (L : ℝ) / (md a * md b) = L * (1 / md a) * (1 / md b) := by
            intro a b; ring
          simp only [this, mul_sum, mul_one, sum_const, nsmul_eq_mul]
          ring_nf
          simp [sum_mul, mul_sum, mul_comm, mul_left_comm, mul_assoc]
  -- Cauchy–Schwarz on the set where X ≠ 0
  set G := #{n ∈ I | X n ≠ 0} with hG
  have hCS : (∑ n ∈ I, X n) ^ 2 ≤ G * ∑ n ∈ I, X n ^ 2 := by
    have h1 : ∑ n ∈ I, X n = ∑ n ∈ I with X n ≠ 0, X n := (Finset.sum_filter_ne_zero _).symm
    have h2 : ∑ n ∈ I with X n ≠ 0, X n ^ 2 ≤ ∑ n ∈ I, X n ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sq_nonneg _
    have := sq_sum_le_card_mul_sum_sq (s := {n ∈ I | X n ≠ 0}) (f := X)
    rw [h1]
    calc _ ≤ _ := this
      _ ≤ (G : ℝ) * ∑ n ∈ I, X n ^ 2 := by gcongr
  -- the exceptional set lies where X = 0
  set Z := #{n ∈ I | ∀ a ∈ S, ¬ n ≡ res a [MOD md a]} with hZ
  have hZG : (Z : ℝ) + G ≤ L := by
    have hsub : {n ∈ I | ∀ a ∈ S, ¬ n ≡ res a [MOD md a]} ⊆ {n ∈ I | ¬ X n ≠ 0} := by
      intro n hn
      simp only [mem_filter, not_not] at hn ⊢
      refine ⟨hn.1, sum_eq_zero fun a ha => ?_⟩
      simp [e, hn.2 a ha]
    have h1 := card_le_card hsub
    have h2 := card_filter_add_card_filter_not (s := I) (fun n => X n ≠ 0)
    have : Z + G ≤ #I := by rw [← h2]; simp only [hZ, hG]; omega
    rw [← hcard]; exact_mod_cast this
  have hG0 : (0 : ℝ) ≤ G := by positivity
  have hZ0 : (0 : ℝ) ≤ Z := by positivity
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hL0 : (0 : ℝ) ≤ L := by positivity
  -- algebra
  have goal : (Z : ℝ) * (L * U ^ 2) ≤ L * (L * U + B + B ^ 2 + 2 * B * U) := by
    by_cases hT : (L : ℝ) * U ≤ B
    · -- few numbers: Z ≤ L ≤ B/U
      have h1 : (Z : ℝ) * (L * U ^ 2) ≤ L * (L * U ^ 2) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : ((L : ℝ) * U) * (L * U) ≤ (L * U) * B :=
        mul_le_mul_of_nonneg_left hT (mul_nonneg hL0 hU0.le)
      have h3 : (0 : ℝ) ≤ L * (L * U + B + B ^ 2) := by positivity
      nlinarith
    · push Not at hT
      set D := L * U + B + L * U ^ 2 + B ^ 2
      have hT2 : ((L : ℝ) * U - B) ^ 2 ≤ G * D := by
        have h1 : ((L : ℝ) * U - B) ^ 2 ≤ (∑ n ∈ I, X n) ^ 2 := by
          have := hS1; nlinarith
        have h2 : (G : ℝ) * ∑ n ∈ I, X n ^ 2 ≤ G * D := mul_le_mul_of_nonneg_left hS2 hG0
        linarith
      -- (L − G)·D ≤ L·D − T², and Z ≤ L − G, D ≥ L·U²
      have hZL : (Z : ℝ) ≤ L - G := by linarith
      have hD : (L : ℝ) * U ^ 2 ≤ D := by simp only [D]; nlinarith [mul_nonneg hL0 hU0.le]
      have h3 : ((L : ℝ) - G) * D ≤ L * D - (L * U - B) ^ 2 := by nlinarith
      have h4 : (Z : ℝ) * (L * U ^ 2) ≤ (L - G) * D := by
        calc (Z : ℝ) * (L * U ^ 2) ≤ (L - G) * (L * U ^ 2) :=
              mul_le_mul_of_nonneg_right hZL (by positivity)
          _ ≤ (L - G) * D := mul_le_mul_of_nonneg_left hD (by linarith)
      have h5 : (L : ℝ) * D - (L * U - B) ^ 2 ≤ L * (L * U + B + B ^ 2 + 2 * B * U) := by
        simp only [D]; nlinarith [sq_nonneg (B : ℝ)]
      linarith
  rcases eq_or_lt_of_le hL0 with hL | hL
  · -- L = 0: nothing to count
    have : (Z : ℝ) ≤ 0 := by linarith [hZG]
    have : (0 : ℝ) ≤ L / U + B / U ^ 2 + B ^ 2 / U ^ 2 + 2 * B / U := by positivity
    linarith
  · have hpos' : (0 : ℝ) < L * U ^ 2 := by positivity
    have : (Z : ℝ) ≤ L * (L * U + B + B ^ 2 + 2 * B * U) / (L * U ^ 2) := by
      rw [le_div_iff₀ hpos']; exact goal
    calc (Z : ℝ) ≤ L * (L * U + B + B ^ 2 + 2 * B * U) / (L * U ^ 2) := this
      _ = L / U + B / U ^ 2 + B ^ 2 / U ^ 2 + 2 * B / U := by
          field_simp

/-! ### One prime: the residues `tet z mod p` for `z < p/2` -/

/-- Residues `tet z mod p` with `z < (p+1)/2`. -/
def Ares (p : ℕ) : Finset ℕ := (range ((p + 1) / 2)).image (fun z => tet z % p)

lemma Ares_lt (p r : ℕ) (hp : 0 < p) (hr : r ∈ Ares p) : r < p := by
  simp only [Ares, mem_image] at hr
  obtain ⟨z, -, rfl⟩ := hr
  exact Nat.mod_lt _ hp

lemma Ares_card_le (p : ℕ) (hp : 0 < p) : #(Ares p) ≤ p := by
  calc #(Ares p) ≤ #(range p) := card_le_card fun r hr => mem_range.mpr (Ares_lt p r hp hr)
    _ = p := card_range p

/-- A cubic takes each value at most three times: `(p+1)/2 ≤ 3·#(Ares p)`. -/
lemma Ares_card (p : ℕ) (hp : p.Prime) : (p + 1) / 2 ≤ 3 * #(Ares p) := by
  have := Fact.mk hp
  have hp0 := hp.pos
  have h := card_le_mul_card_image (range ((p + 1) / 2)) 3 (f := fun z => tet z % p) ?_
  · simpa [Ares] using h
  intro v _
  open Polynomial in
  let f : (ZMod p)[X] := X ^ 3 - X - C ((6 * v : ℕ) : ZMod p)
  have hf0 : f ≠ 0 := by
    intro h0
    have := congrArg (fun q => q.coeff 3) h0
    simp [f, coeff_X, coeff_C] at this
  have hdeg : f.natDegree ≤ 3 := by
    simp only [f]; compute_degree
  set F := {z ∈ range ((p + 1) / 2) | tet z % p = v}
  have hinj : Set.InjOn (fun z : ℕ => (z : ZMod p)) F := by
    intro z1 h1 z2 h2 he
    simp only [F, coe_filter, mem_range, Set.mem_ofPred_eq] at h1 h2
    have := (ZMod.natCast_eq_natCast_iff' z1 z2 p).mp he
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hsub : F.image (fun z : ℕ => (z : ZMod p)) ⊆ f.roots.toFinset := by
    intro y hy
    simp only [mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simp only [F, mem_filter] at hz
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot, eval_sub, eval_sub, eval_pow, eval_X,
      eval_C, sub_eq_zero]
    have h6 := six_mul_tet_int z
    have hc : ((6 * (tet z : ℤ) : ℤ) : ZMod p) = (((z : ℤ) ^ 3 - z : ℤ) : ZMod p) := by rw [h6]
    push_cast at hc
    have hv : ((tet z : ℕ) : ZMod p) = (v : ZMod p) := by
      rw [← hz.2, ZMod.natCast_mod]
    rw [hv] at hc
    push_cast
    exact hc.symm
  calc #F = #(F.image (fun z : ℕ => (z : ZMod p))) := (card_image_of_injOn hinj).symm
    _ ≤ #(f.roots.toFinset) := card_le_card hsub
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ 3 := hdeg

/-- If `n ≡ tet z (mod p)` with `z < p/2` and `p³` in the right range, then `n` is a sum of
seven tetrahedral numbers. -/
lemma good_seven (Y L n p r : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hL : 5 * L ≤ Y)
    (hn1 : Y ≤ n) (hn2 : n < Y + L) (hlo : 24 * Y < 5 * p ^ 3) (hhi : 7 * p ^ 3 < 48 * Y)
    (hr : r ∈ Ares p) (hnr : n ≡ r [MOD p]) : SumOfAtMost 3 7 n := by
  simp only [Ares, mem_image, mem_range] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  have hz2 : 2 * z < p := by omega
  have hz3 : (2 * z) ^ 3 < p ^ 3 := Nat.pow_lt_pow_left hz2 (by norm_num)
  have h6 := six_mul_tet_int z
  have hz0 : (0 : ℤ) ≤ z := by positivity
  have htz : (48 * tet z : ℤ) < (p : ℤ) ^ 3 := by
    have : (((2 * z) ^ 3 : ℕ) : ℤ) < ((p ^ 3 : ℕ) : ℤ) := by exact_mod_cast hz3
    push_cast at this
    nlinarith
  have hlo' : (24 * Y : ℤ) < 5 * (p : ℤ) ^ 3 := by exact_mod_cast hlo
  have hhi' : (7 * (p : ℤ) ^ 3) < 48 * Y := by exact_mod_cast hhi
  have hle : tet z ≤ n := by
    have : (tet z : ℤ) ≤ n := by
      have : (Y : ℤ) ≤ n := by exact_mod_cast hn1
      nlinarith
    exact_mod_cast this
  have hmod : tet z ≡ n [MOD p] := by
    have : n ≡ tet z % p [MOD p] := hnr
    exact (this.trans (Nat.mod_modEq _ _)).symm
  have hdvd : p ∣ n - tet z := (Nat.modEq_iff_dvd' hle).mp hmod
  set N := n - tet z with hN
  have hNz : (N : ℤ) = n - tet z := by rw [hN]; push_cast [hle]; ring
  have hn1' : (Y : ℤ) ≤ n := by exact_mod_cast hn1
  have hn2' : (n : ℤ) < Y + L := by exact_mod_cast hn2
  have hL' : (5 * L : ℤ) ≤ Y := by exact_mod_cast hL
  have hA : p ^ 3 < 8 * N := by
    have : ((p : ℤ)) ^ 3 < 8 * N := by rw [hNz]; nlinarith
    exact_mod_cast this
  have hB : 4 * N < p ^ 3 := by
    have : (4 : ℤ) * N < (p : ℤ) ^ 3 := by
      rw [hNz]; nlinarith [Int.natCast_nonneg (tet z)]
    exact_mod_cast this
  have six := watson_six p N hodd hdvd hA hB
  have one := sumOfAtMost_of_tets [z] (tet z) (by simp)
  have := SumOfAtMost.add' one six
  rw [show tet z + N = n by omega] at this
  simpa using this

/-! ### Many primes in a short range (prime number theorem) -/

lemma exp_tenth_le : Real.exp (1 / 10) ≤ 10 / 9 := by
  have h := Real.add_one_le_exp (-(1 / 10 : ℝ))
  have h2 : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (1 / 10)
  nlinarith

/-- For every `K`, all large `x` have `K` distinct primes in `(x, 10x/9]`. -/
lemma many_primes (K : ℕ) (hK : 0 < K) : ∃ X0 : ℝ, ∀ x ≥ X0, ∃ p : Fin K → ℕ,
    (∀ i, (p i).Prime) ∧ (∀ i, x < p i ∧ (p i : ℝ) ≤ 10 / 9 * x) ∧ Function.Injective p := by
  set δ : ℝ := 1 / (10 * K) with hδ
  have hδ0 : 0 < δ := by positivity
  have hev : ∀ i : Fin K, ∀ᶠ x : ℝ in Filter.atTop, ∃ q : ℕ, q.Prime ∧
      (q : ℝ) ∈ Set.Ioc (x * (1 + δ) ^ (i : ℕ)) ((1 + δ) * (x * (1 + δ) ^ (i : ℕ))) := by
    intro i
    have ht : Filter.Tendsto (fun x : ℝ => x * (1 + δ) ^ (i : ℕ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const (by positivity)
    exact ht.eventually (Nat.eventually_exists_prime_mem_Ioc hδ0)
  have hall := (Filter.eventually_all.mpr hev).and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hall
  refine ⟨X0, fun x hx => ?_⟩
  obtain ⟨h, hx1⟩ := hX0 x hx
  choose p hp hmem using h
  have hpow : ∀ j : ℕ, j ≤ K → (1 + δ) ^ j ≤ 10 / 9 := by
    intro j hj
    calc (1 + δ) ^ j ≤ Real.exp δ ^ j := by
          gcongr; linarith [Real.add_one_le_exp δ]
      _ = Real.exp (j * δ) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (1 / 10) := by
          apply Real.exp_le_exp.mpr
          rw [hδ]
          have : (j : ℝ) ≤ K := by exact_mod_cast hj
          have hK' : (0 : ℝ) < K := by exact_mod_cast hK
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
      _ ≤ 10 / 9 := exp_tenth_le
  have hge1 : ∀ j : ℕ, 1 ≤ (1 + δ) ^ j := fun j => one_le_pow₀ (by linarith)
  refine ⟨p, hp, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := (hmem i).1
    have : x ≤ x * (1 + δ) ^ (i : ℕ) := le_mul_of_one_le_right (by linarith) (hge1 _)
    linarith [(hmem i).1]
  · have h1 := (hmem i).2
    have h2 := hpow ((i : ℕ) + 1) (by omega)
    calc (p i : ℝ) ≤ (1 + δ) * (x * (1 + δ) ^ (i : ℕ)) := h1
      _ = x * (1 + δ) ^ ((i : ℕ) + 1) := by ring
      _ ≤ x * (10 / 9) := by gcongr
      _ = 10 / 9 * x := by ring
  · -- the intervals are disjoint and increasing
    have hmono : ∀ i j : Fin K, (i : ℕ) < j → p i < p j := by
      intro i j hij
      have h1 : (p i : ℝ) ≤ x * (1 + δ) ^ ((i : ℕ) + 1) := by
        have := (hmem i).2; rw [pow_succ]; linarith [this]
      have h2 : x * (1 + δ) ^ (j : ℕ) < p j := (hmem j).1
      have h3 : x * (1 + δ) ^ ((i : ℕ) + 1) ≤ x * (1 + δ) ^ (j : ℕ) := by
        gcongr
        · linarith
        · exact hij
      exact_mod_cast (show (p i : ℝ) < p j by linarith)
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact absurd hij (hmono i j h).ne
    · exact absurd hij (hmono j i h).ne'

/-! ### One block `[Y, Y + L)` -/

set_option maxHeartbeats 1000000 in
/-- In every block `[Y, Y+L)` with `5L ≤ Y` and `Y` large, at most `εY` numbers fail to be sums
of seven tetrahedral numbers. -/
theorem block_seven (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y ≥ Y0, ∀ L : ℕ, 5 * L ≤ Y →
    (#{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 7 n} : ℝ) ≤ ε * Y := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 3 / ε < K := exists_nat_gt _
  have hKr : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hKr
  obtain ⟨X0, hX0⟩ := many_primes K hK0
  set x0 : ℝ := max X0 (max 5 (1000 / ε)) with hx0d
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : ℕ, x0 ^ 3 / 4.8 < Y0 := exists_nat_gt _
  refine ⟨Y0 + 1, fun Y hY L hL => ?_⟩
  have hYr : (Y0 : ℝ) + 1 ≤ Y := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < Y := by linarith [(Nat.cast_nonneg Y0 : (0 : ℝ) ≤ Y0)]
  set x : ℝ := (4.8 * (Y : ℝ)) ^ (((3 : ℕ) : ℝ)⁻¹) with hxd
  have hx3 : x ^ 3 = 4.8 * Y := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hxx0 : x0 ≤ x := by
    by_contra h
    push Not at h
    have h1 : x ^ 3 < x0 ^ 3 := pow_lt_pow_left₀ h hx0 (by norm_num)
    have h2 : x0 ^ 3 < 4.8 * Y0 := by linarith [(div_lt_iff₀ (by norm_num : (0:ℝ) < 4.8)).mp hY0]
    linarith
  have hx5 : 5 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx0
  have hxe : 1000 / ε ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx0
  obtain ⟨p, hpp, hpx, hinj⟩ := hX0 x (le_trans (le_max_left _ _) hxx0)
  have hp0 : ∀ i, 0 < p i := fun i => (hpp i).pos
  have hlo : ∀ i, 24 * Y < 5 * p i ^ 3 := by
    intro i
    have h1 : x ^ 3 < (p i : ℝ) ^ 3 := pow_lt_pow_left₀ (hpx i).1 hx0 (by norm_num)
    have : (24 * Y : ℝ) < 5 * (p i : ℝ) ^ 3 := by linarith
    exact_mod_cast this
  have hhi : ∀ i, 7 * p i ^ 3 < 48 * Y := by
    intro i
    have h1 : (p i : ℝ) ^ 3 ≤ (10 / 9 * x) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hpx i).2 3
    have h2 : (10 / 9 * x) ^ 3 = 1000 / 729 * (4.8 * Y) := by rw [mul_pow, hx3]; norm_num
    have : (7 * (p i : ℝ) ^ 3) < 48 * Y := by linarith
    exact_mod_cast this
  have hodd : ∀ i, p i % 2 = 1 := by
    intro i
    have h5 : (5 : ℝ) < p i := lt_of_le_of_lt hx5 (hpx i).1
    have h5' : 5 < p i := by exact_mod_cast h5
    by_contra hne
    have h0 : p i % 2 = 0 := by omega
    rcases (hpp i).eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  -- the conditions
  let S : Finset (Σ _ : Fin K, ℕ) := univ.sigma (fun i => Ares (p i))
  have hS : ∀ a ∈ S, a.2 ∈ Ares (p a.1) := by
    intro a ha; simpa [S] using ha
  have hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ((fun a : Σ _ : Fin K, ℕ => p a.1) a =
      (fun a : Σ _ : Fin K, ℕ => p a.1) b ∧ a.2 % p a.1 ≠ b.2 % p b.1) ∨
      Nat.Coprime (p a.1) (p b.1) := by
    intro a ha b hb hab
    by_cases h : a.1 = b.1
    · left
      refine ⟨by simp [h], ?_⟩
      have ha2 := Ares_lt _ _ (hp0 _) (hS a ha)
      have hb2 := Ares_lt _ _ (hp0 _) (hS b hb)
      rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2]
      intro h2
      exact hab (Sigma.ext h (heq_of_eq h2))
    · right
      exact (Nat.coprime_primes (hpp _) (hpp _)).mpr (fun he => h (hinj he))
  set U : ℝ := ∑ a ∈ S, 1 / ((p a.1 : ℕ) : ℝ) with hU
  have hUsum : U = ∑ i : Fin K, (#(Ares (p i)) : ℝ) / p i := by
    rw [hU, sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    show ∑ _s ∈ Ares (p i), 1 / ((p i : ℕ) : ℝ) = _
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  have hUK : (K : ℝ) / 6 ≤ U := by
    rw [hUsum]
    have : ∀ i : Fin K, (1 : ℝ) / 6 ≤ (#(Ares (p i)) : ℝ) / p i := by
      intro i
      have h1 := Ares_card (p i) (hpp i)
      have h2 : p i ≤ 6 * #(Ares (p i)) := by omega
      have h3 : (p i : ℝ) ≤ 6 * #(Ares (p i)) := by exact_mod_cast h2
      rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hp0 i)]
      linarith
    calc (K : ℝ) / 6 = ∑ _i : Fin K, (1 : ℝ) / 6 := by simp; ring
      _ ≤ _ := sum_le_sum fun i _ => this i
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hUK
  set B : ℝ := (#S : ℝ) with hB
  have hBK : B ≤ K * (10 / 9 * x) := by
    have : #S = ∑ i : Fin K, #(Ares (p i)) := card_sigma _ _
    rw [hB, this]
    push_cast
    calc ∑ i : Fin K, (#(Ares (p i)) : ℝ) ≤ ∑ _i : Fin K, (10 / 9 * x) := by
          refine sum_le_sum fun i _ => ?_
          have := Ares_card_le (p i) (hp0 i)
          have : (#(Ares (p i)) : ℝ) ≤ p i := by exact_mod_cast this
          linarith [(hpx i).2]
      _ = K * (10 / 9 * x) := by simp
  have key := second_moment S (fun a => p a.1) (fun a => a.2) Y L (fun a _ => hp0 a.1) hsep U hU
    hU0
  -- exceptions meet no condition
  have hsub : {n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 7 n} ⊆
      {n ∈ Ico Y (Y + L) | ∀ a ∈ S, ¬ n ≡ a.2 [MOD p a.1]} := by
    intro n hn
    simp only [mem_filter, mem_Ico] at hn ⊢
    refine ⟨hn.1, fun a ha hna => hn.2 ?_⟩
    exact good_seven Y L n (p a.1) a.2 (hpp _) (hodd _) hL hn.1.1 hn.1.2 (hlo _) (hhi _)
      (hS a ha) hna
  have hZ : (#{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 7 n} : ℝ) ≤
      #{n ∈ Ico Y (Y + L) | ∀ a ∈ S, ¬ n ≡ a.2 [MOD p a.1]} := by
    exact_mod_cast card_le_card hsub
  -- final arithmetic
  set β : ℝ := 20 / 3 * x with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hU6 : (1 : ℝ) / 6 ≤ U := le_trans (by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK0
    linarith) hUK
  have hBU : B ≤ β * U := by
    calc B ≤ K * (10 / 9 * x) := hBK
      _ = β * (K / 6) := by rw [hβ]; ring
      _ ≤ β * U := mul_le_mul_of_nonneg_left hUK hβ0
  have hB1 : B / U ≤ β := by rw [div_le_iff₀ hU0]; exact hBU
  have hB2 : B / U ^ 2 ≤ 6 * β := by
    rw [show B / U ^ 2 = (B / U) / U by ring, div_le_iff₀ hU0]
    have : β ≤ 6 * β * U := by nlinarith [mul_le_mul_of_nonneg_left hU6 hβ0]
    linarith
  have hB3 : B ^ 2 / U ^ 2 ≤ β ^ 2 := by
    rw [show B ^ 2 / U ^ 2 = (B / U) ^ 2 by ring]
    exact pow_le_pow_left₀ (div_nonneg (by positivity) hU0.le) hB1 2
  have hB4 : 2 * B / U ≤ 2 * β := by
    rw [show 2 * B / U = 2 * (B / U) by ring]; linarith
  have hLU : (L : ℝ) / U ≤ 2 / 5 * ε * Y := by
    have hL' : (L : ℝ) ≤ Y / 5 := by
      have : (5 * L : ℝ) ≤ Y := by exact_mod_cast hL
      linarith
    rw [div_le_iff₀ hU0]
    have h1 : 3 / ε < U * 6 := by linarith
    have h2 : 3 < ε * (U * 6) := by
      have := (div_lt_iff₀ hε).mp h1; linarith
    have h4 := mul_le_mul_of_nonneg_right h2.le hYpos.le
    linarith
  have hxsq : x ^ 2 ≤ 4.8 * ε * Y / 1000 := by
    have hxpos : 0 < x := by linarith
    have h1 : x ^ 2 = 4.8 * Y / x := by
      rw [eq_div_iff hxpos.ne', ← hx3]; ring
    rw [h1, div_le_div_iff₀ hxpos (by norm_num)]
    have := (div_le_iff₀ hε).mp hxe
    have h5 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 4.8 * Y)
    linarith
  have hrest : 6 * β + β ^ 2 + 2 * β ≤ 56 * x ^ 2 := by
    rw [hβ]; nlinarith [mul_le_mul_of_nonneg_left hx5 hx0]
  calc (#{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 7 n} : ℝ)
      ≤ #{n ∈ Ico Y (Y + L) | ∀ a ∈ S, ¬ n ≡ a.2 [MOD p a.1]} := hZ
    _ ≤ L / U + B / U ^ 2 + B ^ 2 / U ^ 2 + 2 * B / U := key
    _ ≤ 2 / 5 * ε * Y + 6 * β + β ^ 2 + 2 * β := by linarith
    _ ≤ ε * Y := by linarith [mul_pos hε hYpos]

/-! ### Density zero -/

/-- **Almost every natural number is a sum of at most seven tetrahedral numbers**: for every
`ε > 0`, once `N` is large, fewer than `ε·N` of the numbers below `N` are exceptions. -/
theorem almost_all_seven (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N ≥ N0,
    (#{n ∈ range N | ¬ SumOfAtMost 3 7 n} : ℝ) ≤ ε * N := by
  obtain ⟨Y0, hY0⟩ := block_seven (ε / 14) (by positivity)
  set C : ℝ := 2 * Y0 + 100 with hC
  have claim : ∀ N : ℕ, (#{n ∈ range N | ¬ SumOfAtMost 3 7 n} : ℝ) ≤ C + 6 * (ε / 14) * N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have htriv : (#{n ∈ range N | ¬ SumOfAtMost 3 7 n} : ℝ) ≤ N := by
        have := card_le_card (filter_subset (fun n => ¬ SumOfAtMost 3 7 n) (range N))
        rw [card_range] at this
        exact_mod_cast this
      have hεN : (0 : ℝ) ≤ 6 * (ε / 14) * N := by positivity
      set L := N / 6 with hLd
      set Y := N - L with hYd
      by_cases hsmall : Y < Y0 ∨ N < 100
      · have : (N : ℝ) ≤ C := by
          rw [hC]
          rcases hsmall with h | h
          · have : N ≤ 2 * Y0 := by omega
            have : (N : ℝ) ≤ 2 * Y0 := by exact_mod_cast this
            linarith
          · have : (N : ℝ) < 100 := by exact_mod_cast h
            have : (0 : ℝ) ≤ Y0 := Nat.cast_nonneg _
            linarith
        linarith
      · push Not at hsmall
        obtain ⟨hY, hN⟩ := hsmall
        have hYN : Y < N := by omega
        have hsplit : range N = range Y ∪ Ico Y (Y + L) := by
          ext n; simp only [mem_union, mem_range, mem_Ico]; omega
        have hcount : #{n ∈ range N | ¬ SumOfAtMost 3 7 n} ≤
            #{n ∈ range Y | ¬ SumOfAtMost 3 7 n} + #{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 7 n} := by
          rw [hsplit, filter_union]; exact card_union_le _ _
        have h1 := ih Y hYN
        have h2 := hY0 Y hY L (by omega)
        have h3 : (7 * Y : ℝ) ≤ 6 * N := by
          have : 7 * Y ≤ 6 * N := by omega
          exact_mod_cast this
        have hc : (#{n ∈ range N | ¬ SumOfAtMost 3 7 n} : ℝ) ≤
            #{n ∈ range Y | ¬ SumOfAtMost 3 7 n} + #{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 7 n} := by
          exact_mod_cast hcount
        have hε' : (0 : ℝ) ≤ ε / 14 := by positivity
        have h4 := mul_le_mul_of_nonneg_left h3 hε'
        linarith
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 2 * C / ε < N0 := exists_nat_gt _
  refine ⟨N0, fun N hN => ?_⟩
  have hNr : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := claim N
  have h2 : 2 * C < ε * N := by
    have := (div_lt_iff₀ hε).mp hN0
    have h5 := mul_le_mul_of_nonneg_left hNr hε.le
    linarith
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  linarith

end Tetrahedral

#print axioms Tetrahedral.almost_all_seven
