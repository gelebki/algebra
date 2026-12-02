import Proofs.WatsonEight

/-!
# Infinite families of sums of four (and five) tetrahedral numbers

Two pairs around a centre cost four tetrahedral numbers and need a **sum of two squares** (where
Watson's three pairs needed a sum of three squares):

* **Integer centre.** `tet(x+a) + tet(x−a) + tet(x+b) + tet(x−b) = 4·tet x + x·(a² + b²)`.
* **Half-integer centre.** For odd `m` and odd `u, v ≤ m`, the four values
  `tet((m±u)/2), tet((m±v)/2)` add up to `n` with `24·n = 2m³ − 8m + 3m·(u² + v²)`.

With Fermat's two-square theorem this gives explicit infinite families of sums of four, for
example `4·tet x + x·p` for every prime `p ≡ 1 (mod 4)` with `p ≤ x²`.

**Reduction of Pollock's conjecture.** Call `Fam` the union of both families. If every
`n ≥ 27254` is `tet z + f` with `f ∈ Fam`, then every natural number is a sum of at most five
tetrahedral numbers. (Numerically, this structured statement holds for all `27254 ≤ n ≤ 10⁹`.)
The numbers below 27254 are checked here by the kernel with a bitmask computation.
-/

namespace Tetrahedral

open Simplex

/-! ### Integer centre -/

/-- **Two pairs.** For `a, b ≤ x`: `4·tet x + x·(a² + b²)` is a sum of at most four. -/
theorem two_pairs (x a b : ℕ) (ha : a ≤ x) (hb : b ≤ x) :
    SumOfAtMost 3 4 (4 * tet x + x * (a ^ 2 + b ^ 2)) := by
  have := sumOfAtMost_of_tets [x + a, x - a, x + b, x - b] (4 * tet x + x * (a ^ 2 + b ^ 2)) ?_
  · simpa using this
  have pa := pair_identity x a ha
  have pb := pair_identity x b hb
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith

lemma le_of_sq_le (x a s : ℕ) (hs : s ≤ x ^ 2) (ha : a ^ 2 ≤ s) : a ≤ x := by
  by_contra h
  push Not at h
  have : (x + 1) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h 2
  nlinarith

/-- If `s ≤ x²` is a sum of two squares, `4·tet x + x·s` is a sum of at most four. -/
theorem two_pairs_of_sum (x s : ℕ) (hs : s ≤ x ^ 2) (h : ∃ a b, s = a ^ 2 + b ^ 2) :
    SumOfAtMost 3 4 (4 * tet x + x * s) := by
  obtain ⟨a, b, rfl⟩ := h
  exact two_pairs x a b (le_of_sq_le x a _ hs (by nlinarith [sq_nonneg b]))
    (le_of_sq_le x b _ hs (by nlinarith [sq_nonneg a]))

/-- **Fermat form.** If `s ≤ x²` and every prime `q ≡ 3 (mod 4)` divides `s` to an even power,
then `4·tet x + x·s` is a sum of at most four tetrahedral numbers. -/
theorem two_pairs_fermat (x s : ℕ) (hs : s ≤ x ^ 2)
    (h : ∀ q ∈ s.primeFactors, q % 4 = 3 → Even (padicValNat q s)) :
    SumOfAtMost 3 4 (4 * tet x + x * s) :=
  two_pairs_of_sum x s hs (Nat.eq_sq_add_sq_iff.mpr h)

/-- For every prime `p ≡ 1 (mod 4)` and every `x` with `p ≤ x²`, `4·tet x + x·p` is a sum of at
most four tetrahedral numbers. -/
theorem two_pairs_prime (x p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) (hpx : p ≤ x ^ 2) :
    SumOfAtMost 3 4 (4 * tet x + x * p) := by
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact two_pairs_of_sum x p hpx ⟨a, b, hab.symm⟩

/-! ### Half-integer centre -/

lemma sq_mod8_odd (u : ℕ) (h : u % 2 = 1) : u ^ 2 % 8 = 1 := by
  have := Nat.mod_lt u (show 8 > 0 by norm_num)
  have h2 : u % 8 % 2 = 1 := by omega
  rw [Nat.pow_mod]
  interval_cases hh : u % 8 <;> simp_all

lemma sq_mod8_even (u : ℕ) (h : u % 2 = 0) : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 4 := by
  have := Nat.mod_lt u (show 8 > 0 by norm_num)
  have h2 : u % 8 % 2 = 0 := by omega
  rw [Nat.pow_mod]
  interval_cases hh : u % 8 <;> simp_all

/-- If `u² + v² ≡ 2 (mod 8)` then `u` and `v` are odd. -/
lemma odd_of_two_mod8 (u v : ℕ) (h : (u ^ 2 + v ^ 2) % 8 = 2) : u % 2 = 1 ∧ v % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · have := sq_mod8_even u hu; have := sq_mod8_even v hv; omega
  · have := sq_mod8_even u hu; have := sq_mod8_odd v hv; omega
  · have := sq_mod8_odd u hu; have := sq_mod8_even v hv; omega
  · exact ⟨hu, hv⟩

/-- **Two pairs around `m/2`.** For odd `m` and odd `u, v ≤ m`, some `n` with
`24·n = 2m³ − 8m + 3m·(u² + v²)` is a sum of at most four tetrahedral numbers. -/
theorem half_two_pairs (m u v : ℕ) (hm : m % 2 = 1) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hum : u ≤ m) (hvm : v ≤ m) : ∃ n : ℕ, (24 * n : ℤ) = 2 * m ^ 3 - 8 * m + 3 * m * (u ^ 2 + v ^ 2) ∧
      SumOfAtMost 3 4 n := by
  set n := tet ((m + u) / 2) + tet ((m - u) / 2) + tet ((m + v) / 2) + tet ((m - v) / 2)
  refine ⟨n, ?_, ?_⟩
  · have pu := half_pair m u hm hu hum
    have pv := half_pair m v hm hv hvm
    have : (48 * n : ℤ) = 4 * m ^ 3 - 16 * m + 6 * m * (u ^ 2 + v ^ 2) := by
      simp only [n]; push_cast; linear_combination pu + pv
    linarith
  · have := sumOfAtMost_of_tets [(m + u) / 2, (m - u) / 2, (m + v) / 2, (m - v) / 2] n
      (by simp [n]; ring)
    simpa using this

/-- If `m` is odd and `s ≤ m²` is a sum of two squares with `s ≡ 2 (mod 8)`, then
`(2m³ − 8m + 3m·s)/24` is a whole number and a sum of at most four tetrahedral numbers. -/
theorem half_two_pairs_of_sum (m s : ℕ) (hm : m % 2 = 1) (hs8 : s % 8 = 2) (hs : s ≤ m ^ 2)
    (h : ∃ u v, s = u ^ 2 + v ^ 2) :
    ∃ n : ℕ, (24 * n : ℤ) = 2 * m ^ 3 - 8 * m + 3 * m * s ∧ SumOfAtMost 3 4 n := by
  obtain ⟨u, v, rfl⟩ := h
  obtain ⟨hu, hv⟩ := odd_of_two_mod8 u v hs8
  obtain ⟨n, hn, hsum⟩ := half_two_pairs m u v hm hu hv
    (le_of_sq_le m u _ hs (by nlinarith [sq_nonneg v]))
    (le_of_sq_le m v _ hs (by nlinarith [sq_nonneg u]))
  exact ⟨n, by rw [hn]; push_cast; ring, hsum⟩

/-- For odd `m` and every prime `p ≡ 1 (mod 4)` with `2p ≤ m²`, `(2m³ − 8m + 6m·p)/24` is a sum of
at most four tetrahedral numbers. -/
theorem half_two_pairs_prime (m p : ℕ) (hm : m % 2 = 1) (hp : p.Prime) (h4 : p % 4 = 1)
    (hpm : 2 * p ≤ m ^ 2) :
    ∃ n : ℕ, (24 * n : ℤ) = 2 * m ^ 3 - 8 * m + 6 * m * p ∧ SumOfAtMost 3 4 n := by
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  -- 2p = (a + b)² + (a − b)², written with `max`/`min` to stay in ℕ
  have h2 : ∃ u v, 2 * p = u ^ 2 + v ^ 2 := by
    rcases le_total b a with hba | hab'
    · refine ⟨a + b, a - b, ?_⟩
      zify [hba]; rw [← hab]; push_cast; ring
    · refine ⟨a + b, b - a, ?_⟩
      zify [hab']; rw [← hab]; push_cast; ring
  obtain ⟨n, hn, hsum⟩ := half_two_pairs_of_sum m (2 * p) hm (by omega) hpm h2
  exact ⟨n, by rw [hn]; push_cast; ring, hsum⟩

/-! ### The combined family -/

/-- `n` is a sum of four tetrahedral numbers by two pairs around an integer or half-integer
centre. -/
def Fam (n : ℕ) : Prop :=
  (∃ x a b, a ≤ x ∧ b ≤ x ∧ n = 4 * tet x + x * (a ^ 2 + b ^ 2)) ∨
  (∃ m u v : ℕ, m % 2 = 1 ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ u ≤ m ∧ v ≤ m ∧
    (48 * n : ℤ) = 4 * m ^ 3 - 16 * m + 6 * m * (u ^ 2 + v ^ 2))

theorem fam_four (n : ℕ) (h : Fam n) : SumOfAtMost 3 4 n := by
  rcases h with ⟨x, a, b, ha, hb, rfl⟩ | ⟨m, u, v, hm, hu, hv, hum, hvm, hn⟩
  · exact two_pairs x a b ha hb
  · obtain ⟨n', hn', hsum⟩ := half_two_pairs m u v hm hu hv hum hvm
    have : (n' : ℤ) = n := by linarith
    rw [show n = n' by exact_mod_cast this.symm]
    exact hsum

/-! ### Kernel check below 27254 by bitmasks -/

/-- One more term: `S ||| (S <<< t₁) ||| (S <<< t₂) ||| …`. -/
def addTerm (ts : List ℕ) (S : ℕ) : ℕ := ts.foldl (fun acc t => acc ||| (S <<< t)) S

lemma addTerm_spec (ts : List ℕ) (S n : ℕ) : ∀ acc, (ts.foldl (fun acc t => acc ||| (S <<< t)) acc).testBit n = true →
    acc.testBit n = true ∨ ∃ t ∈ ts, t ≤ n ∧ S.testBit (n - t) = true := by
  induction ts with
  | nil => intro acc h; exact Or.inl h
  | cons t ts ih =>
    intro acc h
    rcases ih _ h with h' | ⟨t', ht', h1, h2⟩
    · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h'
      rcases h' with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨t, by simp, h1, h2⟩
    · exact Or.inr ⟨t', by simp [ht'], h1, h2⟩

/-- Tetrahedral numbers `C(i+3, 3)` for `i < 54` (up to 27720). -/
def tets54 : List ℕ := (List.range 54).map (entry 3)

/-- Bitmask of the numbers that are sums of at most `k` tetrahedral numbers (from `tets54`). -/
def mask : ℕ → ℕ
  | 0 => 1
  | k + 1 => addTerm tets54 (mask k)

lemma mask_spec (k n : ℕ) (h : (mask k).testBit n = true) : SumOfAtMost 3 k n := by
  induction k generalizing n with
  | zero =>
    simp only [mask, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨[], by simp, by simp, by simp [h]⟩
  | succ k ih =>
    rcases addTerm_spec tets54 (mask k) n (mask k) h with h' | ⟨t, ht, htn, h'⟩
    · obtain ⟨l, hl, he, hs⟩ := ih n h'
      exact ⟨l, by omega, he, hs⟩
    · obtain ⟨l, hl, he, hs⟩ := ih (n - t) h'
      refine ⟨t :: l, by simp; omega, ?_, by simp [hs]; omega⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp only [tets54, List.mem_map, List.mem_range] at ht
        obtain ⟨i, -, rfl⟩ := ht
        exact (isEntry_iff 3 _).mpr ⟨i, rfl⟩
      · exact he v hv

lemma mask5_full : mask 5 &&& (2 ^ 27254 - 1) = 2 ^ 27254 - 1 := by decide +kernel

/-- **Pollock below 27254** (kernel-checked): every `n < 27254` is a sum of at most five. -/
theorem five_below_27254 (n : ℕ) (hn : n < 27254) : SumOfAtMost 3 5 n := by
  apply mask_spec
  have h := congrArg (fun z => z.testBit n) mask5_full
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hn, decide_true, Bool.and_true] at h
  exact h

/-- **Reduction of Pollock's conjecture to a two-squares statement.** If every `n ≥ 27254` is a
tetrahedral number plus a member of `Fam`, then every natural number is a sum of at most five
tetrahedral numbers. -/
theorem pollock_of_structured (H : ∀ n, 27254 ≤ n → ∃ z, tet z ≤ n ∧ Fam (n - tet z)) (n : ℕ) :
    SumOfAtMost 3 5 n := by
  rcases Nat.lt_or_ge n 27254 with h | h
  · exact five_below_27254 n h
  · obtain ⟨z, hz, hf⟩ := H n h
    have one := sumOfAtMost_of_tets [z] (tet z) (by simp)
    have := SumOfAtMost.add' one (fam_four _ hf)
    rw [show tet z + (n - tet z) = n by omega] at this
    simpa using this

end Tetrahedral

#print axioms Tetrahedral.two_pairs_prime
#print axioms Tetrahedral.half_two_pairs_prime
#print axioms Tetrahedral.pollock_of_structured
