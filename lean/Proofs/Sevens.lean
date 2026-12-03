import Proofs.SevensLocal

/-!
# Every large number is a sum of seven tetrahedral numbers, given Linnik's ternary theorem

We follow Brady ("Sums of seven octahedral numbers", J. London Math. Soc. 2016, Theorem 1 and the
proof of his Theorem 3), specialised to `Q(x) = (x³ − x)/6`, with the single ternary form

  `1009 x² + 1021 y² + 1033 z²`  and the auxiliary prime `s = 7`.

The deep input is **Linnik's theorem** on ternary quadratic forms (Brady's Lemma 4; Linnik–Malyšev
1956): if `α, β, γ, s` are pairwise coprime odd numbers, `s` prime, and `−αβ`, `−αγ`, `−βγ` are
squares modulo `γ`, `β`, `α` respectively, then `αx² + βy² + γz²` represents every sufficiently
large `m` with `(−αβγm / s) = 1`, `m ≢ 0 (mod 4)`, and `αβγm` primitively a sum of three squares.

We assume it in the weaker form `LinnikHyp` below, where the last two conditions are replaced by
`αβγm ≡ 3 (mod 8)`. This is implied by Linnik's theorem together with Gauss's theorem that every
`N ≡ 3 (mod 8)` is primitively a sum of three squares (`m` is then odd). The coefficients satisfy
Linnik's conditions: `linnik_conditions` checks them.
-/

set_option linter.mathlibStandardSet false

namespace Tetrahedral

open Simplex Finset Weyl

/-- **Linnik's ternary theorem** for `αx² + βy² + γz²` and the prime `s` (hypothesis form). -/
def LinnikHyp (α β γ s : ℕ) : Prop :=
  ∃ M0 : ℕ, ∀ m : ℕ, M0 < m → jacobiSym (-((α * β * γ * m : ℕ) : ℤ)) s = 1 →
    (α * β * γ * m) % 8 = 3 → ∃ x y z : ℤ, (α : ℤ) * x ^ 2 + β * y ^ 2 + γ * z ^ 2 = m

/-- The coefficients `1009, 1021, 1033` and `s = 7` satisfy the conditions of Linnik's theorem. -/
theorem linnik_conditions :
    Nat.Prime 7 ∧ Nat.Prime 1009 ∧ Nat.Prime 1021 ∧ Nat.Prime 1033 ∧
    (62 ^ 2 + 1009 * 1021) % 1033 = 0 ∧ (12 ^ 2 + 1009 * 1033) % 1021 = 0 ∧
    (349 ^ 2 + 1021 * 1033) % 1009 = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `Q(v) mod 7` for `v = 0, …, 6`. -/
def qt : Fin 7 → ZMod 7 := ![0, 0, 1, 4, 3, 6, 0]

lemma qt_spec (v : Fin 7) : ((Q (v.val : ℤ) : ℤ) : ZMod 7) = qt v := by
  fin_cases v <;> simp [qt, Q] <;> decide

/-- **The residue table modulo 7.** For every target `t` and unit `k`, some value `q = Q(v)` makes
`−3(t − q)k` a nonzero square (`3 ≡ αβγ (mod 7)`). -/
lemma res7 : ∀ t k : ZMod 7, k ≠ 0 →
    ∃ v : Fin 7, ∃ y : ZMod 7, -3 * (t - qt v) * k ≠ 0 ∧ y ^ 2 = -3 * (t - qt v) * k := by
  decide

/-- The constants of the window: `L = A + 336³/6 + 1`, `U = A + 1009³ − 1`, `A = (Σ cubes)/3`. -/
lemma pick_K (n : ℕ) (hn : 1070948486 * 2 ^ 45 ≤ n) : ∃ a b : ℕ,
    1070948486 * (2 ^ a * 3 ^ b) ^ 3 ≤ n ∧ n < 2091870037 * (2 ^ a * 3 ^ b) ^ 3 := by
  have hex : ∃ e, n < 1070948486 * 8 ^ (e + 1) := ⟨n, by
    have : n + 1 ≤ 8 ^ (n + 1) := by
      have := Nat.lt_pow_self (show 1 < 8 by norm_num) (n := n + 1); omega
    nlinarith⟩
  classical
  set e := Nat.find hex
  have he : n < 1070948486 * 8 ^ (e + 1) := Nat.find_spec hex
  have he15 : 15 ≤ e := by
    by_contra h
    push Not at h
    have : 8 ^ (e + 1) ≤ 8 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (8 : ℕ) ^ 15 = 2 ^ 45 := by norm_num
    nlinarith
  have hlow : 1070948486 * 8 ^ e ≤ n := by
    have hmin := Nat.find_min hex (show e - 1 < e by omega)
    push Not at hmin
    rwa [show e - 1 + 1 = e by omega] at hmin
  set B := 2 ^ (e - 15)
  have h8 : 8 ^ e = 2 ^ 45 * B ^ 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  have h81 : 8 ^ (e + 1) = 2 ^ 48 * B ^ 3 := by rw [pow_succ, h8]; ring
  rw [h8] at hlow; rw [h81] at he
  set X := B ^ 3
  have hK : ∀ i j : ℕ, (2 ^ (e - 15 + i) * 3 ^ j) ^ 3 = (2 ^ i * 3 ^ j) ^ 3 * X := by
    intro i j; rw [pow_add]; ring
  -- six candidates K = B·2^{15−3k}·9^k
  by_cases c5 : 1070948486 * 59049 ^ 3 * X ≤ n
  · refine ⟨e - 15 + 0, 10, ?_⟩; rw [hK]; norm_num at c5 he ⊢; omega
  by_cases c4 : 1070948486 * 52488 ^ 3 * X ≤ n
  · refine ⟨e - 15 + 3, 8, ?_⟩; rw [hK]; norm_num at c4 c5 ⊢; omega
  by_cases c3 : 1070948486 * 46656 ^ 3 * X ≤ n
  · refine ⟨e - 15 + 6, 6, ?_⟩; rw [hK]; norm_num at c3 c4 ⊢; omega
  by_cases c2 : 1070948486 * 41472 ^ 3 * X ≤ n
  · refine ⟨e - 15 + 9, 4, ?_⟩; rw [hK]; norm_num at c2 c3 ⊢; omega
  by_cases c1 : 1070948486 * 36864 ^ 3 * X ≤ n
  · refine ⟨e - 15 + 12, 2, ?_⟩; rw [hK]; norm_num at c1 c2 ⊢; omega
  · refine ⟨e - 15 + 15, 0, ?_⟩; rw [hK]; norm_num at c1 hlow ⊢; omega

lemma H7 : (1064185237 : ZMod 7) = 3 := by decide

lemma two_three_ne : (2 : ZMod 7) ≠ 0 ∧ (3 : ZMod 7) ≠ 0 := by decide

set_option maxHeartbeats 4000000 in
/-- **Sevens, conditionally.** If Linnik's ternary theorem holds for `1009x² + 1021y² + 1033z²`
with `s = 7`, then every sufficiently large number is a sum of at most seven tetrahedral numbers. -/
theorem sevens_of_linnik (hL : LinnikHyp 1009 1021 1033 7) :
    ∃ N0 : ℕ, ∀ n ≥ N0, SumOfAtMost 3 7 n := by
  obtain ⟨M0, hM0⟩ := hL
  set K1 := M0 + 1100 with hK1d
  refine ⟨1070948486 * 2 ^ 45 + 2091870037 * K1 ^ 3, fun n hn => ?_⟩
  obtain ⟨a, b, hlo, hhi⟩ := pick_K n (by omega)
  set K := 2 ^ a * 3 ^ b with hKd
  have hKK1 : K1 < K := by
    by_contra h
    push Not at h
    have h3 : K ^ 3 ≤ K1 ^ 3 := Nat.pow_le_pow_left h 3
    have := Nat.mul_le_mul_left 2091870037 h3
    omega
  -- integer data
  set k : ℤ := (K : ℤ) with hkd
  have hk1 : (K1 : ℤ) < k := by rw [hkd]; exact_mod_cast hKK1
  have hk0 : (1100 : ℤ) < k := by
    have : (1100 : ℤ) ≤ K1 := by rw [hK1d]; push_cast; omega
    linarith
  have hkpos : (0 : ℤ) < k := by linarith
  set u1 : ℤ := 1009 * k
  set u2 : ℤ := 1021 * k
  set u3 : ℤ := 1033 * k
  set S : ℤ := 2 * Q u1 + 2 * Q u2 + 2 * Q u3 with hSd
  have h6S : 6 * S = 6 * 1064626309 * k ^ 3 - 6126 * k := by
    have e1 := six_Q u1
    have e2 := six_Q u2
    have e3 := six_Q u3
    have : 6 * S = 2 * (6 * Q u1) + 2 * (6 * Q u2) + 2 * (6 * Q u3) := by rw [hSd]; ring
    rw [this, e1, e2, e3]; ring
  -- residues modulo 7
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hk7 : ((K : ℕ) : ZMod 7) ≠ 0 := by
    rw [hKd]; push_cast
    exact mul_ne_zero (pow_ne_zero _ two_three_ne.1) (pow_ne_zero _ two_three_ne.2)
  obtain ⟨v, y, hy0, hy⟩ := res7 ((((n : ℤ) - S : ℤ)) : ZMod 7) ((K : ℕ) : ZMod 7) hk7
  obtain ⟨w, hw, hw1, hw2⟩ := local_sol (a + 3) b 7 v.val (by norm_num) (by norm_num)
    ((n : ℤ) - S - 7 * k)
  have h8K : (2 : ℤ) ^ (a + 3) * 3 ^ b = 8 * k := by rw [hkd, hKd]; push_cast; ring
  rw [h8K] at hw1
  obtain ⟨j, hj⟩ := hw1
  set d : ℤ := (n : ℤ) - S - Q w with hdd
  set m : ℤ := 7 - 8 * j with hmd
  have hdm : d = k * m := by rw [hdd, hmd]; linear_combination -hj
  -- size of w and Q(w)
  have hw336 : (w : ℤ) < 336 * k := by
    have : 2 ^ (a + 3 + 1) * 3 ^ (b + 1) * 7 = 336 * K := by rw [hKd]; ring
    rw [this] at hw
    rw [hkd]; exact_mod_cast hw
  have hw0 : (0 : ℤ) ≤ w := Nat.cast_nonneg _
  have hQw := six_Q (w : ℤ)
  have hQw0 : 0 ≤ Q (w : ℤ) := Q_nonneg _ hw0
  have hQw3 : 6 * Q (w : ℤ) ≤ 37933056 * k ^ 3 := by
    have : (w : ℤ) ^ 3 ≤ (336 * k) ^ 3 := pow_le_pow_left₀ hw0 hw336.le 3
    nlinarith
  -- bounds for n
  have hnlo : 1070948486 * k ^ 3 ≤ (n : ℤ) := by
    have : ((1070948486 * K ^ 3 : ℕ) : ℤ) ≤ n := by exact_mod_cast hlo
    push_cast at this; exact this
  have hnhi : (n : ℤ) < 2091870037 * k ^ 3 := by
    have : (n : ℤ) < ((2091870037 * K ^ 3 : ℕ) : ℤ) := by exact_mod_cast hhi
    push_cast at this; exact this
  -- m is large and not too large
  have hk3 : (0 : ℤ) < k ^ 3 := by positivity
  have h6d : 6 * d = 6 * n - 6 * S - 6 * Q w := by rw [hdd]; ring
  have hdlo : k ^ 3 < d := by linarith
  have hkk : 6126 * k ≤ 6 * k ^ 3 := by
    have h2 : (1021 : ℤ) ≤ k ^ 2 := by nlinarith
    have : k * 1021 ≤ k * k ^ 2 := mul_le_mul_of_nonneg_left h2 hkpos.le
    have e : k * k ^ 2 = k ^ 3 := by ring
    linarith
  have hdhi : d < 1027243729 * k ^ 3 := by linarith
  have hmlo : k ^ 2 < m := by
    have : k * k ^ 2 < k * m := by rw [← hdm]; nlinarith
    exact lt_of_mul_lt_mul_left this hkpos.le
  have hmhi : m < 1027243729 * k ^ 2 := by
    have : k * m < k * (1027243729 * k ^ 2) := by rw [← hdm]; nlinarith
    exact lt_of_mul_lt_mul_left this hkpos.le
  have hm0 : 0 < m := by nlinarith
  set mN := m.toNat with hmN
  have hmNc : (mN : ℤ) = m := Int.toNat_of_nonneg hm0.le
  -- the three conditions of Linnik's theorem
  have hM : M0 < mN := by
    have : (M0 : ℤ) < m := by
      have : (M0 : ℤ) < K1 := by rw [hK1d]; push_cast; omega
      nlinarith
    omega
  have hmod : (1009 * 1021 * 1033 * mN) % 8 = 3 := by
    have : m % 8 = 7 := by rw [hmd]; omega
    omega
  have hjac : jacobiSym (-((1009 * 1021 * 1033 * mN : ℕ) : ℤ)) 7 = 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    -- in ZMod 7: K·m = (n − S) − q(v)
    have hQv : ((Q w : ℤ) : ZMod 7) = qt v := by
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (Q ((v.val % 7 : ℕ) : ℤ)) (Q w) 7).mpr
        (by exact_mod_cast hw2)
      rw [← h, Nat.mod_eq_of_lt v.isLt]
      exact qt_spec v
    have hKm : ((K : ℕ) : ZMod 7) * (m : ZMod 7) = (((n : ℤ) - S : ℤ) : ZMod 7) - qt v := by
      rw [← hQv]
      have hdm' : (K : ℤ) * m = (n : ℤ) - S - Q w := by rw [← hkd, ← hdm, hdd]
      have := congrArg (fun z : ℤ => (z : ZMod 7)) hdm'
      push_cast at this ⊢
      linear_combination this
    have hcast : (((-((1009 * 1021 * 1033 * mN : ℕ) : ℤ)) : ℤ) : ZMod 7) = -3 * (m : ZMod 7) := by
      rw [← hmNc]; push_cast
      rw [H7]; ring
    have key : -3 * (m : ZMod 7) * ((K : ℕ) : ZMod 7) ^ 2 = y ^ 2 := by
      rw [hy, ← hKm]; ring
    have hne : -3 * (m : ZMod 7) ≠ 0 := by
      intro h0
      apply hy0
      rw [← hKm]
      have : -3 * ((K : ℕ) : ZMod 7) * (m : ZMod 7) = (-3 * (m : ZMod 7)) * ((K : ℕ) : ZMod 7) := by ring
      calc -3 * (((K : ℕ) : ZMod 7) * (m : ZMod 7)) * ((K : ℕ) : ZMod 7)
          = (-3 * (m : ZMod 7)) * ((K : ℕ) : ZMod 7) ^ 2 := by ring
        _ = 0 := by rw [h0]; ring
    rw [legendreSym.eq_one_iff 7 (by rw [hcast]; exact hne), hcast]
    refine ⟨y * ((K : ℕ) : ZMod 7)⁻¹, ?_⟩
    have hinv : ((K : ℕ) : ZMod 7) * ((K : ℕ) : ZMod 7)⁻¹ = 1 := mul_inv_cancel₀ hk7
    calc -3 * (m : ZMod 7) = -3 * (m : ZMod 7) * (((K : ℕ) : ZMod 7) * ((K : ℕ) : ZMod 7)⁻¹) ^ 2 := by
          rw [hinv]; ring
      _ = (-3 * (m : ZMod 7) * ((K : ℕ) : ZMod 7) ^ 2) * ((K : ℕ) : ZMod 7)⁻¹ ^ 2 := by ring
      _ = y * ((K : ℕ) : ZMod 7)⁻¹ * (y * ((K : ℕ) : ZMod 7)⁻¹) := by rw [key]; ring
  obtain ⟨x, yy, z, hxyz⟩ := hM0 mN hM hjac hmod
  rw [hmNc] at hxyz
  push_cast at hxyz
  -- bounds on x, yy, z
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy2 : 0 ≤ yy ^ 2 := sq_nonneg yy
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hxb : |x| < u1 := by
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    have : 1009 * x ^ 2 < 1009 * u1 ^ 2 := by nlinarith
    linarith
  have hyb : |yy| < u2 := by
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    have : 1021 * yy ^ 2 < 1021 * u2 ^ 2 := by nlinarith
    linarith
  have hzb : |z| < u3 := by
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    have : 1033 * z ^ 2 < 1033 * u3 ^ 2 := by nlinarith
    linarith
  -- the representation
  set X := |x|
  set Y := |yy|
  set Z := |z|
  have hX0 : 0 ≤ X := abs_nonneg _
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hZ0 : 0 ≤ Z := abs_nonneg _
  have hrep : (n : ℤ) = Q (u1 + X) + Q (u1 - X) + Q (u2 + Y) + Q (u2 - Y) + Q (u3 + Z) +
      Q (u3 - Z) + Q w := by
    have hXs : X ^ 2 = x ^ 2 := sq_abs x
    have hYs : Y ^ 2 = yy ^ 2 := sq_abs yy
    have hZs : Z ^ 2 = z ^ 2 := sq_abs z
    have p1 := Q_pair u1 X
    have p2 := Q_pair u2 Y
    have p3 := Q_pair u3 Z
    rw [hXs] at p1; rw [hYs] at p2; rw [hZs] at p3
    have h1 : (n : ℤ) = S + d + Q w := by rw [hdd]; ring
    have hkm : k * m = u1 * x ^ 2 + u2 * yy ^ 2 + u3 * z ^ 2 := by rw [← hxyz]; ring
    rw [hdm, hkm, hSd] at h1
    linarith
  have hlist := sumOfAtMost_of_tets [(u1 + X).toNat, (u1 - X).toNat, (u2 + Y).toNat,
    (u2 - Y).toNat, (u3 + Z).toNat, (u3 - Z).toNat, w] n ?_
  · simpa using hlist
  have hu : (0 : ℤ) ≤ u1 ∧ (0 : ℤ) ≤ u2 ∧ (0 : ℤ) ≤ u3 := ⟨by positivity, by positivity, by positivity⟩
  have : ((([(u1 + X).toNat, (u1 - X).toNat, (u2 + Y).toNat, (u2 - Y).toNat, (u3 + Z).toNat,
      (u3 - Z).toNat, w].map tet).sum : ℕ) : ℤ) = n := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [tet_eq_Q]
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith),
      Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith),
      Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith), hrep]
    ring
  exact_mod_cast this

end Tetrahedral

#print axioms Tetrahedral.sevens_of_linnik
#print axioms Tetrahedral.pick_K
#print axioms Tetrahedral.res7
#print axioms Tetrahedral.qt_spec
#print axioms Tetrahedral.linnik_conditions
