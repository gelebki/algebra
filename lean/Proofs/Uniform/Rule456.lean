import Proofs.Uniform.PoolObstruction

/-!
# The mixed-centre rule `(4D, 5D, 6D)` and its uniform application

Convention `Q(k) = tet k = (k³ − k)/6`.

**Representation (`rep_456`).** Let `m` be even, `M = 3m/2`, `M ≡ 0, 3 (mod 4)`, and `5M ≠ 4^e(8l+7)`.
`G_rep` gives `M = a² + b² + 5c²`. Since `3 ∣ M`, reducing mod 3 gives `a² + b² ≡ c²`. After a swap,
`3 ∣ b`, and after a sign change, `a ≡ c (mod 3)`. Mod 4, all three of `a, b, c` have the same parity,
so `a ≡ c (mod 2)`. Then `x = (a+5c)/6`, `y = (a−c)/3`, `z = b/3` are integers, and
`36(4x² + 5y² + 6z²) = 4(a+5c)² + 20(a−c)² + 24b² = 24M = 36m`.
Usable forms: `m ≡ 10 (mod 16)` (`rep_456_10`), or `m mod 64 ∈ {16,24,40,48,56}` (`safe64_rep`).

**Six terms (`six_rule_456`).** Take centres `4H, 5H, 6H` with offsets `x, y, z`. Then
`3r = 405H³ − 15H + 3H(4x²+5y²+6z²)`, so `r + 5H = 135H³ + Hm`. The bound `m ≤ 64H²` gives
`|x| ≤ 4H`, `|y| ≤ 5H`, `|z| ≤ 6H`.

**Uniform slots (`seven_456`).** Let `D = 2^i` with `i ≥ 6`, and `189D³ ≤ n ≤ 199D³ − 5D`. Take `u < D` with
`Q(2u) ≡ n (mod D)`. For `j < 3` set `k_j = 2(u + jD)` and `m_j = (n − Q(k_j))/D + 5 − 135D²`.
Since `Q(k_j) < 36D³`, each `m_j` lies in `[0, 64D²]`. Mod 64, `m_j ≡ m_0 + 43·j·(1 − 12u²)`.
If some `m_j mod 64` is safe, then `n` is a sum of at most seven.
The kernel table `accept456_count` gives 25 of 64 classes of `m_0` for even `u` and 24 for odd `u`.
-/

namespace Tetrahedral

open Simplex Finset

lemma zmod3_456 : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 + 5 * c ^ 2 = 0 →
    (b = 0 ∧ a = c) ∨ (b = 0 ∧ a = -c) ∨ (a = 0 ∧ b = c) ∨ (a = 0 ∧ b = -c) := by decide

lemma zmod4_456 : ∀ a b c : ZMod 4, (a ^ 2 + b ^ 2 + 5 * c ^ 2 = 0 ∨ a ^ 2 + b ^ 2 + 5 * c ^ 2 = 3) →
    2 * (a - c) = 0 ∧ 2 * (a + c) = 0 ∧ 2 * (b - c) = 0 ∧ 2 * (b + c) = 0 := by decide

lemma two_dvd_of_zmod4' (t : ℤ) (h : 2 * (t : ZMod 4) = 0) : 2 ∣ t := by
  have : ((2 * t : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  omega

lemma fin456 (A B C : ℤ) (m M : ℕ) (h : A ^ 2 + B ^ 2 + 5 * C ^ 2 = M) (hM : 2 * M = 3 * m)
    (hB : 3 ∣ B) (h3 : 3 ∣ A - C) (h2 : 2 ∣ A - C) :
    ∃ x y z : ℤ, 4 * x ^ 2 + 5 * y ^ 2 + 6 * z ^ 2 = m := by
  obtain ⟨z, hz⟩ := hB
  obtain ⟨y, hy⟩ := h3
  have h6 : 6 ∣ A + 5 * C := by omega
  obtain ⟨x, hx⟩ := h6
  refine ⟨x, y, z, ?_⟩
  have hMz : (2 * M : ℤ) = 3 * m := by exact_mod_cast hM
  have : (36 : ℤ) * (4 * x ^ 2 + 5 * y ^ 2 + 6 * z ^ 2) = 36 * m := by
    have e1 : (6 * x) ^ 2 = (A + 5 * C) ^ 2 := by rw [hx]
    have e2 : (3 * y) ^ 2 = (A - C) ^ 2 := by rw [hy]
    have e3 : (3 * z) ^ 2 = B ^ 2 := by rw [hz]
    linear_combination 4 * e1 + 20 * e2 + 24 * e3 + 24 * h + 12 * hMz
  linarith

/-- **`4x² + 5y² + 6z²` from `G_rep`.** -/
theorem rep_456 (m M : ℕ) (hM : 2 * M = 3 * m) (h4 : M % 4 = 0 ∨ M % 4 = 3) (h5 : NotExc (5 * M)) :
    ∃ x y z : ℤ, 4 * x ^ 2 + 5 * y ^ 2 + 6 * z ^ 2 = m := by
  obtain ⟨a, b, c, h⟩ := G_rep M h5
  have h3M : M % 3 = 0 := by omega
  have hz3 : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 + 5 * (c : ZMod 3) ^ 2 = 0 := by
    have := congrArg (fun t : ℤ => (t : ZMod 3)) h
    push_cast at this
    rw [this, ← Nat.mod_add_div M 3, h3M]; push_cast
    rw [show (3 : ZMod 3) = 0 from rfl]; ring
  have hz4 : (a : ZMod 4) ^ 2 + (b : ZMod 4) ^ 2 + 5 * (c : ZMod 4) ^ 2 = 0 ∨
      (a : ZMod 4) ^ 2 + (b : ZMod 4) ^ 2 + 5 * (c : ZMod 4) ^ 2 = 3 := by
    have := congrArg (fun t : ℤ => (t : ZMod 4)) h
    push_cast at this
    rw [this, ← Nat.mod_add_div M 4]; push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, add_zero]
    rcases h4 with h4 | h4 <;> rw [h4] <;> simp
  obtain ⟨p1, p2, p3, p4⟩ := zmod4_456 _ _ _ hz4
  have d1 := two_dvd_of_zmod4' (a - c) (by push_cast; exact p1)
  have d2 := two_dvd_of_zmod4' (a - -c) (by push_cast; rw [sub_neg_eq_add]; exact p2)
  have d3 := two_dvd_of_zmod4' (b - c) (by push_cast; exact p3)
  have d4 := two_dvd_of_zmod4' (b - -c) (by push_cast; rw [sub_neg_eq_add]; exact p4)
  have t3 : ∀ s : ℤ, (s : ZMod 3) = 0 → (3 : ℤ) ∣ s := fun s hs =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp hs
  have t3' : ∀ s t : ℤ, (s : ZMod 3) = t → (3 : ℤ) ∣ s - t := fun s t hs => by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub t s 3).mp hs.symm
  rcases zmod3_456 _ _ _ hz3 with ⟨hb, hac⟩ | ⟨hb, hac⟩ | ⟨ha, hbc⟩ | ⟨ha, hbc⟩
  · exact fin456 a b c m M h hM (t3 _ hb) (t3' _ _ hac) d1
  · exact fin456 a b (-c) m M (by rw [← h]; ring) hM (t3 _ hb) (t3' _ _ (by push_cast; exact hac)) d2
  · exact fin456 b a c m M (by rw [← h]; ring) hM (t3 _ ha) (t3' _ _ hbc) d3
  · exact fin456 b a (-c) m M (by rw [← h]; ring) hM (t3 _ ha) (t3' _ _ (by push_cast; exact hbc)) d4

theorem rep_456_10 (m : ℕ) (h : m % 16 = 10) : ∃ x y z : ℤ, 4 * x ^ 2 + 5 * y ^ 2 + 6 * z ^ 2 = m :=
  rep_456 m (3 * m / 2) (by omega) (by omega) (notExc_of_mod8_G _ (by omega))

lemma notExc_of_mod32 (N : ℕ) (h : N % 32 = 4 ∨ N % 32 = 8 ∨ N % 32 = 12 ∨ N % 32 = 20 ∨ N % 32 = 24) :
    NotExc N := by
  intro e l he
  rcases e with _ | _ | e
  · simp at he; omega
  · simp at he; omega
  · have : 16 ∣ N := ⟨4 ^ e * (8 * l + 7), by rw [he, pow_succ, pow_succ]; ring⟩
    omega

theorem rep_456_8 (m : ℕ) (h8 : m % 8 = 0) (hN : NotExc (15 * m / 2)) :
    ∃ x y z : ℤ, 4 * x ^ 2 + 5 * y ^ 2 + 6 * z ^ 2 = m :=
  rep_456 m (3 * m / 2) (by omega) (by omega) (by rw [show 5 * (3 * m / 2) = 15 * m / 2 by omega]; exact hN)

/-- Safe residues of `m` mod 64 for the `(4,5,6)` rule. -/
def safe64 (x : ℕ) : Bool := x % 16 == 10 || x == 16 || x == 24 || x == 40 || x == 48 || x == 56

theorem safe64_rep (m : ℕ) (h : safe64 (m % 64) = true) :
    ∃ x y z : ℤ, 4 * x ^ 2 + 5 * y ^ 2 + 6 * z ^ 2 = m := by
  simp only [safe64, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact rep_456_10 m (by omega)
  all_goals exact rep_456_8 m (by omega) (notExc_of_mod32 _ (by omega))

/-- **Six-term wrapper for centres `(4H, 5H, 6H)`.** -/
theorem six_rule_456 (r H m : ℕ) (x y z : ℤ) (hm : m ≤ 64 * H ^ 2)
    (hxyz : 4 * x ^ 2 + 5 * y ^ 2 + 6 * z ^ 2 = m) (hr : r + 5 * H = 135 * H ^ 3 + H * m) :
    SumOfAtMost 3 6 r := by
  have hmz : (m : ℤ) ≤ 64 * (H : ℤ) ^ 2 := by exact_mod_cast hm
  have hx2 := sq_nonneg x; have hy2 := sq_nonneg y; have hz2 := sq_nonneg z
  have bx : x.natAbs ≤ 4 * H := by
    have : x ^ 2 ≤ ((4 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
    have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
  have by' : y.natAbs ≤ 5 * H := by
    have : y ^ 2 ≤ ((5 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
    have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
  have bz : z.natAbs ≤ 6 * H := by
    have : z ^ 2 ≤ ((6 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
    have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
  refine six_of_centres r H 4 5 6 x y z bx by' bz ?_
  have hrz : (r : ℤ) + 5 * H = 135 * (H : ℤ) ^ 3 + H * m := by exact_mod_cast hr
  push_cast
  rw [← hxyz] at hrz
  linear_combination 3 * hrz

/-- Seven terms from a `(4,5,6)` slot: `D ∣ n − Q(k)` and `m = (n − Q(k))/D + 5 − 135D² ∈ [0, 64D²]` safe. -/
theorem seven_456_of (n k D S : ℕ) (hD : 0 < D) (hk : tet k ≤ n) (hS : n - tet k = D * S)
    (hlo : 135 * D ^ 2 ≤ S + 5) (hhi : S + 5 ≤ 199 * D ^ 2)
    (hsafe : safe64 ((S + 5 - 135 * D ^ 2) % 64) = true) : SumOfAtMost 3 7 n := by
  obtain ⟨x, y, z, hxyz⟩ := safe64_rep _ hsafe
  have h6 := six_rule_456 (n - tet k) D (S + 5 - 135 * D ^ 2) x y z (by omega) hxyz (by
    rw [hS]
    have : D * (S + 5 - 135 * D ^ 2) = D * (S + 5) - D * (135 * D ^ 2) := Nat.mul_sub _ _ _
    have h2 : D * (135 * D ^ 2) ≤ D * (S + 5) := Nat.mul_le_mul_left _ hlo
    rw [this, show 135 * D ^ 3 = D * (135 * D ^ 2) by ring]; rw [mul_add] at h2 ⊢; omega)
  have := seven_of_six_add _ k h6
  rwa [show tet k + (n - tet k) = n by omega] at this

/-- **i = 20 regression** (below the finite endpoint; validates the mechanism): `k = 3917530`,
`m = 64602512927978`, `(x,y,z) = (774219, 3527176, 47)`; indices
`3917530, 4968523, 3420085, 8770056, 1715704, 6291503, 6291409`. -/
theorem regression_456_i20 : SumOfAtMost 3 7 233405463502471701453 := by
  have hk : tet 3917530 = 10020415784585143245 := by
    unfold tet; rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h6 := six_rule_456 (233405463502471701453 - tet 3917530) 1048576 64602512927978 774219 3527176 47
    (by norm_num) (by norm_num) (by rw [hk]; norm_num)
  have := seven_of_six_add _ 3917530 h6
  rwa [show tet 3917530 + (233405463502471701453 - tet 3917530) = 233405463502471701453 by
    rw [hk]] at this

/-! ### Uniform slots -/

/-- `(1 − 12u²)/3 mod 64` (inverse of 3 is 43). -/
def del456 (u : ℕ) : ℕ := ((((1 : ℤ) - 12 * (u : ℤ) ^ 2) * 43) % 64).toNat

def accept456 (u8 m0 : ℕ) : Bool :=
  safe64 (m0 % 64) || safe64 ((m0 + del456 u8) % 64) || safe64 ((m0 + 2 * del456 u8) % 64)

/-- Kernel count: 25 accepted classes for even `u`, 24 for odd `u`. -/
theorem accept456_count : ∀ u8 < 8,
    ((range 64).filter (fun m0 => accept456 u8 m0 = true)).card = if u8 % 2 = 0 then 25 else 24 := by
  decide

lemma del456_mod (u : ℕ) : ((del456 (u % 8) : ℕ) : ZMod 64) = ((1 - 12 * (u : ℤ) ^ 2) * 43 : ℤ) := by
  unfold del456
  have h0 : (0 : ℤ) ≤ ((1 : ℤ) - 12 * ((u % 8 : ℕ) : ℤ) ^ 2) * 43 % 64 := Int.emod_nonneg _ (by norm_num)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, show (64 : ℤ) = ((64 : ℕ) : ℤ) by norm_num, ZMod.intCast_mod]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have e := Nat.mod_add_div u 8
  generalize u % 8 = b at e ⊢
  generalize u / 8 = q at e
  subst e
  exact ⟨-(129 * (q : ℤ) * b + 516 * (q : ℤ) ^ 2), by push_cast; ring⟩

/-- **Uniform `(4,5,6)` recovery.** -/
theorem seven_456 (i n u : ℕ) (hi : 6 ≤ i) (hu : u < 2 ^ i) (hsel : tet (2 * u) % 2 ^ i = n % 2 ^ i)
    (hlo : 189 * (2 ^ i) ^ 3 ≤ n) (hhi : n + 5 * 2 ^ i ≤ 199 * (2 ^ i) ^ 3)
    (hacc : accept456 (u % 8) (((n - tet (2 * u)) / 2 ^ i + 5 - 135 * (2 ^ i) ^ 2) % 64) = true) :
    SumOfAtMost 3 7 n := by
  set D := 2 ^ i with hD
  have hD0 : 0 < D := by positivity
  have h64 : 64 ∣ D := by rw [hD, show i = 6 + (i - 6) by omega, pow_add]; exact dvd_mul_right _ _
  -- each slot
  have slot : ∀ j < 3, tet (2 * (u + j * D)) ≤ n ∧
      ∃ S, n - tet (2 * (u + j * D)) = D * S ∧ 135 * D ^ 2 ≤ S + 5 ∧ S + 5 ≤ 199 * D ^ 2 ∧
        (3 * ((S + 5 - 135 * D ^ 2 : ℕ) : ℤ) =
          3 * (((n - tet (2 * u)) / D + 5 - 135 * D ^ 2 : ℕ) : ℤ)
            - (12 * j * u ^ 2 + 12 * j ^ 2 * D * u + 4 * j ^ 3 * D ^ 2 - j)) := by
    intro j hj
    obtain ⟨hC, hC3⟩ := Cj_spec u D i j hD
    have hk6 : 6 * tet (2 * (u + j * D)) < 216 * D ^ 3 := by
      have h := six_mul_tet_int (2 * (u + j * D))
      have hx : 2 * (u + j * D) < 6 * D := by nlinarith
      have hx3 : (2 * (u + j * D)) ^ 3 < (6 * D) ^ 3 := Nat.pow_lt_pow_left hx (by norm_num)
      have : ((6 * tet (2 * (u + j * D)) : ℕ) : ℤ) ≤ ((2 * (u + j * D)) ^ 3 : ℕ) := by
        push_cast at h ⊢; nlinarith
      have : 6 * tet (2 * (u + j * D)) ≤ (2 * (u + j * D)) ^ 3 := by exact_mod_cast this
      calc _ ≤ _ := this
        _ < (6 * D) ^ 3 := hx3
        _ = 216 * D ^ 3 := by ring
    have hmono := tet_two_mono u (u + j * D) (by omega)
    have hD3 : 5 * D ≤ 5 * D ^ 3 := by
      have := Nat.le_self_pow (n := 3) (by norm_num) D; omega
    have hkn : tet (2 * (u + j * D)) ≤ n := by omega
    have hdu : D ∣ n - tet (2 * u) := by
      apply Nat.dvd_of_mod_eq_zero; apply Nat.sub_mod_eq_zero_of_mod_eq; exact hsel.symm
    obtain ⟨S0, hS0⟩ := hdu
    set C := Cj u D j
    have hS : n - tet (2 * (u + j * D)) = D * (S0 - C) := by
      rw [Nat.mul_sub]; omega
    refine ⟨hkn, S0 - C, hS, ?_, ?_, ?_⟩
    · have : 135 * D ^ 3 ≤ D * (S0 - C) + 5 * D := by rw [← hS]; omega
      have : D * (135 * D ^ 2) ≤ D * (S0 - C + 5) := by rw [mul_add]; nlinarith
      exact Nat.le_of_mul_le_mul_left this hD0
    · have : D * (S0 - C + 5) ≤ D * (199 * D ^ 2) := by
        rw [mul_add]; have : D * (S0 - C) ≤ n := by rw [← hS]; omega
        nlinarith
      exact Nat.le_of_mul_le_mul_left this hD0
    · have hq : (n - tet (2 * u)) / D = S0 := by rw [hS0]; exact Nat.mul_div_cancel_left _ hD0
      have hCle : C ≤ S0 := by
        have : D * C ≤ D * S0 := by rw [hC, ← hS0]; omega
        exact Nat.le_of_mul_le_mul_left this hD0
      have l1 : 135 * D ^ 2 ≤ S0 - C + 5 := by
        have : 135 * D ^ 3 ≤ D * (S0 - C) + 5 * D := by rw [← hS]; omega
        have : D * (135 * D ^ 2) ≤ D * (S0 - C + 5) := by rw [mul_add]; nlinarith
        exact Nat.le_of_mul_le_mul_left this hD0
      rw [hq]
      have e1 : ((S0 - C + 5 - 135 * D ^ 2 : ℕ) : ℤ) = (S0 : ℤ) - C + 5 - 135 * D ^ 2 := by
        push_cast [hCle, l1]; ring
      have e2 : ((S0 + 5 - 135 * D ^ 2 : ℕ) : ℤ) = (S0 : ℤ) + 5 - 135 * D ^ 2 := by
        have : 135 * D ^ 2 ≤ S0 + 5 := by omega
        push_cast [this]; ring
      rw [e1, e2]; linear_combination (-1 : ℤ) * hC3
  -- pick the accepted slot
  set m0 := (n - tet (2 * u)) / D + 5 - 135 * D ^ 2 with hm0
  have hmod : ∀ j : ℕ, j < 3 → ∀ S : ℕ, (3 * ((S + 5 - 135 * D ^ 2 : ℕ) : ℤ) = 3 * (m0 : ℤ)
      - (12 * (j : ℤ) * u ^ 2 + 12 * (j : ℤ) ^ 2 * D * u + 4 * (j : ℤ) ^ 3 * D ^ 2 - j)) →
      (S + 5 - 135 * D ^ 2) % 64 = (m0 + j * del456 (u % 8)) % 64 := by
    intro j _ S hS
    rw [← ZMod.natCast_eq_natCast_iff']
    have hDz : (D : ZMod 64) = 0 := (ZMod.natCast_eq_zero_iff D 64).mpr h64
    have := congrArg (fun t : ℤ => (t : ZMod 64)) hS
    push_cast at this
    rw [hDz] at this
    push_cast; rw [del456_mod]
    generalize ((S + 5 - 135 * D ^ 2 : ℕ) : ZMod 64) = X at this ⊢
    have k129 : (43 : ZMod 64) * 3 = 1 := by decide
    have k128 : (128 : ZMod 64) = 0 := by decide
    have key : X = 43 * (3 * X) := by rw [← mul_assoc, k129, one_mul]
    rw [key, this]
    push_cast
    linear_combination (m0 : ZMod 64) * k128
  have use : ∀ j < 3, safe64 ((m0 + j * del456 (u % 8)) % 64) = true → SumOfAtMost 3 7 n := by
    intro j hj hs
    obtain ⟨hkn, S, hS, h1, h2, h3⟩ := slot j hj
    exact seven_456_of n _ D S hD0 hkn hS h1 h2 (by rw [hmod j hj S h3]; exact hs)
  simp only [accept456, Bool.or_eq_true] at hacc
  rcases hacc with (h | h) | h
  · exact use 0 (by norm_num) (by simpa using h)
  · exact use 1 (by norm_num) (by simpa using h)
  · exact use 2 (by norm_num) (by simpa using h)

/-! ### Blocks along a progression

For fixed `u`, replacing `n` by `n + t·D·P` keeps `u` (since `n mod D` is unchanged) and replaces `m₀` by
`m₀ + tP`. For odd `P`, `t ↦ (m₀ + tP) mod 64` permutes `range 64`. So in any 64 consecutive terms, exactly
25 (even `u`) or 24 (odd `u`) are accepted. This holds even on a CRT class that defeats a fixed prime pool. -/

lemma m0_shift (D n u t P : ℕ) (hD : 0 < D) (hk : tet (2 * u) ≤ n) :
    (n + t * (D * P) - tet (2 * u)) / D = (n - tet (2 * u)) / D + t * P := by
  rw [show n + t * (D * P) - tet (2 * u) = (n - tet (2 * u)) + D * (t * P) by
    rw [show t * (D * P) = D * (t * P) by ring]; omega]
  rw [Nat.add_mul_div_left _ _ hD]

theorem block456 (u8 m0 P : ℕ) (hP : P % 2 = 1) :
    ((range 64).filter (fun t => accept456 u8 ((m0 + t * P) % 64) = true)).card
      = ((range 64).filter (fun x => accept456 u8 x = true)).card := by
  set f : ℕ → ℕ := fun t => (m0 + t * P) % 64 with hf
  have hc : Nat.Coprime P 64 := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
    exact Nat.Coprime.pow_right 6 ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))
  have hinj : Set.InjOn f (range 64) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h1 : m0 + a * P ≡ m0 + b * P [MOD 64] := hab
    have h2 : a * P ≡ b * P [MOD 64] := Nat.ModEq.add_left_cancel' m0 h1
    have h3 : a ≡ b [MOD 64] := Nat.ModEq.cancel_right_of_coprime (by
      rw [Nat.gcd_comm]; exact hc) h2
    unfold Nat.ModEq at h3; rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  have himg : (range 64).image f = range 64 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [mem_image] at hx; obtain ⟨t, _, rfl⟩ := hx
      exact mem_range.mpr (Nat.mod_lt _ (by norm_num))
    · rw [card_image_of_injOn hinj]
  have e := congrArg Finset.card (Finset.filter_image (s := range 64) (f := f) (p := fun x => accept456 u8 x = true))
  rw [himg, card_image_of_injOn (hinj.mono (by intro x hx; simp at hx ⊢; exact hx.1))] at e
  exact e.symm

end Tetrahedral
