import Proofs.Hua

/-!
# Two values of `Q(6u)` hit every residue class

`F(u) = Q(6u) = 36u³ − u`.

**`two_F_cover`:** for every `m ≥ 1` and every `r`, there are `0 ≤ u, v < m` with `F(u) + F(v) ≡ r (mod m)`.

Proof.
* **`p = 2, 3`:** `F(u + y) = F(u) + y(108u² − 1) + y²(108u + 36y)` and `p ∣ 36`, so one copy of `F` is already
  surjective modulo `pᵏ` (`lift23`).
* **`p ≥ 5`:** use `f(x) = x³ − x` (`6F(u) = f(6u)`).
  * `f x = f y ↔ x = y ∨ x² + xy + y² = 1`.
  * The conic has at most `p + 2` points (`conic_card_le`): the injection `(x, y) ↦ y/(x − 1)` off `x = 1`,
    plus the two points with `x = 1`.
  * So the collision count is at most `2p + 2`, and Cauchy–Schwarz gives `p² ≤ |f(𝔽_p)|·(2p + 2)`,
    hence `2|f(𝔽_p)| > p` (`two_image_gt`). Two copies of the image cover `𝔽_p`.
  * A critical point `x` (`3x² = 1`) has the twin `−2x`, with `f(−2x) = f(x)` and `f′(−2x) = 3 ≠ 0`.
  * Hensel lifting gives the result modulo `pᵏ` (`hensel`), and dividing by `6` (a unit) gives it for `F`.
* **CRT:** `cov_mul`.
-/

namespace TwoCubes

open Finset

/-- `F(u) = 36u³ − u = Q(6u)`. -/
def F (u : ℤ) : ℤ := 36 * u ^ 3 - u

lemma Q_six_mul (u : ℤ) : Weyl.Q (6 * u) = F u := by
  have h := Weyl.six_Q (6 * u)
  have h2 : (6 * u) ^ 3 - 6 * u = 6 * (36 * u ^ 3 - u) := by ring
  unfold F; linarith

lemma F_sub (u v : ℤ) : F u - F v = (u - v) * (36 * (u ^ 2 + u * v + v ^ 2) - 1) := by unfold F; ring

lemma F_dvd_of_dvd {m u v : ℤ} (h : m ∣ u - v) : m ∣ F u - F v := by
  rw [F_sub]; exact Dvd.dvd.mul_right h _

/-- `m` is covered by two copies of `F`. -/
def Cov (m : ℤ) : Prop := ∀ r : ℤ, ∃ u v : ℤ, m ∣ F u + F v - r

/-- **CRT step.** -/
lemma cov_mul {a b : ℤ} (hab : IsCoprime a b) (ha : Cov a) (hb : Cov b) : Cov (a * b) := by
  intro r
  obtain ⟨u1, v1, h1⟩ := ha r
  obtain ⟨u2, v2, h2⟩ := hb r
  obtain ⟨x, y, hxy⟩ := id hab
  refine ⟨u1 + (u2 - u1) * x * a, v1 + (v2 - v1) * x * a, hab.mul_dvd ?_ ?_⟩
  · have e1 : a ∣ (u1 + (u2 - u1) * x * a) - u1 := ⟨(u2 - u1) * x, by ring⟩
    have e2 : a ∣ (v1 + (v2 - v1) * x * a) - v1 := ⟨(v2 - v1) * x, by ring⟩
    have := dvd_add (dvd_add (F_dvd_of_dvd e1) (F_dvd_of_dvd e2)) h1
    convert this using 1; ring
  · have e1 : b ∣ (u1 + (u2 - u1) * x * a) - u2 := ⟨(u1 - u2) * y, by linear_combination (u2 - u1) * hxy⟩
    have e2 : b ∣ (v1 + (v2 - v1) * x * a) - v2 := ⟨(v1 - v2) * y, by linear_combination (v2 - v1) * hxy⟩
    have := dvd_add (dvd_add (F_dvd_of_dvd e1) (F_dvd_of_dvd e2)) h2
    convert this using 1; ring

/-- **`p ∣ 36`: one copy of `F` is surjective modulo `pᵏ`.** -/
lemma lift23 (p : ℤ) (hp : p ∣ 36) (c : ℤ) : ∀ k : ℕ, ∃ u : ℤ, p ^ k ∣ F u - c
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨u, w, hw⟩ := lift23 p hp c k
    obtain ⟨d, hd⟩ := hp
    refine ⟨u + w * p ^ k, w * (3 * d * u ^ 2 + w * p ^ k * (3 * d * u + d * w * p ^ k)), ?_⟩
    unfold F at hw ⊢
    rw [pow_succ]
    linear_combination hw + (3 * u ^ 2 * w * p ^ k + 3 * u * w ^ 2 * p ^ k * p ^ k +
      w ^ 3 * p ^ k * p ^ k * p ^ k) * hd

lemma cov_of_dvd36 (p : ℤ) (hp : p ∣ 36) (k : ℕ) : Cov (p ^ k) := by
  intro r
  obtain ⟨u, hu⟩ := lift23 p hp (r - F 0) k
  exact ⟨u, 0, by convert hu using 1; ring⟩

/-! ### `p ≥ 5`: the cubic `f(x) = x³ − x` -/

/-- `f(x) = x³ − x`. -/
def f (x : ℤ) : ℤ := x ^ 3 - x

lemma f_sub_dvd (s t : ℤ) : s - t ∣ f s - f t := ⟨s ^ 2 + s * t + t ^ 2 - 1, by unfold f; ring⟩

/-- **Hensel lifting** from a nonsingular root modulo `p`. -/
lemma hensel (p c x : ℤ) (hx : p ∣ f x - c) (hcop : IsCoprime p (3 * x ^ 2 - 1)) :
    ∀ j : ℕ, ∃ y : ℤ, p ^ (j + 1) ∣ f y - c ∧ IsCoprime p (3 * y ^ 2 - 1)
  | 0 => ⟨x, by simpa using hx, hcop⟩
  | j + 1 => by
    obtain ⟨y, ⟨w, hw⟩, hy⟩ := hensel p c x hx hcop j
    obtain ⟨α, β, hαβ⟩ := id hy
    set t := -w * β
    refine ⟨y + t * p ^ (j + 1), ⟨w * α + t ^ 2 * p ^ j * (3 * y + t * p ^ (j + 1)), ?_⟩, ?_⟩
    · unfold f at hw ⊢
      rw [show j + 1 + 1 = j + 2 by ring]
      linear_combination hw - p ^ (j + 1) * w * hαβ
    · have : 3 * (y + t * p ^ (j + 1)) ^ 2 - 1 = (3 * y ^ 2 - 1) + p * (p ^ j * (6 * y * t + 3 * t ^ 2 * p ^ (j + 1))) := by
        ring
      rw [this]; exact hy.add_mul_left_right _

/-! ### The finite-field count -/

section Field

variable (p : ℕ) [hp : Fact p.Prime]

lemma two_ne_zero' (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this; omega

lemma three_ne_zero' (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this; omega

/-- The conic `x² + xy + y² = 1` has at most `p + 2` points. -/
lemma conic_card_le (hp5 : 5 ≤ p) :
    #((univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = 1)) ≤ p + 2 := by
  classical
  set C := (univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = 1)
  have hsplit : C ⊆ C.filter (fun z => z.1 ≠ 1) ∪ ({((1 : ZMod p), (0 : ZMod p)), (1, -1)} : Finset _) := by
    intro z hz
    by_cases h1 : z.1 = 1
    · apply mem_union_right
      have hc := (mem_filter.mp hz).2
      rw [h1] at hc
      have : z.2 * (z.2 + 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp this with h | h
      · simp [Prod.ext_iff, h1, h]
      · have : z.2 = -1 := by linear_combination h
        simp [Prod.ext_iff, h1, this]
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h1⟩)
  have hinj : #(C.filter (fun z => z.1 ≠ 1)) ≤ #(univ : Finset (ZMod p)) := by
    apply card_le_card_of_injOn (fun z => z.2 / (z.1 - 1)) (fun _ _ => mem_univ _)
    intro z hz z' hz' heq
    simp only [coe_filter, Set.mem_ofPred_eq, C, mem_filter, mem_product, mem_univ, true_and] at hz hz'
    obtain ⟨hc, h1⟩ := hz; obtain ⟨hc', h1'⟩ := hz'
    have hne : z.1 - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hne' : z'.1 - 1 ≠ 0 := sub_ne_zero.mpr h1'
    set t := z.2 / (z.1 - 1) with ht
    have hy : z.2 = t * (z.1 - 1) := by rw [ht]; field_simp
    have hy' : z'.2 = t * (z'.1 - 1) := by
      have : z'.2 / (z'.1 - 1) = t := heq.symm
      rw [← this]; field_simp
    have k1 : (z.1 - 1) * (z.1 * (1 + t + t ^ 2) + 1 - t ^ 2) = 0 := by
      rw [hy] at hc; linear_combination hc
    have k2 : (z'.1 - 1) * (z'.1 * (1 + t + t ^ 2) + 1 - t ^ 2) = 0 := by
      rw [hy'] at hc'; linear_combination hc'
    have e1 := (mul_eq_zero.mp k1).resolve_left hne
    have e2 := (mul_eq_zero.mp k2).resolve_left hne'
    have hx : z.1 = z'.1 := by
      have : (z.1 - z'.1) * (1 + t + t ^ 2) = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exfalso
        have hA : t ^ 2 = 1 := by
          have : z.1 * (1 + t + t ^ 2) = 0 := by rw [h]; ring
          linear_combination this - e1
        exact three_ne_zero' p hp5 (by linear_combination hA - (t - 2) * (h - hA))
    exact Prod.ext hx (by rw [hy, hy', hx])
  calc #C ≤ #(C.filter (fun z => z.1 ≠ 1) ∪ ({((1 : ZMod p), (0 : ZMod p)), (1, -1)} : Finset _)) :=
        card_le_card hsplit
    _ ≤ #(C.filter (fun z => z.1 ≠ 1)) + #({((1 : ZMod p), (0 : ZMod p)), (1, -1)} : Finset _) :=
        card_union_le _ _
    _ ≤ p + 2 := by
        have : #({((1 : ZMod p), (0 : ZMod p)), (1, -1)} : Finset (ZMod p × ZMod p)) ≤ 2 := card_le_two
        rw [card_univ, ZMod.card] at hinj
        omega

/-- The cubic `x³ − x` on `ZMod p`. -/
def fz (x : ZMod p) : ZMod p := x ^ 3 - x

/-- Collisions of `fz`: at most `2p + 2`. -/
lemma coll_card_le (hp5 : 5 ≤ p) :
    #((univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => fz p z.1 = fz p z.2)) ≤ 2 * p + 2 := by
  classical
  have hsub : (univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => fz p z.1 = fz p z.2) ⊆
      (univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 = z.2) ∪
      (univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = 1) := by
    intro z hz
    have hz' := (mem_filter.mp hz).2
    simp only [fz] at hz'
    simp only [mem_filter, mem_product, mem_univ, true_and, mem_union]
    have : (z.1 - z.2) * (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 - 1) = 0 := by linear_combination hz'
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hdiag : #((univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 = z.2)) ≤ p := by
    have := card_le_card_of_injOn (fun z : ZMod p × ZMod p => z.1)
      (s := (univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 = z.2)) (t := univ)
      (fun _ _ => mem_univ _) (by
        intro z hz z' hz' h
        simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_univ, true_and] at hz hz'
        exact Prod.ext h (by rw [← hz, ← hz']; exact h))
    rwa [card_univ, ZMod.card] at this
  have := card_le_card hsub
  have := card_union_le ((univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 = z.2))
    ((univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = 1))
  have := conic_card_le p hp5
  omega

/-- **The image is more than half of `𝔽_p`.** -/
lemma two_image_gt (hp5 : 5 ≤ p) : p < 2 * #(univ.image (fz p)) := by
  classical
  set A := univ.image (fz p)
  set fib : ZMod p → ℕ := fun a => #(univ.filter (fun x => fz p x = a))
  have hsum : ∑ a ∈ A, fib a = p := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod p))) (t := A) (f := fz p)
      (fun x _ => mem_image_of_mem _ (mem_univ x))
    rw [card_univ, ZMod.card] at this; exact this.symm
  have hsq : ∑ a ∈ A, fib a ^ 2 =
      #((univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => fz p z.1 = fz p z.2)) := by
    rw [card_eq_sum_card_fiberwise (f := fun z : ZMod p × ZMod p => fz p z.1) (t := A)
      (fun z _ => mem_image_of_mem _ (mem_univ z.1))]
    refine sum_congr rfl fun a _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext z
    simp only [mem_filter, mem_product, mem_univ, true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> first | exact h1 | exact h2 | exact h1.trans h2.symm | exact h1.symm.trans h2
  have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fib)
  rw [hsum, hsq] at hcs
  have hcoll := coll_card_le p hp5
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · omega
    · exact h
  by_contra hcon
  push Not at hcon
  have h2A : 2 * #A ≤ p - 1 := by omega
  have : #A * #((univ ×ˢ univ : Finset (ZMod p × ZMod p)).filter (fun z => fz p z.1 = fz p z.2)) ≤
      #A * (2 * p + 2) := Nat.mul_le_mul_left _ hcoll
  have h3 : #A * (2 * p + 2) ≤ (p - 1) * (p + 1) := by
    have : #A * (2 * p + 2) = (2 * #A) * (p + 1) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ h2A
  have h4 : (p - 1) * (p + 1) < p ^ 2 := by
    have : 1 ≤ p := by omega
    zify [this]; nlinarith
  exact lt_irrefl _ (lt_of_le_of_lt (hcs.trans (this.trans h3)) h4)

/-- **Every residue is `f(x) + f(y)` with `x` nonsingular.** -/
lemma fp_cover (hp5 : 5 ≤ p) (c : ZMod p) :
    ∃ x y : ZMod p, x ^ 3 - x + (y ^ 3 - y) = c ∧ 3 * x ^ 2 - 1 ≠ 0 := by
  classical
  set A := univ.image (fz p)
  have hA : p < 2 * #A := two_image_gt p hp5
  set B := A.image (fun a => c - a)
  have hB : #B = #A := card_image_of_injective _ (fun a b h => by simpa using h)
  have hne : (A ∩ B).Nonempty := by
    by_contra hdis
    rw [not_nonempty_iff_eq_empty] at hdis
    have h1 := card_union_add_card_inter A B
    rw [hdis, card_empty, add_zero] at h1
    have h2 : #(A ∪ B) ≤ p := by
      have := card_le_univ (A ∪ B); rwa [ZMod.card] at this
    omega
  obtain ⟨a, haA, haB⟩ := hne.exists_mem.imp fun a ha => (mem_inter.mp ha) |> fun h => h
  obtain ⟨x0, -, hx0⟩ := mem_image.mp haA
  obtain ⟨b, hbA, hb⟩ := mem_image.mp haB
  obtain ⟨y0, -, hy0⟩ := mem_image.mp hbA
  simp only [fz] at hx0 hy0
  have hsum : x0 ^ 3 - x0 + (y0 ^ 3 - y0) = c := by rw [hx0, hy0, ← hb]; ring
  by_cases hs : 3 * x0 ^ 2 - 1 = 0
  · refine ⟨-2 * x0, y0, ?_, ?_⟩
    · rw [← hsum]; linear_combination (-3 * x0) * hs
    · intro h
      exact three_ne_zero' p hp5 (by linear_combination h - 4 * hs)
  · exact ⟨x0, y0, hsum, hs⟩

end Field

/-- **Prime powers, `p ≥ 5`.** -/
lemma cov_prime_pow (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) : Cov ((p : ℤ) ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro r
  rcases k with _ | j
  · exact ⟨0, 0, by simp⟩
  obtain ⟨x, y, hxy, hns⟩ := fp_cover p hp5 ((6 * r : ℤ) : ZMod p)
  set X : ℤ := (x.val : ℤ); set Y : ℤ := (y.val : ℤ)
  have hX : ((X : ℤ) : ZMod p) = x := by simp [X]
  have hY : ((Y : ℤ) : ZMod p) = y := by simp [Y]
  have h1 : (p : ℤ) ∣ f X - (6 * r - f Y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold f; push_cast at hxy ⊢; rw [hX, hY]; linear_combination hxy
  have h2 : IsCoprime (p : ℤ) (3 * X ^ 2 - 1) := by
    rw [hpZ.coprime_iff_not_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [hX]; exact hns
  obtain ⟨X', hX', -⟩ := hensel p (6 * r - f Y) X h1 h2 j
  -- divide by 6
  have h6 : IsCoprime (6 : ℤ) ((p : ℤ) ^ (j + 1)) := by
    apply IsCoprime.pow_right
    rw [isCoprime_comm, hpZ.coprime_iff_not_dvd]
    intro hd
    have : (p : ℤ) ≤ 6 := Int.le_of_dvd (by norm_num) hd
    have : (p : ℤ) ∣ 6 := hd
    have h23 : (p : ℤ) ∣ 2 * 3 := by simpa using hd
    rcases hpZ.dvd_or_dvd h23 with h | h
    · have := Int.le_of_dvd (by norm_num) h; omega
    · have := Int.le_of_dvd (by norm_num) h; omega
  obtain ⟨α, β, hαβ⟩ := id h6
  refine ⟨α * X', α * Y, ?_⟩
  have du : (p : ℤ) ^ (j + 1) ∣ 6 * (α * X') - X' := ⟨-β * X', by linear_combination X' * hαβ⟩
  have dv : (p : ℤ) ^ (j + 1) ∣ 6 * (α * Y) - Y := ⟨-β * Y, by linear_combination Y * hαβ⟩
  have k1 := dvd_trans du (f_sub_dvd (6 * (α * X')) X')
  have k2 := dvd_trans dv (f_sub_dvd (6 * (α * Y)) Y)
  have key : (p : ℤ) ^ (j + 1) ∣ (F (α * X') + F (α * Y) - r) * 6 := by
    have := dvd_add (dvd_add k1 k2) hX'
    convert this using 1; unfold f F; ring
  exact h6.symm.dvd_of_dvd_mul_right key

/-- **Two values of `Q(6·)` hit every residue class modulo every `m ≥ 1`.** -/
theorem two_F_cover (m : ℕ) (hm : 0 < m) (r : ℤ) :
    ∃ u v : ℤ, 0 ≤ u ∧ u < m ∧ 0 ≤ v ∧ v < m ∧ (m : ℤ) ∣ Weyl.Q (6 * u) + Weyl.Q (6 * v) - r := by
  have hcov : ∀ m : ℕ, 0 < m → Cov m := by
    intro m
    induction m using Nat.recOnPrimeCoprime with
    | zero => intro h; omega
    | prime_pow p n hp =>
      intro _
      push_cast
      by_cases h5 : 5 ≤ p
      · exact cov_prime_pow p hp h5 n
      · have : p = 2 ∨ p = 3 := by
          have := hp.two_le
          interval_cases p <;> simp_all <;> exact absurd hp (by decide)
        rcases this with rfl | rfl
        · exact cov_of_dvd36 2 ⟨18, by norm_num⟩ n
        · exact cov_of_dvd36 3 ⟨12, by norm_num⟩ n
    | coprime a b ha hb hab iha ihb =>
      intro _
      push_cast
      exact cov_mul (Nat.isCoprime_iff_coprime.mpr hab) (iha (by omega)) (ihb (by omega))
  obtain ⟨u, v, huv⟩ := hcov m hm r
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine ⟨u % m, v % m, Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm',
    Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm', ?_⟩
  rw [Q_six_mul, Q_six_mul]
  have du : (m : ℤ) ∣ u % m - u := ⟨-(u / m), by rw [Int.emod_def]; ring⟩
  have dv : (m : ℤ) ∣ v % m - v := ⟨-(v / m), by rw [Int.emod_def]; ring⟩
  have := dvd_add (dvd_add (F_dvd_of_dvd du) (F_dvd_of_dvd dv)) huv
  convert this using 1; ring

end TwoCubes
