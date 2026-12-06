import Proofs.Uniform.Rule445Odd

/-!
# `4x² + 4y² + 5z²` represents every `m ≡ 1 (mod 12)`, `m > 1`

Three squares for `N = 5m` (`N ≡ 1 mod 4`: exactly one odd coordinate `a`).
* `5 ∣ a` gives the target (`good_of_div5`).
* `R = [[1,2,2],[2,1,-2],[2,-2,1]]/3` preserves the norm and the odd coordinate.
* Mod 15 (`zmod15_base`): a vector normalised by `b ≡ 2a`, `c ≡ 0 (mod 5)` either has a one-step `R`-success
  (after signs / swap) or is trapped: `b ≡ 2a`, `c ≡ 0 (mod 15)`.
* Lifting (`lift`): with no target representation, every normalised vector has `5·3^(d+1) ∣ b − 2a, c` for all `d`,
  so `b = 2a`, `c = 0`, `m = a²` (`core_odd`, `coords_of_norep`).
* Squares: a quaternion of prime norm `p ∣ s` rotates `(1,2,0)`-type vectors to vectors with a coordinate not
  divisible by `s` (`rep445_of_mod12`).
-/

namespace Tetrahedral

open Simplex

def Rep445 (m : ℤ) : Prop := ∃ x y z : ℤ, 4 * x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2 = m

lemma zmod4_first_odd : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 1 → (a = 1 ∨ a = 3) →
    (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide

lemma zmod5_uv : ∀ u v : ZMod 5, 4 * (u ^ 2 + v ^ 2) = 0 → u - 2 * v = 0 ∨ u + 2 * v = 0 := by decide

lemma zmod_int_mod4 (x : ℤ) : (x : ZMod 4) = ((x % 4 : ℤ) : ZMod 4) := (ZMod.intCast_mod x 4).symm

lemma rep_of_uv (m z u v X Y : ℤ) (h : 25 * z ^ 2 + 4 * u ^ 2 + 4 * v ^ 2 = 5 * m) (hX : 2 * u + v = 5 * X)
    (hY : u - 2 * v = 5 * Y) : 4 * X ^ 2 + 4 * Y ^ 2 + 5 * z ^ 2 = m := by
  have h25 : 25 * (4 * X ^ 2 + 4 * Y ^ 2 + 5 * z ^ 2) = 25 * m := by
    linear_combination 5 * h - 4 * (5 * X + 2 * u + v) * hX - 4 * (5 * Y + u - 2 * v) * hY
  exact mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0) h25

lemma even_of_odd_first (m a b c : ℤ) (hm4 : m % 4 = 1) (h : a ^ 2 + b ^ 2 + c ^ 2 = 5 * m) (ha : a % 2 = 1) :
    2 ∣ b ∧ 2 ∣ c := by
  have c4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at c4
  have hm : (m : ZMod 4) = 1 := by rw [zmod_int_mod4, hm4]; rfl
  rw [hm] at c4
  have ha4 : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = 3 := by
    rw [zmod_int_mod4]; have : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases this with e | e <;> rw [e] <;> simp
  obtain ⟨hb, hc⟩ := zmod4_first_odd _ _ _ (by rw [c4]; rfl) ha4
  exact ⟨two_dvd_of_zmod4 b hb, two_dvd_of_zmod4 c hc⟩

/-- The odd coordinate divisible by 5 gives the target. -/
lemma good_of_div5 (m a b c : ℤ) (hm4 : m % 4 = 1) (h : a ^ 2 + b ^ 2 + c ^ 2 = 5 * m) (ha : a % 2 = 1)
    (h5 : 5 ∣ a) : Rep445 m := by
  obtain ⟨hb, hc⟩ := even_of_odd_first m a b c hm4 h ha
  obtain ⟨z, rfl⟩ := h5
  obtain ⟨u, rfl⟩ := hb
  obtain ⟨v, rfl⟩ := hc
  have h' : 25 * z ^ 2 + 4 * u ^ 2 + 4 * v ^ 2 = 5 * m := by linear_combination h
  have c5 := congrArg (Int.cast : ℤ → ZMod 5) h'
  push_cast at c5
  have e5 : (4 * ((u : ZMod 5) ^ 2 + (v : ZMod 5) ^ 2)) = 0 := by
    have : (5 : ZMod 5) = 0 := by decide
    linear_combination c5 - (5 * (z : ZMod 5) ^ 2 - (m : ZMod 5)) * this
  rcases zmod5_uv _ _ e5 with e | e
  · have hY : (5 : ℤ) ∣ u - 2 * v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast; exact e)
    obtain ⟨Y, hY⟩ := hY
    exact ⟨v + 2 * Y, Y, z, rep_of_uv m z u v (v + 2 * Y) Y h' (by linear_combination 2 * hY) hY⟩
  · have hY : (5 : ℤ) ∣ u - 2 * (-v) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast; linear_combination e)
    obtain ⟨Y, hY⟩ := hY
    exact ⟨-v + 2 * Y, Y, z, rep_of_uv m z u (-v) (-v + 2 * Y) Y (by linear_combination h')
      (by linear_combination 2 * hY) hY⟩

/-- One `R`-step with first output divisible by 5. -/
lemma step_good (m a B C : ℤ) (hm4 : m % 4 = 1) (h : a ^ 2 + B ^ 2 + C ^ 2 = 5 * m) (ha : a % 2 = 1)
    (h1 : 15 ∣ a + 2 * B + 2 * C) (h2 : 3 ∣ 2 * a + B - 2 * C) (h3 : 3 ∣ 2 * a - 2 * B + C) : Rep445 m := by
  obtain ⟨A1, e1⟩ : 3 ∣ a + 2 * B + 2 * C := dvd_trans ⟨5, by norm_num⟩ h1
  obtain ⟨A2, e2⟩ := h2
  obtain ⟨A3, e3⟩ := h3
  have hn : A1 ^ 2 + A2 ^ 2 + A3 ^ 2 = 5 * m := by
    have : 9 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) = 9 * (5 * m) := by
      linear_combination 9 * h - (3 * A1 + (a + 2 * B + 2 * C)) * e1 - (3 * A2 + (2 * a + B - 2 * C)) * e2
        - (3 * A3 + (2 * a - 2 * B + C)) * e3
    exact mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) this
  exact good_of_div5 m A1 A2 A3 hm4 hn (by omega) (by omega)

/-- A one-step success stated in `ZMod 15`. -/
def Succ15 (a B C : ZMod 15) : Prop := a + 2 * B + 2 * C = 0 ∧ 5 * (2 * a + B - 2 * C) = 0 ∧ 5 * (2 * a - 2 * B + C) = 0

instance (a B C : ZMod 15) : Decidable (Succ15 a B C) := by unfold Succ15; infer_instance

lemma zmod15_base : ∀ a b c : ZMod 15, a ^ 2 + b ^ 2 + c ^ 2 = 5 → 3 * (b - 2 * a) = 0 → 3 * c = 0 → 3 * a ≠ 0 →
    (b = 2 * a ∧ c = 0) ∨ Succ15 a b c ∨ Succ15 a b (-c) ∨ Succ15 a (-b) c ∨ Succ15 a (-b) (-c) ∨
      Succ15 a c b ∨ Succ15 a c (-b) ∨ Succ15 a (-c) b ∨ Succ15 a (-c) (-b) := by
  decide +kernel

lemma step_good15 (m a B C : ℤ) (hm4 : m % 4 = 1) (h : a ^ 2 + B ^ 2 + C ^ 2 = 5 * m) (ha : a % 2 = 1)
    (hs : Succ15 (a : ZMod 15) (B : ZMod 15) (C : ZMod 15)) : Rep445 m := by
  obtain ⟨s1, s2, s3⟩ := hs
  have d1 : (15 : ℤ) ∣ a + 2 * B + 2 * C := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mp (by push_cast; exact s1)
  have d2 : (15 : ℤ) ∣ 5 * (2 * a + B - 2 * C) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mp (by push_cast; exact s2)
  have d3 : (15 : ℤ) ∣ 5 * (2 * a - 2 * B + C) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mp (by push_cast; exact s3)
  exact step_good m a B C hm4 h ha d1 (by omega) (by omega)

lemma zmod15_of_int (x : ℤ) (h : (15 : ℤ) ∣ x) : (x : ZMod 15) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mpr h

/-- **Lifting.** With no target representation, normalised vectors are divisible to every order. -/
lemma lift445 (m : ℤ) (hm : m % 12 = 1) (hno : ¬ Rep445 m) : ∀ d : ℕ, ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 5 * m →
    a % 2 = 1 → 5 ∣ b - 2 * a → 5 ∣ c → (5 * 3 ^ (d + 1) : ℤ) ∣ b - 2 * a ∧ (5 * 3 ^ (d + 1) : ℤ) ∣ c := by
  have hm4 : m % 4 = 1 := by omega
  intro d
  induction d with
  | zero =>
    intro a b c h ha hb hc
    have h5a : ¬ (5 : ℤ) ∣ a := fun h5 => hno (good_of_div5 m a b c hm4 h ha h5)
    have n15 : (a : ZMod 15) ^ 2 + (b : ZMod 15) ^ 2 + (c : ZMod 15) ^ 2 = 5 := by
      have e := congrArg (Int.cast : ℤ → ZMod 15) h
      push_cast at e; rw [e]
      have : (15 : ℤ) ∣ 5 * m - 5 := by omega
      have := zmod15_of_int _ this; push_cast at this; linear_combination this
    have hb15 : 3 * ((b : ZMod 15) - 2 * a) = 0 := by
      have := zmod15_of_int (3 * (b - 2 * a)) (by omega); push_cast at this; exact this
    have hc15 : 3 * (c : ZMod 15) = 0 := by
      have := zmod15_of_int (3 * c) (by omega); push_cast at this; exact this
    have ha15 : 3 * (a : ZMod 15) ≠ 0 := by
      intro e
      have : (15 : ℤ) ∣ 3 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mp (by push_cast; exact e)
      exact h5a (by omega)
    rcases zmod15_base _ _ _ n15 hb15 hc15 ha15 with ⟨e1, e2⟩ | s | s | s | s | s | s | s | s
    · refine ⟨?_, ?_⟩
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mp (by push_cast; rw [e1]; ring)
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mp (by push_cast; exact e2)
    · exact absurd (step_good15 m a b c hm4 h ha s) hno
    · exact absurd (step_good15 m a b (-c) hm4 (by linear_combination h) ha (by push_cast; exact s)) hno
    · exact absurd (step_good15 m a (-b) c hm4 (by linear_combination h) ha (by push_cast; exact s)) hno
    · exact absurd (step_good15 m a (-b) (-c) hm4 (by linear_combination h) ha (by push_cast; exact s)) hno
    · exact absurd (step_good15 m a c b hm4 (by linear_combination h) ha (by push_cast; exact s)) hno
    · exact absurd (step_good15 m a c (-b) hm4 (by linear_combination h) ha (by push_cast; exact s)) hno
    · exact absurd (step_good15 m a (-c) b hm4 (by linear_combination h) ha (by push_cast; exact s)) hno
    · exact absurd (step_good15 m a (-c) (-b) hm4 (by linear_combination h) ha (by push_cast; exact s)) hno
  | succ d ih =>
    intro a b c h ha hb hc
    obtain ⟨he, hf⟩ := ih a b c h ha hb hc
    set L : ℤ := 5 * 3 ^ (d + 1) with hL
    have h15L : (15 : ℤ) ∣ L := ⟨3 ^ d, by rw [hL, pow_succ]; ring⟩
    obtain ⟨E, hE⟩ : (3 : ℤ) ∣ b - 2 * a := dvd_trans (dvd_trans ⟨5, by norm_num⟩ h15L) he
    obtain ⟨F, hF⟩ : (3 : ℤ) ∣ c := dvd_trans (dvd_trans ⟨5, by norm_num⟩ h15L) hf
    have h5E : (5 : ℤ) ∣ E := by
      have : (15 : ℤ) ∣ b - 2 * a := dvd_trans h15L he
      omega
    have h5F : (5 : ℤ) ∣ F := by
      have : (15 : ℤ) ∣ c := dvd_trans h15L hf
      omega
    have hb' : b = 2 * a + 3 * E := by linear_combination hE
    -- t = +1
    have hp := (ih (-a - 2 * E + 2 * F) (-(2 * a + 2 * E + F)) (-E - 2 * F)
      (by rw [hb', hF] at h; linear_combination h) (by omega) (by omega) (by omega)).2
    -- t = -1
    have hm' := (ih (-a - 2 * E - 2 * F) (-(2 * a + 2 * E - F)) (-E + 2 * F)
      (by rw [hb', hF] at h; linear_combination h) (by omega) (by omega) (by omega)).2
    have h4F : L ∣ F * 4 := by
      have := dvd_sub hm' hp; rw [show -E + 2 * F - (-E - 2 * F) = F * 4 by ring] at this; exact this
    have hcop : IsCoprime L 4 := by
      rw [hL]
      have h45 : IsCoprime (5 : ℤ) 4 := ⟨1, -1, by norm_num⟩
      have h34 : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
      exact h45.mul_left (h34.pow_left)
    have hLF : L ∣ F := hcop.dvd_of_dvd_mul_right h4F
    have hLE : L ∣ E := by
      have := dvd_add hp (dvd_mul_of_dvd_right hLF 2)
      have e : -E - 2 * F + 2 * F = -E := by ring
      rw [e] at this; exact (dvd_neg).mp this
    have e3 : (5 * 3 ^ (d + 1 + 1) : ℤ) = 3 * L := by rw [hL, pow_succ]; ring
    rw [e3]
    exact ⟨by rw [hE]; exact mul_dvd_mul_left 3 hLE, by rw [hF]; exact mul_dvd_mul_left 3 hLF⟩

lemma zero_of_lift (e : ℤ) (h : ∀ d : ℕ, (5 * 3 ^ (d + 1) : ℤ) ∣ e) : e = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h e.natAbs)
  have h1 : e.natAbs < 3 ^ e.natAbs := Nat.lt_pow_self (by norm_num)
  have h2 : 3 ^ e.natAbs ≤ 5 * 3 ^ (e.natAbs + 1) := by rw [pow_succ]; omega
  have : (5 * 3 ^ (e.natAbs + 1) : ℤ).natAbs = 5 * 3 ^ (e.natAbs + 1) := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  rw [this]; omega

lemma zmod5_norm : ∀ a b c : ZMod 5, a ≠ 0 → a ^ 2 + b ^ 2 + c ^ 2 = 0 →
    (b - 2 * a = 0 ∧ c = 0) ∨ (b + 2 * a = 0 ∧ c = 0) ∨ (c - 2 * a = 0 ∧ b = 0) ∨ (c + 2 * a = 0 ∧ b = 0) := by
  decide

/-- **Core.** No target representation forces every vector with odd first coordinate to be `(±s, ±2s, 0)`-type. -/
theorem core_odd (m : ℤ) (hm : m % 12 = 1) (hno : ¬ Rep445 m) (a b c : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 5 * m)
    (ha : a % 2 = 1) : a ^ 2 = m ∧ ((b ^ 2 = 4 * m ∧ c = 0) ∨ (c ^ 2 = 4 * m ∧ b = 0)) := by
  have hm4 : m % 4 = 1 := by omega
  have h5a : ¬ (5 : ℤ) ∣ a := fun h5 => hno (good_of_div5 m a b c hm4 h ha h5)
  have ha5 : (a : ZMod 5) ≠ 0 := fun e => h5a ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp e)
  have n5 : (a : ZMod 5) ^ 2 + (b : ZMod 5) ^ 2 + (c : ZMod 5) ^ 2 = 0 := by
    have e := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at e; rw [e, show (5 : ZMod 5) = 0 by decide, zero_mul]
  have d5 : ∀ x : ℤ, (x : ZMod 5) = 0 → (5 : ℤ) ∣ x := fun x e => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp e
  have fin : ∀ B C : ℤ, a ^ 2 + B ^ 2 + C ^ 2 = 5 * m → 5 ∣ B - 2 * a → 5 ∣ C → B = 2 * a ∧ C = 0 := by
    intro B C hB h1 h2
    have e1 := zero_of_lift _ (fun d => (lift445 m hm hno d a B C hB ha h1 h2).1)
    have e2 := zero_of_lift _ (fun d => (lift445 m hm hno d a B C hB ha h1 h2).2)
    exact ⟨by linear_combination e1, e2⟩
  rcases zmod5_norm _ _ _ ha5 n5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨hb, hc⟩ := fin b c h (d5 _ (by push_cast; exact e1)) (d5 _ e2)
    subst hb hc
    refine ⟨by nlinarith, Or.inl ⟨by nlinarith, rfl⟩⟩
  · obtain ⟨hb, hc⟩ := fin (-b) c (by linear_combination h) (d5 _ (by push_cast; linear_combination -e1)) (d5 _ e2)
    subst hc
    have : b = -(2 * a) := by linear_combination -hb
    subst this
    refine ⟨by nlinarith, Or.inl ⟨by nlinarith, rfl⟩⟩
  · obtain ⟨hb, hc⟩ := fin c b (by linear_combination h) (d5 _ (by push_cast; exact e1)) (d5 _ e2)
    subst hb hc
    refine ⟨by nlinarith, Or.inr ⟨by nlinarith, rfl⟩⟩
  · obtain ⟨hb, hc⟩ := fin (-c) b (by linear_combination h) (d5 _ (by push_cast; linear_combination -e1)) (d5 _ e2)
    subst hc
    have : c = -(2 * a) := by linear_combination -hb
    subst this
    refine ⟨by nlinarith, Or.inr ⟨by nlinarith, rfl⟩⟩

/-- **Stronger intermediate conclusion.** No target representation ⇒ every coordinate square of every
three-square vector of `5m` lies in `{0, m, 4m}`. -/
theorem coords_of_norep (m : ℤ) (hm : m % 12 = 1) (hno : ¬ Rep445 m) (x y z : ℤ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 5 * m) :
    (x ^ 2 = 0 ∨ x ^ 2 = m ∨ x ^ 2 = 4 * m) ∧ (y ^ 2 = 0 ∨ y ^ 2 = m ∨ y ^ 2 = 4 * m) ∧
      (z ^ 2 = 0 ∨ z ^ 2 = m ∨ z ^ 2 = 4 * m) := by
  have sq0 : ∀ w : ℤ, w = 0 → w ^ 2 = 0 := fun w e => by rw [e]; ring
  by_cases hx : x % 2 = 1
  · obtain ⟨h1, h2 | h2⟩ := core_odd m hm hno x y z h hx
    · exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inr h2.1), Or.inl (sq0 _ h2.2)⟩
    · exact ⟨Or.inr (Or.inl h1), Or.inl (sq0 _ h2.2), Or.inr (Or.inr h2.1)⟩
  by_cases hy : y % 2 = 1
  · obtain ⟨h1, h2 | h2⟩ := core_odd m hm hno y x z (by linear_combination h) hy
    · exact ⟨Or.inr (Or.inr h2.1), Or.inr (Or.inl h1), Or.inl (sq0 _ h2.2)⟩
    · exact ⟨Or.inl (sq0 _ h2.2), Or.inr (Or.inl h1), Or.inr (Or.inr h2.1)⟩
  by_cases hz : z % 2 = 1
  · obtain ⟨h1, h2 | h2⟩ := core_odd m hm hno z x y (by linear_combination h) hz
    · exact ⟨Or.inr (Or.inr h2.1), Or.inl (sq0 _ h2.2), Or.inr (Or.inl h1)⟩
    · exact ⟨Or.inl (sq0 _ h2.2), Or.inr (Or.inr h2.1), Or.inr (Or.inl h1)⟩
  exfalso
  obtain ⟨x', rfl⟩ : 2 ∣ x := by omega
  obtain ⟨y', rfl⟩ : 2 ∣ y := by omega
  obtain ⟨z', rfl⟩ : 2 ∣ z := by omega
  have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 5 * m := by linear_combination h
  omega

lemma dvd_of_sq_cases (s w : ℤ) (h : w ^ 2 = 0 ∨ w ^ 2 = s ^ 2 ∨ w ^ 2 = 4 * s ^ 2) : s ∣ w := by
  rcases h with h | h | h
  · rw [pow_eq_zero_iff (by norm_num)] at h; rw [h]; exact dvd_zero s
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
    · exact ⟨1, by rw [e]; ring⟩
    · exact ⟨-1, by rw [e]; ring⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show w ^ 2 = (2 * s) ^ 2 by rw [h]; ring) with e | e
    · exact ⟨2, by rw [e]; ring⟩
    · exact ⟨-2, by rw [e]; ring⟩

/-- Conjugation by the quaternion `q₀ + q₁i + q₂j + q₃k` on pure quaternions (integral numerator matrix). -/
def rot1 (q0 q1 q2 q3 v1 v2 v3 : ℤ) : ℤ :=
  (q0 ^ 2 + q1 ^ 2 - q2 ^ 2 - q3 ^ 2) * v1 + 2 * (q1 * q2 - q0 * q3) * v2 + 2 * (q1 * q3 + q0 * q2) * v3
def rot2 (q0 q1 q2 q3 v1 v2 v3 : ℤ) : ℤ :=
  2 * (q1 * q2 + q0 * q3) * v1 + (q0 ^ 2 - q1 ^ 2 + q2 ^ 2 - q3 ^ 2) * v2 + 2 * (q2 * q3 - q0 * q1) * v3
def rot3 (q0 q1 q2 q3 v1 v2 v3 : ℤ) : ℤ :=
  2 * (q1 * q3 - q0 * q2) * v1 + 2 * (q2 * q3 + q0 * q1) * v2 + (q0 ^ 2 - q1 ^ 2 - q2 ^ 2 + q3 ^ 2) * v3

/-- `MᵀM = p²I` in the form `|Mv|² = (Σqᵢ²)²|v|²`. -/
lemma rot_norm (q0 q1 q2 q3 v1 v2 v3 : ℤ) :
    rot1 q0 q1 q2 q3 v1 v2 v3 ^ 2 + rot2 q0 q1 q2 q3 v1 v2 v3 ^ 2 + rot3 q0 q1 q2 q3 v1 v2 v3 ^ 2
      = (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
  unfold rot1 rot2 rot3; ring

/-- **Theorem.** `4x² + 4y² + 5z²` represents every `m > 1` with `m ≡ 1 (mod 12)`. -/
theorem rep445_of_mod12 (m : ℕ) (h1 : 1 < m) (h12 : m % 12 = 1) :
    ∃ x y z : ℤ, 4 * x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2 = m := by
  by_contra hno'
  have hno : ¬ Rep445 (m : ℤ) := hno'
  have hmz : (m : ℤ) % 12 = 1 := by exact_mod_cast h12
  -- a three-square vector of 5m
  obtain ⟨a, b, c, habc⟩ := ThreeSquares.legendre (5 * m) (notExc_of_mod4_one _ (by omega))
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 5 * (m : ℤ) := by exact_mod_cast habc
  -- some coordinate is odd; its square is m
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ((s : ℤ)) ^ 2 = m := by
    have key : ∀ w : ℤ, w % 2 = 1 → (w ^ 2 = 0 ∨ w ^ 2 = m ∨ w ^ 2 = 4 * m) → w ^ 2 = m := by
      intro w hw hc
      rcases hc with e | e | e
      · rw [pow_eq_zero_iff (by norm_num)] at e; omega
      · exact e
      · obtain ⟨u, rfl⟩ : ∃ u, w = 2 * u + 1 := ⟨w / 2, by omega⟩
        have : 4 * u ^ 2 + 4 * u + 1 = 4 * (m : ℤ) := by linear_combination e
        omega
    obtain ⟨ca, cb, cc⟩ := coords_of_norep m hmz hno a b c hz
    by_cases ha : (a : ℤ) % 2 = 1
    · exact ⟨a, key _ ha ca⟩
    by_cases hb : (b : ℤ) % 2 = 1
    · exact ⟨b, key _ hb cb⟩
    by_cases hc : (c : ℤ) % 2 = 1
    · exact ⟨c, key _ hc cc⟩
    exfalso
    obtain ⟨x', hx'⟩ : (2 : ℤ) ∣ a := by omega
    obtain ⟨y', hy'⟩ : (2 : ℤ) ∣ b := by omega
    obtain ⟨z', hz'⟩ : (2 : ℤ) ∣ c := by omega
    rw [hx', hy', hz'] at hz
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 5 * (m : ℤ) := by linear_combination hz
    omega
  have hsm : s ^ 2 = m := by exact_mod_cast hs
  have hs1 : s ≠ 1 := by intro e; rw [e] at hsm; omega
  have hsodd : s % 2 = 1 := by
    rcases Nat.even_or_odd s with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu] at hsm; exfalso; have : (u + u) ^ 2 = 4 * u ^ 2 := by ring
      omega
    · omega
  set p := Nat.minFac s with hp
  have hpp : p.Prime := Nat.minFac_prime hs1
  have hps : p ∣ s := Nat.minFac_dvd s
  have hp2 : p ≠ 2 := by intro e; rw [e] at hps; omega
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  obtain ⟨k, hk⟩ := hps
  have hk0 : k ≠ 0 := by intro e; rw [e] at hk; simp at hk; rw [hk] at hsm; omega
  obtain ⟨q0, q1, q2, q3, hq⟩ := Nat.sum_four_squares p
  have hqz : ((q0 : ℤ) ^ 2 + (q1 : ℤ) ^ 2 + (q2 : ℤ) ^ 2 + (q3 : ℤ) ^ 2) = p := by exact_mod_cast hq
  -- every rotated (1,2,0)-type vector, rescaled by k, has all coordinates divisible by s, hence p ∣ M v
  have hrot : ∀ v1 v2 v3 : ℤ, v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 5 →
      (p : ℤ) ∣ rot1 q0 q1 q2 q3 v1 v2 v3 ∧ (p : ℤ) ∣ rot2 q0 q1 q2 q3 v1 v2 v3 ∧ (p : ℤ) ∣ rot3 q0 q1 q2 q3 v1 v2 v3 := by
    intro v1 v2 v3 hv
    have hn := rot_norm q0 q1 q2 q3 v1 v2 v3
    rw [hqz, hv] at hn
    have hw : (k * rot1 q0 q1 q2 q3 v1 v2 v3) ^ 2 + (k * rot2 q0 q1 q2 q3 v1 v2 v3) ^ 2 +
        (k * rot3 q0 q1 q2 q3 v1 v2 v3) ^ 2 = 5 * (m : ℤ) := by
      rw [← hs, show (s : ℤ) = p * k by exact_mod_cast hk]; linear_combination (k : ℤ) ^ 2 * hn
    obtain ⟨c1, c2, c3⟩ := coords_of_norep m hmz hno _ _ _ hw
    rw [← hs] at c1 c2 c3
    have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast hk0
    have hsk : (s : ℤ) = k * p := by rw [mul_comm]; exact_mod_cast hk
    have t : ∀ x : ℤ, (s : ℤ) ∣ k * x → (p : ℤ) ∣ x := by
      intro x hx; rw [hsk] at hx; exact (mul_dvd_mul_iff_left hkz).mp hx
    exact ⟨t _ (dvd_of_sq_cases _ _ c1), t _ (dvd_of_sq_cases _ _ c2), t _ (dvd_of_sq_cases _ _ c3)⟩
  -- diagonal entries vanish mod p
  have hfact : Fact p.Prime := ⟨hpp⟩
  have zp : ∀ x : ℤ, (p : ℤ) ∣ x → (x : ZMod p) = 0 := fun x hx => (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hx
  have a1 := zp _ (hrot 1 2 0 (by norm_num)).1
  have a2 := zp _ (hrot (-1) 2 0 (by norm_num)).1
  have b1 := zp _ (hrot 2 1 0 (by norm_num)).2.1
  have b2 := zp _ (hrot 2 (-1) 0 (by norm_num)).2.1
  have c1 := zp _ (hrot 0 2 1 (by norm_num)).2.2
  have c2 := zp _ (hrot 0 2 (-1) (by norm_num)).2.2
  have np : ((q0 : ℤ) : ZMod p) ^ 2 + ((q1 : ℤ) : ZMod p) ^ 2 + ((q2 : ℤ) : ZMod p) ^ 2 + ((q3 : ℤ) : ZMod p) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hqz; push_cast at this ⊢; rw [this]; exact ZMod.natCast_self p
  simp only [rot1, rot2, rot3] at a1 a2 b1 b2 c1 c2
  push_cast at a1 a2 b1 b2 c1 c2 np
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro e
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast e
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp this)
  set Q0 := (q0 : ZMod p); set Q1 := (q1 : ZMod p)
  set Q2 := (q2 : ZMod p); set Q3 := (q3 : ZMod p)
  have m11 : 2 * (Q0 ^ 2 + Q1 ^ 2 - Q2 ^ 2 - Q3 ^ 2) = 0 := by linear_combination a1 - a2
  have m22 : 2 * (Q0 ^ 2 - Q1 ^ 2 + Q2 ^ 2 - Q3 ^ 2) = 0 := by linear_combination b1 - b2
  have m33 : 2 * (Q0 ^ 2 - Q1 ^ 2 - Q2 ^ 2 + Q3 ^ 2) = 0 := by linear_combination c1 - c2
  have z0 : 2 * (2 * (2 * Q0 ^ 2)) = 0 := by linear_combination m11 + m22 + m33 + 2 * np
  have z1 : 2 * (2 * (2 * Q1 ^ 2)) = 0 := by linear_combination m11 - m22 - m33 + 2 * np
  have z2 : 2 * (2 * (2 * Q2 ^ 2)) = 0 := by linear_combination -m11 + m22 - m33 + 2 * np
  have z3 : 2 * (2 * (2 * Q3 ^ 2)) = 0 := by linear_combination -m11 - m22 + m33 + 2 * np
  have kill : ∀ X : ZMod p, 2 * (2 * (2 * X ^ 2)) = 0 → X = 0 := by
    intro X hX
    rcases mul_eq_zero.mp hX with e | e; · exact absurd e h2
    rcases mul_eq_zero.mp e with e | e; · exact absurd e h2
    rcases mul_eq_zero.mp e with e | e; · exact absurd e h2
    exact pow_eq_zero_iff (by norm_num) |>.mp e
  have dq : ∀ q : ℕ, (q : ZMod p) = 0 → p ∣ q := fun q hq' => (ZMod.natCast_eq_zero_iff q p).mp hq'
  obtain ⟨r0, hr0⟩ := dq q0 (kill _ z0)
  obtain ⟨r1, hr1⟩ := dq q1 (kill _ z1)
  obtain ⟨r2, hr2⟩ := dq q2 (kill _ z2)
  obtain ⟨r3, hr3⟩ := dq q3 (kill _ z3)
  rw [hr0, hr1, hr2, hr3] at hq
  have : p * (p * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2)) = p * 1 := by
    calc p * (p * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2))
        = (p * r0) ^ 2 + (p * r1) ^ 2 + (p * r2) ^ 2 + (p * r3) ^ 2 := by ring
      _ = p * 1 := by rw [hq, mul_one]
  have h' := Nat.eq_of_mul_eq_mul_left (by omega) this
  have : p ∣ 1 := ⟨_, h'.symm⟩
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

/-- `m = 1` is the genuine exception. -/
lemma not_rep445_one : ¬ ∃ x y z : ℤ, 4 * x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2 = 1 := by
  rintro ⟨x, y, z, h⟩
  have hz : z ^ 2 ≤ 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hz0 : z = 0 := by nlinarith [sq_nonneg z]
  subst hz0
  have : 4 * (x ^ 2 + y ^ 2) = 1 := by linear_combination h
  omega

/-- **Rule (4,4,5), class `1 mod 12`.** Centres `4H, 4H, 5H`; `3r + 13H = 253H³ + 3Hm`; `1 < m ≤ 64H²`, `m ≡ 1 (mod 12)`. -/
theorem six_rule_445_mod12 (H m r : ℕ) (hr : 3 * r + 13 * H = 253 * H ^ 3 + 3 * H * m) (hm : m ≤ 64 * H ^ 2)
    (h1 : 1 < m) (h12 : m % 12 = 1) : SumOfAtMost 3 6 r :=
  six_445_of_rep H m r hr hm (rep445_of_mod12 m h1 h12)

/-- **Regression.** The realized joint obstruction of the previous round (`i = 40`, slot `j = 7`, `H = 2^40`):
indices `k, 4H ± x, 4H ± y, 5H ± z`. -/
theorem seven_regression_445_mod12 : SumOfAtMost 3 7 169542723026031481318328689469593542317 := by
  have t0 : tet 3903782058650 = 9915290457786539896333245654467927725 := by
    have := six_mul_tet 3903782058650; norm_num at this; omega
  have t1 : tet 7684760927732 = 75637964529017718086571357206993639906 := by
    have := six_mul_tet 7684760927732; norm_num at this; omega
  have t2 : tet 1111332094476 = 228760122029910954029567946695697950 := by
    have := six_mul_tet 1111332094476; norm_num at this; omega
  have t3 : tet 4464366628186 = 14829561478217414140758383134249778445 := by
    have := six_mul_tet 4464366628186; norm_num at this; omega
  have t4 : tet 4331726394022 = 13546646614608403536302481395428950771 := by
    have := six_mul_tet 4331726394022; norm_num at this; omega
  have t5 : tet 5497558138919 = 27692249912775098689228958788548044440 := by
    have := six_mul_tet 5497558138919; norm_num at this; omega
  have t6 : tet 5497558138841 = 27692249911596396015104695343209503080 := by
    have := six_mul_tet 5497558138841; norm_num at this; omega
  have h := sumOfAtMost_tets 7 [3903782058650, 7684760927732, 1111332094476, 4464366628186, 4331726394022, 5497558138919, 5497558138841] (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t0, t1, t2, t3, t4, t5, t6] at h
  norm_num at h
  exact h

end Tetrahedral

#print axioms Tetrahedral.rep445_of_mod12
#print axioms Tetrahedral.coords_of_norep
#print axioms Tetrahedral.six_rule_445_mod12
#print axioms Tetrahedral.seven_regression_445_mod12
