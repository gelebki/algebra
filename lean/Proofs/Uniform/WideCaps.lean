import Mathlib

/-!
# Widened box caps for the coverage certifier (Lean catch-up)

The C++ certifier (`turbo.cpp`, `progression_sweep.cpp`) uses, besides the standard cap `M ≤ g²` for rows
`(1,1,1)`, `(1,2,2)`, `(1,1,4)`, `(1,4,4)`, a widened cap `5M ≤ 6g²` when `M ≢ 1 (mod 3)`. This file proves that
widened cap. The proof is a reflection with denominator 3, which preserves the norm and the parity of every
coordinate.

* `sign_choice`: if `a² + b² + c² ≢ 1 (mod 3)`, there are signs `ε, δ = ±1` with `3 ∣ a + εb + δc`.
* `reflect_core`: `X² + Y² + Z² = M`, `5M ≤ 6g²`, `M ≢ 1 (mod 3)` and `g < X` give a representation with all
  coordinates in `[-g, g]` and the same parities.
* `cap111`: the same from any representation.
* `cap122`, `cap114`, `cap144`: the row witnesses `M = x² + b y² + c z²` with `|x| ≤ g`, `|y| ≤ b g`, `|z| ≤ c g`.
  For `(1,1,4)` the input representation has an even coordinate; for `(1,4,4)` it has two.
-/

namespace Tetrahedral.WideCaps

theorem sign_choice (a b c : ℤ) (h : (a^2 + b^2 + c^2) % 3 ≠ 1) :
    ∃ ε δ : ℤ, (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧ 3 ∣ a + ε*b + δ*c := by
  have key : ∀ x y z : ZMod 3, x^2 + y^2 + z^2 ≠ 1 →
      (x + y + z = 0 ∨ x - y + z = 0 ∨ x + y - z = 0 ∨ x - y - z = 0) := by decide
  have hz : ((a : ZMod 3))^2 + (b : ZMod 3)^2 + (c : ZMod 3)^2 ≠ 1 := by
    intro h1
    apply h
    have : ((a^2 + b^2 + c^2 : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by push_cast; exact h1
    have := (ZMod.intCast_eq_intCast_iff' _ _ 3).mp this
    omega
  rcases key _ _ _ hz with e | e | e | e
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; linear_combination e)⟩
  · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; linear_combination e)⟩
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; linear_combination e)⟩
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; linear_combination e)⟩

/-- `|t| ≤ s` from `t² ≤ s²` and `0 ≤ s`. -/
private lemma abs_le_of_sq (t s : ℤ) (hs : 0 ≤ s) (h : t^2 ≤ s^2) : |t| ≤ s := by
  have := sq_le_sq'  (show -s ≤ s by linarith) (le_refl s)
  exact abs_le_of_sq_le_sq' h hs |> fun ⟨h1, h2⟩ => abs_le.mpr ⟨h1, h2⟩

theorem reflect_core (g X Y Z : ℤ) (hgX : g < X) (hg : 0 ≤ g)
    (hM : 5*(X^2 + Y^2 + Z^2) ≤ 6*g^2) (h3 : (X^2 + Y^2 + Z^2) % 3 ≠ 1) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ g ∧ |z| ≤ g ∧
      2 ∣ x - X ∧ 2 ∣ y - Y ∧ 2 ∣ z - Z := by
  obtain ⟨ε, δ, hε, hδ, ⟨q, hq⟩⟩ := sign_choice X Y Z h3
  have hε2 : ε^2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hδ2 : δ^2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  refine ⟨X - 2*q, Y - 2*ε*q, Z - 2*δ*q, ?_, ?_, ?_, ?_, ⟨-q, by ring⟩, ⟨-(ε*q), by ring⟩, ⟨-(δ*q), by ring⟩⟩
  · -- norm: −4q(X + εY + δZ) + 4q²(1 + ε² + δ²) = −12q² + 12q²
    linear_combination (-4*q) * hq + (4*q^2) * hε2 + (4*q^2) * hδ2
  -- abbreviations y = εY, z = δZ: y² = Y², z² = Z²
  all_goals
    set y := ε*Y with hy
    set z := δ*Z with hz
  · have hyy : y^2 = Y^2 := by rw [hy]; linear_combination Y^2 * hε2
    have hzz : z^2 = Z^2 := by rw [hz]; linear_combination Z^2 * hδ2
    -- 3(X − 2q) = X − 2(y + z)
    have e : 3*(X - 2*q) = X - 2*(y+z) := by linear_combination 2*hq
    have w2 : 4*(y+z)^2 ≤ (3*g - X)^2 := by nlinarith [sq_nonneg (y - z), sq_nonneg (X - g)]
    have h3g : 0 ≤ 3*g - X := by nlinarith
    have hw : |2*(y+z)| ≤ 3*g - X := abs_le_of_sq _ _ h3g (by nlinarith)
    have : |3*(X - 2*q)| ≤ 3*g := by
      rw [e]; calc |X - 2*(y+z)| ≤ |X| + |2*(y+z)| := abs_sub _ _
        _ ≤ 3*g := by rw [abs_of_pos (by linarith)]; linarith
    rw [abs_mul] at this; norm_num at this; linarith
  · have hyy : y^2 = Y^2 := by rw [hy]; linear_combination Y^2 * hε2
    have hzz : z^2 = Z^2 := by rw [hz]; linear_combination Z^2 * hδ2
    -- ε·3(Y − 2εq) = y − 2X − 2z
    have e : ε*(3*(Y - 2*ε*q)) = y - 2*X - 2*z := by linear_combination 2*hq - 3*hy - 6*q*hε2
    have h1 : 2*z - y ≤ 3*g - 2*X := by
      have h0 : 0 ≤ 3*g - 2*X := by nlinarith
      have : (2*z - y)^2 ≤ (3*g - 2*X)^2 := by nlinarith [sq_nonneg (2*y + z), sq_nonneg (X - g), sq_nonneg (3*X - g)]
      exact (abs_le.mp (abs_le_of_sq _ _ h0 this)).2
    have h2 : y - 2*z ≤ g := by
      have : (y - 2*z)^2 ≤ g^2 := by nlinarith [sq_nonneg (2*y + z)]
      exact (abs_le.mp (abs_le_of_sq _ _ hg this)).2
    have : |ε*(3*(Y - 2*ε*q))| ≤ 3*g := by rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [abs_mul, hεa, abs_mul] at this; norm_num at this; linarith
  · have hyy : y^2 = Y^2 := by rw [hy]; linear_combination Y^2 * hε2
    have hzz : z^2 = Z^2 := by rw [hz]; linear_combination Z^2 * hδ2
    have e : δ*(3*(Z - 2*δ*q)) = z - 2*X - 2*y := by linear_combination 2*hq - 3*hz - 6*q*hδ2
    have h1 : 2*y - z ≤ 3*g - 2*X := by
      have h0 : 0 ≤ 3*g - 2*X := by nlinarith
      have : (2*y - z)^2 ≤ (3*g - 2*X)^2 := by nlinarith [sq_nonneg (2*z + y), sq_nonneg (X - g), sq_nonneg (3*X - g)]
      exact (abs_le.mp (abs_le_of_sq _ _ h0 this)).2
    have h2 : z - 2*y ≤ g := by
      have : (z - 2*y)^2 ≤ g^2 := by nlinarith [sq_nonneg (2*z + y)]
      exact (abs_le.mp (abs_le_of_sq _ _ hg this)).2
    have : |δ*(3*(Z - 2*δ*q))| ≤ 3*g := by rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hδa : |δ| = 1 := by rcases hδ with rfl | rfl <;> norm_num
    rw [abs_mul, hδa, abs_mul] at this; norm_num at this; linarith

/-- `reflect_core` for an oversize coordinate of either sign. -/
theorem reflect_abs (g X Y Z : ℤ) (hgX : g < |X|) (hg : 0 ≤ g)
    (hM : 5*(X^2 + Y^2 + Z^2) ≤ 6*g^2) (h3 : (X^2 + Y^2 + Z^2) % 3 ≠ 1) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ g ∧ |z| ≤ g ∧
      2 ∣ x - X ∧ 2 ∣ y - Y ∧ 2 ∣ z - Z := by
  rcases le_or_gt 0 X with hX | hX
  · rw [abs_of_nonneg hX] at hgX; exact reflect_core g X Y Z hgX hg hM h3
  · rw [abs_of_neg hX] at hgX
    have e : (-X)^2 + Y^2 + Z^2 = X^2 + Y^2 + Z^2 := by ring
    obtain ⟨x,y,z,hn,hx,hy,hz,px,py,pz⟩ := reflect_core g (-X) Y Z hgX hg (by rw [e]; exact hM) (by rw [e]; exact h3)
    refine ⟨-x, y, z, by rw [← e, ← hn]; ring, by rwa [abs_neg], hy, hz, ?_, py, pz⟩
    obtain ⟨t, ht⟩ := px; exact ⟨-t, by linarith⟩

/-- **Widened cap for `(1,1,1)`.** -/
theorem cap111 (g X Y Z : ℤ) (hg : 0 ≤ g)
    (hM : 5*(X^2 + Y^2 + Z^2) ≤ 6*g^2) (h3 : (X^2 + Y^2 + Z^2) % 3 ≠ 1) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ g ∧ |z| ≤ g ∧
      2 ∣ x - X ∧ 2 ∣ y - Y ∧ 2 ∣ z - Z := by
  by_cases hX : g < |X|
  · exact reflect_abs g X Y Z hX hg hM h3
  by_cases hY : g < |Y|
  · have e : Y^2 + X^2 + Z^2 = X^2 + Y^2 + Z^2 := by ring
    obtain ⟨y,x,z,hn,hy,hx,hz,py,px,pz⟩ :=
      reflect_abs g Y X Z hY hg (by rw [e]; exact hM) (by rw [e]; exact h3)
    exact ⟨x, y, z, by rw [← e, ← hn]; ring, hx, hy, hz, px, py, pz⟩
  by_cases hZ : g < |Z|
  · have e : Z^2 + X^2 + Y^2 = X^2 + Y^2 + Z^2 := by ring
    obtain ⟨z,x,y,hn,hz,hx,hy,pz,px,py⟩ :=
      reflect_abs g Z X Y hZ hg (by rw [e]; exact hM) (by rw [e]; exact h3)
    exact ⟨x, y, z, by rw [← e, ← hn]; ring, hx, hy, hz, px, py, pz⟩
  exact ⟨X, Y, Z, rfl, not_lt.mp hX, not_lt.mp hY, not_lt.mp hZ, by simp, by simp, by simp⟩

/-- **Widened cap for `(1,2,2)`:** `M = x² + 2y² + 2z²` with `|x| ≤ g`, `|y|, |z| ≤ 2g`. -/
theorem cap122 (g X Y Z : ℤ) (hg : 0 ≤ g)
    (hM : 5*(X^2 + Y^2 + Z^2) ≤ 6*g^2) (h3 : (X^2 + Y^2 + Z^2) % 3 ≠ 1) :
    ∃ x y z : ℤ, x^2 + 2*y^2 + 2*z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ 2*g ∧ |z| ≤ 2*g := by
  obtain ⟨a,b,c,hn,ha,hb,hc,-,-,-⟩ := cap111 g X Y Z hg hM h3
  rw [abs_le] at ha hb hc
  -- two of a, b, c have the same parity
  have pair : ∀ u v w : ℤ, 2 ∣ u - v → u^2 + v^2 + w^2 = X^2 + Y^2 + Z^2 →
      -g ≤ u ∧ u ≤ g → -g ≤ v ∧ v ≤ g → -g ≤ w ∧ w ≤ g →
      ∃ x y z : ℤ, x^2 + 2*y^2 + 2*z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ 2*g ∧ |z| ≤ 2*g := by
    intro u v w ⟨t, ht⟩ hs hu hv hw
    refine ⟨w, v + t, t, ?_, abs_le.mpr hw, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
    rw [← hs]; have : u = v + 2*t := by linarith
    subst this; ring
  rcases Int.emod_two_eq_zero_or_one a with pa | pa <;>
  rcases Int.emod_two_eq_zero_or_one b with pb | pb <;>
  rcases Int.emod_two_eq_zero_or_one c with pc | pc
  all_goals first
    | exact pair a b c (by omega) hn ha hb hc
    | exact pair a c b (by omega) (by rw [← hn]; ring) ha hc hb
    | exact pair b c a (by omega) (by rw [← hn]; ring) hb hc ha

/-- **Widened cap for `(1,1,4)`** (`M ≢ 3 mod 8`: every representation has an even coordinate). -/
theorem cap114 (g X Y Z : ℤ) (hg : 0 ≤ g)
    (hM : 5*(X^2 + Y^2 + Z^2) ≤ 6*g^2) (h3 : (X^2 + Y^2 + Z^2) % 3 ≠ 1)
    (h8 : (X^2 + Y^2 + Z^2) % 8 ≠ 3) :
    ∃ x y z : ℤ, x^2 + y^2 + 4*z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ g ∧ |z| ≤ 4*g := by
  -- some coordinate is even; move it to the last slot
  have ev : ∀ U V W : ℤ, 2 ∣ W → U^2 + V^2 + W^2 = X^2 + Y^2 + Z^2 →
      ∃ x y z : ℤ, x^2 + y^2 + 4*z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ g ∧ |z| ≤ 4*g := by
    intro U V W hW hs
    obtain ⟨a,b,c,hn,ha,hb,hc,-,-,pc⟩ := cap111 g U V W hg (by rw [hs]; exact hM) (by rw [hs]; exact h3)
    obtain ⟨t, ht⟩ : 2 ∣ c := by have := dvd_add pc hW; simpa using this
    refine ⟨a, b, t, by rw [← hs, ← hn, ht]; ring, ha, hb, ?_⟩
    have := abs_le.mp hc; exact abs_le.mpr ⟨by omega, by omega⟩
  rcases Int.emod_two_eq_zero_or_one Z with pz | pz
  · exact ev X Y Z (Int.dvd_of_emod_eq_zero pz) rfl
  rcases Int.emod_two_eq_zero_or_one Y with py | py
  · exact ev X Z Y (Int.dvd_of_emod_eq_zero py) (by ring)
  rcases Int.emod_two_eq_zero_or_one X with px | px
  · exact ev Y Z X (Int.dvd_of_emod_eq_zero px) (by ring)
  exfalso; apply h8
  have h1 : X % 8 = 1 ∨ X % 8 = 3 ∨ X % 8 = 5 ∨ X % 8 = 7 := by omega
  have h2 : Y % 8 = 1 ∨ Y % 8 = 3 ∨ Y % 8 = 5 ∨ Y % 8 = 7 := by omega
  have h3' : Z % 8 = 1 ∨ Z % 8 = 3 ∨ Z % 8 = 5 ∨ Z % 8 = 7 := by omega
  have sq : ∀ u : ℤ, (u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7) → u^2 % 8 = 1 := by
    intro u hu; rcases hu with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have := sq X h1; have := sq Y h2; have := sq Z h3'
  omega

/-- **Widened cap for `(1,4,4)`** (`M ≡ 0, 1 mod 4`: every representation has two even coordinates). -/
theorem cap144 (g X Y Z : ℤ) (hg : 0 ≤ g)
    (hM : 5*(X^2 + Y^2 + Z^2) ≤ 6*g^2) (h3 : (X^2 + Y^2 + Z^2) % 3 ≠ 1)
    (h4 : (X^2 + Y^2 + Z^2) % 4 = 0 ∨ (X^2 + Y^2 + Z^2) % 4 = 1) :
    ∃ x y z : ℤ, x^2 + 4*y^2 + 4*z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ 4*g ∧ |z| ≤ 4*g := by
  have ev : ∀ U V W : ℤ, 2 ∣ V → 2 ∣ W → U^2 + V^2 + W^2 = X^2 + Y^2 + Z^2 →
      ∃ x y z : ℤ, x^2 + 4*y^2 + 4*z^2 = X^2 + Y^2 + Z^2 ∧ |x| ≤ g ∧ |y| ≤ 4*g ∧ |z| ≤ 4*g := by
    intro U V W hV hW hs
    obtain ⟨a,b,c,hn,ha,hb,hc,-,pb,pc⟩ := cap111 g U V W hg (by rw [hs]; exact hM) (by rw [hs]; exact h3)
    obtain ⟨t, ht⟩ : 2 ∣ b := by have := dvd_add pb hV; simpa using this
    obtain ⟨u, hu⟩ : 2 ∣ c := by have := dvd_add pc hW; simpa using this
    refine ⟨a, t, u, by rw [← hs, ← hn, ht, hu]; ring, ha, ?_, ?_⟩
    · have := abs_le.mp hb; exact abs_le.mpr ⟨by omega, by omega⟩
    · have := abs_le.mp hc; exact abs_le.mpr ⟨by omega, by omega⟩
  have sq : ∀ u : ℤ, u % 2 = 1 → u^2 % 4 = 1 := by
    intro u hu; have : u % 4 = 1 ∨ u % 4 = 3 := by omega
    rcases this with h | h <;> simp [pow_two, Int.mul_emod, h]
  have sq0 : ∀ u : ℤ, u % 2 = 0 → u^2 % 4 = 0 := by
    intro u hu; have : u % 4 = 0 ∨ u % 4 = 2 := by omega
    rcases this with h | h <;> simp [pow_two, Int.mul_emod, h]
  rcases Int.emod_two_eq_zero_or_one X with px | px <;>
  rcases Int.emod_two_eq_zero_or_one Y with py | py <;>
  rcases Int.emod_two_eq_zero_or_one Z with pz | pz
  · exact ev X Y Z (Int.dvd_of_emod_eq_zero py) (Int.dvd_of_emod_eq_zero pz) rfl
  · exact ev Z X Y (Int.dvd_of_emod_eq_zero px) (Int.dvd_of_emod_eq_zero py) (by ring)
  · exact ev Y X Z (Int.dvd_of_emod_eq_zero px) (Int.dvd_of_emod_eq_zero pz) (by ring)
  · exfalso; have := sq0 X px; have := sq Y py; have := sq Z pz; omega
  · exact ev X Y Z (Int.dvd_of_emod_eq_zero py) (Int.dvd_of_emod_eq_zero pz) rfl
  · exfalso; have := sq X px; have := sq0 Y py; have := sq Z pz; omega
  · exfalso; have := sq X px; have := sq Y py; have := sq0 Z pz; omega
  · exfalso; have := sq X px; have := sq Y py; have := sq Z pz; omega

end Tetrahedral.WideCaps
