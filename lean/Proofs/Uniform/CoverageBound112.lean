import Mathlib

/-! A coordinate balancing rule for 1,1,2: on even M, the natural
    box M ≤ g² can be widened to M ≤ 3g²/2. -/
namespace Tetrahedral.CoverageBound112

private theorem squares_mod4_even :
    ∀ a b c : ZMod 4, a^2+b^2+c^2=0 →
      a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 := by decide

private theorem even_three (a b c : ℕ) (h : 4 ∣ a^2+b^2+c^2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  obtain ⟨v,hv⟩ := h
  have hz : (a : ZMod 4)^2+(b : ZMod 4)^2+(c : ZMod 4)^2=0 := by
    exact_mod_cast (show ((a^2+b^2+c^2 : ℕ) : ZMod 4) = 0 by rw [hv]; push_cast; rw [show (4 : ZMod 4) = 0 by decide]; simp)
  have he := squares_mod4_even a b c hz
  simp only [ZMod.val_natCast] at he
  rcases he with ⟨ha,hb,hc⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem largest_last (M a b c : ℕ) (h : a^2+b^2+c^2 = M) :
    ∃ u v w : ℕ, u ≤ w ∧ v ≤ w ∧ u^2+v^2+w^2=M := by
  by_cases hac : a ≤ c
  · by_cases hbc : b ≤ c
    · exact ⟨a,b,c,hac,hbc,h⟩
    · exact ⟨a,c,b,by omega,by omega,by nlinarith⟩
  · by_cases hba : b ≤ a
    · exact ⟨b,c,a,hba,by omega,by nlinarith⟩
    · exact ⟨a,c,b,by omega,by omega,by nlinarith⟩

/-- All the short coordinates meet the real centre limit g, and the
    coefficient-two coordinate meets its limit 2g. -/
theorem balanced112 (M g : ℕ) (hm : 2 ∣ M) (hg : 2*M ≤ 3*g^2)
    (h : ∃ a b c : ℕ, a^2+b^2+c^2=2*M) :
    ∃ x y z : ℤ, x.natAbs ≤ g ∧ y.natAbs ≤ g ∧ z.natAbs ≤ 2*g ∧
        x^2+y^2+2*z^2=M := by
  obtain ⟨a,b,c,habc⟩ := h
  obtain ⟨u,v,w,hu,hv,hn⟩ := largest_last (2*M) a b c habc
  have h4 : 4 ∣ u^2+v^2+w^2 := by
    obtain ⟨t,ht⟩ := hm
    exact ⟨t, by rw [hn,ht]; ring⟩
  have hu2 : u^2 ≤ w^2 := Nat.pow_le_pow_left hu 2
  have hv2 : v^2 ≤ w^2 := Nat.pow_le_pow_left hv 2
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩,⟨W,hW⟩⟩ := even_three u v w h4
  have hUV : (U+V)^2 ≤ g^2 := by
    have hu2' : (u : ℤ)^2 ≤ (w : ℤ)^2 := by exact_mod_cast hu2
    have hv2' : (v : ℤ)^2 ≤ (w : ℤ)^2 := by exact_mod_cast hv2
    have eq : (u : ℤ)^2+(v : ℤ)^2+(w : ℤ)^2=2*(M : ℤ) := by exact_mod_cast hn
    have hg' : 2*(M : ℤ) ≤ 3*(g : ℤ)^2 := by exact_mod_cast hg
    have hs : ((u : ℤ)+(v : ℤ))^2 ≤ 2*((u : ℤ)^2+(v : ℤ)^2) := by
      nlinarith [sq_nonneg ((u : ℤ)-(v : ℤ))]
    have hfinal : ((u : ℤ)+(v : ℤ))^2 ≤ 4*(g : ℤ)^2 := by linarith
    rw [hU,hV] at hfinal
    push_cast at hfinal
    exact_mod_cast (show ((U : ℤ)+(V : ℤ))^2 ≤ (g : ℤ)^2 by nlinarith only [hfinal])
  have hx : U+V ≤ g := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hUV
  have hz : W ≤ 2*g := by
    have he : W^2 ≤ (2*g)^2 := by
      rw [hW] at hn
      nlinarith
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp he
  refine ⟨(U : ℤ)+V,(U : ℤ)-V,W, ?_, ?_, by simpa using hz, ?_⟩
  · simpa only [← Nat.cast_add, Int.natAbs_natCast] using hx
  · omega
  · rw [hU,hV,hW] at hn
    have he : (2*(U : ℤ))^2+(2*(V : ℤ))^2+(2*(W : ℤ))^2 = 2*(M : ℤ) := by
      exact_mod_cast hn
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination he

private theorem same_parity_mod4 :
    ∀ a b c : ZMod 4, (a^2+b^2+c^2=0 ∨ a^2+b^2+c^2=3) →
        b.val%2 = c.val%2 := by decide

private theorem sorted_three (M a b c : ℕ) (h : a^2+b^2+c^2=M) :
    ∃ x u v : ℕ, x ≤ u ∧ u ≤ v ∧ x^2+u^2+v^2=M := by
  obtain ⟨u,v,w,hu,hv,he⟩ := largest_last M a b c h
  rcases Nat.le_total u v with h | h
  · exact ⟨u,v,w,h,hv,he⟩
  · exact ⟨v,u,w,h,hu,by nlinarith⟩

private theorem parity_last (M x u v : ℕ) (hm : M %4=0 ∨ M%4=3)
    (h : x^2+u^2+v^2=M) : u%2=v%2 := by
  have he : (x : ZMod 4)^2+(u : ZMod 4)^2+(v : ZMod 4)^2 = M := by
    have hh := congrArg (fun n : ℕ => (n : ZMod 4)) h
    push_cast at hh
    exact hh
  have hM : ((M : ℕ) : ZMod 4) = (M%4 : ℕ) := by
    conv_lhs => rw [← Nat.mod_add_div M 4]
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide]
    simp
  have hz : (x : ZMod 4)^2+(u : ZMod 4)^2+(v : ZMod 4)^2 = 0 ∨
      (x : ZMod 4)^2+(u : ZMod 4)^2+(v : ZMod 4)^2 = 3 := by
    rw [he,hM]
    rcases hm with hm|hm
    · left; simp [hm]
    · right; simp [hm]
  have hp := same_parity_mod4 x u v hz
  simp only [ZMod.val_natCast] at hp
  omega

/-- For residues zero or three modulo four, all the underlying three-square
coordinates have the same parity. Put the smallest in the weight-one slot. -/
theorem balanced122_mod4 (M g : ℕ) (hm : M%4=0 ∨ M%4=3) (hg : M ≤ 3*g^2)
    (h : ∃ a b c : ℕ, a^2+b^2+c^2=M) :
    ∃ x y z : ℤ, x.natAbs ≤ g ∧ y.natAbs ≤ 2*g ∧ z.natAbs ≤ 2*g ∧
        x^2+2*y^2+2*z^2=M := by
  obtain ⟨a,b,c,he⟩ := h
  obtain ⟨x,u,v,hxu,huv,hn⟩ := sorted_three M a b c he
  have hp := parity_last M x u v hm hn
  obtain ⟨y,hy⟩ : (2:ℤ) ∣ (u : ℤ)+v := by omega
  obtain ⟨z,hz⟩ : (2:ℤ) ∣ (u : ℤ)-v := by omega
  have hn' : (x : ℤ)^2+(u : ℤ)^2+(v : ℤ)^2 = M := by exact_mod_cast hn
  have norm : (x : ℤ)^2+2*y^2+2*z^2=M := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    nlinarith only [hn', congrArg (fun t : ℤ => t^2) hy, congrArg (fun t : ℤ => t^2) hz]
  have hb (t : ℤ) (ht : 2*t^2 ≤ M) : t.natAbs ≤ 2*g := by
    have hg' : (M : ℤ) ≤ 3*(g : ℤ)^2 := by exact_mod_cast hg
    have hs : ((t.natAbs : ℤ))^2 = t^2 := by rw [Int.natCast_natAbs,sq_abs]
    have hh : t.natAbs^2 ≤ (2*g)^2 := by
      exact_mod_cast (show ((t.natAbs : ℤ))^2 ≤ (2*(g : ℤ))^2 by linarith)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
  have hx : x ≤ g := by
    have hx2 := Nat.pow_le_pow_left hxu 2
    have hv2 := Nat.pow_le_pow_left (hxu.trans huv) 2
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  exact ⟨x,y,z,by simpa using hx,hb y (by nlinarith [sq_nonneg (x:ℤ),sq_nonneg z]),
    hb z (by nlinarith [sq_nonneg (x:ℤ),sq_nonneg y]),norm⟩

/-- For M divisible by four, putting the largest ordinary coordinate in
    the weight-four slot gives the cap 2g². -/
theorem balanced114_mod4 (M g : ℕ) (hm : 4 ∣ M) (hg : M ≤ 2*g^2)
    (h : ∃ a b c : ℕ, a^2+b^2+c^2=M) :
    ∃ x y z : ℤ, x.natAbs ≤ g ∧ y.natAbs ≤ g ∧ z.natAbs ≤ 4*g ∧
      x^2+y^2+4*z^2=M := by
  obtain ⟨a,b,c,he⟩ := h
  obtain ⟨x,y,w,hxy,hyw,hn⟩ := sorted_three M a b c he
  have hw4 : 4 ∣ x^2+y^2+w^2 := hn.symm ▸ hm
  obtain ⟨_,_,⟨z,hz⟩⟩ := even_three x y w hw4
  have hY : y ≤ g := by
    have h2 := Nat.pow_le_pow_left hyw 2
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  rw [hz] at hn
  have hZ : z ≤ 4*g :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  refine ⟨x,y,z,by simpa using hxy.trans hY,by simpa using hY,by simpa using hZ,?_⟩
  have he' : (x : ℤ)^2+(y : ℤ)^2+(2*(z : ℤ))^2=M := by exact_mod_cast hn
  linear_combination he'

/-- For M divisible by four, putting the two largest ordinary coordinates
    in the weight-four slots gives the cap 3g². -/
theorem balanced144_mod4 (M g : ℕ) (hm : 4 ∣ M) (hg : M ≤ 3*g^2)
    (h : ∃ a b c : ℕ, a^2+b^2+c^2=M) :
    ∃ x y z : ℤ, x.natAbs ≤ g ∧ y.natAbs ≤ 4*g ∧ z.natAbs ≤ 4*g ∧
      x^2+4*y^2+4*z^2=M := by
  obtain ⟨a,b,c,he⟩ := h
  obtain ⟨x,u,v,hxu,huv,hn⟩ := sorted_three M a b c he
  have hw4 : 4 ∣ x^2+u^2+v^2 := hn.symm ▸ hm
  obtain ⟨_,⟨y,hy⟩,⟨z,hz⟩⟩ := even_three x u v hw4
  have hX : x ≤ g := by
    have h1 := Nat.pow_le_pow_left hxu 2
    have h2 := Nat.pow_le_pow_left (hxu.trans huv) 2
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  rw [hy,hz] at hn
  have hY : y ≤ 4*g :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have hZ : z ≤ 4*g :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  refine ⟨x,y,z,by simpa using hX,by simpa using hY,by simpa using hZ,?_⟩
  have he' : (x : ℤ)^2+(2*(y : ℤ))^2+(2*(z : ℤ))^2=M := by exact_mod_cast hn
  linear_combination he'

#print axioms balanced122_mod4
#print axioms balanced114_mod4
#print axioms balanced144_mod4
#print axioms balanced112
end Tetrahedral.CoverageBound112
