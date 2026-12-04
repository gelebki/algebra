import Proofs.SimplexCore
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Block certificates for sums of tetrahedral numbers

A **certificate** `Cert s L M` says: every set bit `i` of the mask `M` gives a representation of
`L + i` as a sum of at most `s` tetrahedral numbers. Only soundness is tracked: masks may be
incomplete.

Operations preserving certificates (all generic, no large literals):
* `pairMask L ps` — level 2, from explicit index pairs `(x, y)` (value `tv x + tv y`);
* `win M₀ M₁ d` — a window at offset `d` of two consecutive aligned blocks (straddling handled
  by concatenation `M₀ ||| M₁ <<< W`, zero padding by truncation);
* shifting the base up by a tetrahedral number `tv j` raises the level by one;
* `liftMask par ts` — OR of shifted windows of parent blocks, checked by `liftOK`.
-/

namespace Tetrahedral

open Simplex

/-- Block width. -/
abbrev BW : ℕ := 65536

/-- `tv j = C(j, 3)` in closed form (kernel-friendly). -/
def tv (j : ℕ) : ℕ := j * (j - 1) * (j - 2) / 6

lemma tv_eq (j : ℕ) : tv j = j.choose 3 := by
  rw [tv, Nat.choose_eq_descFactorial_div_factorial]
  congr 1
  rcases j with _ | _ | _ | j <;> simp [Nat.descFactorial] <;> ring

lemma SumOfAtMost.add'' {k r s m n : ℕ} (h₁ : SumOfAtMost k r m) (h₂ : SumOfAtMost k s n) :
    SumOfAtMost k (r + s) (m + n) := by
  obtain ⟨l₁, hl₁, e₁, s₁⟩ := h₁
  obtain ⟨l₂, hl₂, e₂, s₂⟩ := h₂
  refine ⟨l₁ ++ l₂, by simp; omega, ?_, by simp [s₁, s₂]⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact e₁ v hv
  · exact e₂ v hv

lemma SumOfAtMost.mono' {k r s n : ℕ} (h : SumOfAtMost k r n) (hrs : r ≤ s) : SumOfAtMost k s n := by
  obtain ⟨l, hl, e, hs⟩ := h
  exact ⟨l, by omega, e, hs⟩

lemma one_tet' (j : ℕ) (hj : 3 ≤ j) : SumOfAtMost 3 1 (j.choose 3) :=
  ⟨[j.choose 3], by simp, by intro v hv; simp at hv; subst hv; exact ⟨j, hj, rfl⟩, by simp⟩

lemma tv_one (j : ℕ) : SumOfAtMost 3 1 (tv j) := by
  rcases Nat.lt_or_ge j 3 with h | h
  · have : tv j = 0 := by rw [tv_eq]; exact Nat.choose_eq_zero_of_lt h
    rw [this]; exact ⟨[], by simp, by simp, by simp⟩
  · rw [tv_eq]; exact one_tet' j h

/-- The certificate predicate. -/
def Cert (s L M : ℕ) : Prop := ∀ i, M.testBit i = true → SumOfAtMost 3 s (L + i)

lemma cert_zero (s L : ℕ) : Cert s L 0 := by intro i h; simp at h

lemma cert_or {s L M₁ M₂ : ℕ} (h₁ : Cert s L M₁) (h₂ : Cert s L M₂) : Cert s L (M₁ ||| M₂) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact h₁ i h
  · exact h₂ i h

lemma cert_mono {s s' L M : ℕ} (h : Cert s L M) (hs : s ≤ s') : Cert s' L M :=
  fun i hi => SumOfAtMost.mono' (h i hi) hs

lemma cert_shift {s X M : ℕ} (h : Cert s X M) (j : ℕ) : Cert (s + 1) (X + tv j) M := by
  intro i hi
  have := SumOfAtMost.add'' (tv_one j) (h i hi)
  rw [show tv j + (X + i) = X + tv j + i by ring, add_comm 1 s] at this
  exact this

/-- Window of two consecutive blocks at offset `d`, truncated to `BW` bits. -/
def win (M₀ M₁ d : ℕ) : ℕ := ((M₀ ||| (M₁ <<< BW)) >>> d) &&& (2 ^ BW - 1)

lemma cert_win {s L M₀ M₁ : ℕ} (h₀ : Cert s L M₀) (h₁ : Cert s (L + BW) M₁) (d : ℕ) :
    Cert s (L + d) (win M₀ M₁ d) := by
  intro i hi
  simp only [win, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hi1, -⟩ := hi
  rcases hi1 with h | ⟨hle, h⟩
  · have := h₀ (d + i) h; rwa [← add_assoc] at this
  · have := h₁ (d + i - BW) h
    rwa [show L + BW + (d + i - BW) = L + d + i by omega] at this

/-! ### Level two from explicit pairs -/

def pv (p : ℕ × ℕ) : ℕ := tv p.1 + tv p.2

def pairStep (L : ℕ) (acc : ℕ) (p : ℕ × ℕ) : ℕ :=
  if L ≤ pv p then acc ||| (1 <<< (pv p - L)) else acc

def pairMask (L : ℕ) (ps : List (ℕ × ℕ)) : ℕ := ps.foldl (pairStep L) 0

lemma pv_two (p : ℕ × ℕ) : SumOfAtMost 3 2 (pv p) := SumOfAtMost.add'' (tv_one p.1) (tv_one p.2)

lemma cert_pairMask (L : ℕ) (ps : List (ℕ × ℕ)) : Cert 2 L (pairMask L ps) := by
  unfold pairMask
  suffices ∀ acc, Cert 2 L acc → Cert 2 L (ps.foldl (pairStep L) acc) from this 0 (cert_zero _ _)
  induction ps with
  | nil => intro acc h; exact h
  | cons p ps ih =>
    intro acc h
    apply ih
    unfold pairStep
    split_ifs with hp
    · apply cert_or h
      intro i hi
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
      obtain ⟨h1, h2⟩ := hi
      have hi0 : i = pv p - L := by
        have := (Nat.testBit_one_eq_true_iff_self_eq_zero).mp h2
        omega
      rw [show L + i = pv p by omega]; exact pv_two p
    · exact h

/-! ### Lifting: OR of shifted parent windows -/

/-- A term `(j, k, d)`: window at offset `d` of parent blocks `k, k + 1`, shifted up by `tv j`. -/
def liftStep (par : ℕ → ℕ) (acc : ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  acc ||| win (par t.2.1) (par (t.2.1 + 1)) t.2.2

def liftMask (par : ℕ → ℕ) (ts : List (ℕ × ℕ × ℕ)) : ℕ := ts.foldl (liftStep par) 0

/-- Every term lands at `base`. -/
def liftOK (base : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  ts.all (fun t => t.2.1 * BW + t.2.2 + tv t.1 == base)

lemma cert_lift (s : ℕ) (par : ℕ → ℕ) (hpar : ∀ k, Cert s (k * BW) (par k)) (base : ℕ)
    (ts : List (ℕ × ℕ × ℕ)) (h : liftOK base ts = true) : Cert (s + 1) base (liftMask par ts) := by
  unfold liftMask
  suffices ∀ acc, Cert (s + 1) base acc → Cert (s + 1) base (ts.foldl (liftStep par) acc) from
    this 0 (cert_zero _ _)
  induction ts with
  | nil => intro acc hacc; exact hacc
  | cons t ts ih =>
    intro acc hacc
    simp only [liftOK, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    apply ih h.2
    apply cert_or hacc
    have h1 : Cert s (t.2.1 * BW + BW) (par (t.2.1 + 1)) := by
      have := hpar (t.2.1 + 1); rwa [show (t.2.1 + 1) * BW = t.2.1 * BW + BW by ring] at this
    have hw := cert_win (hpar t.2.1) h1 t.2.2
    have := cert_shift hw t.1
    rwa [h.1] at this

/-! ### Reading off a full block -/

lemma cover_of_full {s L M : ℕ} (h : Cert s L M) (hf : M &&& (2 ^ BW - 1) = 2 ^ BW - 1) (n : ℕ)
    (h1 : L ≤ n) (h2 : n < L + BW) : SumOfAtMost 3 s n := by
  have := congrArg (fun z => z.testBit (n - L)) hf
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, show n - L < BW by omega,
    decide_true, Bool.and_true] at this
  have := h (n - L) this
  rwa [show L + (n - L) = n by omega] at this

/-! ### Tables of certified blocks -/

/-- Lookup with default `0` (the zero mask is always certified). -/
def tab (T : List (ℕ × ℕ)) (k : ℕ) : ℕ := (T.lookup k).getD 0

lemma cert_tab (s : ℕ) (T : List (ℕ × ℕ)) (hT : ∀ p ∈ T, Cert s (p.1 * BW) p.2) (k : ℕ) :
    Cert s (k * BW) (tab T k) := by
  unfold tab
  induction T with
  | nil => simp only [List.lookup, Option.getD_none]; exact cert_zero _ _
  | cons p T ih =>
    simp only [List.lookup]
    split
    · next h =>
      simp only [Option.getD_some]
      have := hT p (by simp)
      have hk : k = p.1 := beq_iff_eq.mp h
      rw [hk]; exact this
    · exact ih (fun q hq => hT q (by simp [hq]))

/-! ### Packed witnesses and automatic shift terms -/

/-- Decode `n` index pairs packed as 20-bit fields `x·1024 + y` (any decoding is sound). -/
def unpack (c n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (fun i => ((c >>> (20 * i + 10)) % 1024, (c >>> (20 * i)) % 1024))

/-- The shift terms of the indices `js` landing at `base` (those with `tv j ≤ base`). -/
def autoTerms (base : ℕ) (js : List ℕ) : List (ℕ × ℕ × ℕ) :=
  js.filterMap (fun j => if tv j ≤ base then some (j, (base - tv j) / BW, (base - tv j) % BW) else none)

lemma liftOK_auto (base : ℕ) (js : List ℕ) : liftOK base (autoTerms base js) = true := by
  unfold liftOK autoTerms
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_filterMap] at ht
  obtain ⟨j, -, hj⟩ := ht
  split_ifs at hj with h
  · simp only [Option.some.injEq] at hj
    subst hj
    simp only [beq_iff_eq]
    rw [Nat.div_add_mod' (base - tv j) BW]
    exact Nat.sub_add_cancel h

/-- All indices `0` and `3 … 1999` (the tetrahedral numbers `C(j,3)`, plus `0`). -/
def allJ : List ℕ := (List.range 2000).filter (fun j => j = 0 ∨ 3 ≤ j)

/-! ### Binary-tree tables (logarithmic lookup) -/

/-- A binary tree of masks; `get` reads index bits from the least significant end. -/
inductive BT where
  | leaf (m : ℕ)
  | node (l r : BT)

def BT.get : BT → ℕ → ℕ
  | .leaf m, k => if k = 0 then m else 0
  | .node l r, k => if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

/-- Every entry of `t` at position `k` is certified at block `c + st·k`. -/
def BT.Good (s : ℕ) (t : BT) (c st : ℕ) : Prop := ∀ k, Cert s ((c + st * k) * BW) (t.get k)

lemma BT.good_leaf {s m c st : ℕ} (h : Cert s (c * BW) m) : BT.Good s (.leaf m) c st := by
  intro k
  simp only [BT.get]
  split_ifs with hk
  · subst hk; simpa using h
  · exact cert_zero _ _

lemma BT.good_node {s c st : ℕ} {l r : BT} (hl : BT.Good s l c (2 * st))
    (hr : BT.Good s r (c + st) (2 * st)) : BT.Good s (.node l r) c st := by
  intro k
  simp only [BT.get]
  split_ifs with hk
  · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
    rw [show 2 * q / 2 = q by omega]
    have := hl q
    rwa [show c + 2 * st * q = c + st * (2 * q) by ring] at this
  · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
    rw [show (2 * q + 1) / 2 = q by omega]
    have := hr q
    rwa [show c + st + 2 * st * q = c + st * (2 * q + 1) by ring] at this

lemma BT.cert_get {s : ℕ} {t : BT} (h : BT.Good s t 0 1) (k : ℕ) : Cert s (k * BW) (t.get k) := by
  have := h k; simpa using this

end Tetrahedral
