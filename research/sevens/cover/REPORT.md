# Coupled dyadic centres: a covering attempt for the infinite tail

**Status labels.**

| Label | Meaning |
|---|---|
| [Lean] | kernel-checked, standard axioms |
| [paper] | written proof |
| [comp] | exact integer computation (scripts in this directory) |

The REPORT3 distribution claim is not used here.

## Decisive answer

**Yes: one integer can defeat every member of each deliberately chosen finite family tried.**

- For every fixed finite menu tested, there are explicit integers at arbitrarily large scales that defeat all members:
  - forms (1,1,1), (1,1,2), (1,2,2), whose criteria follow from Legendre's theorem;
  - all 3-smooth multipliers j ≤ J;
  - even root branch, or all root branches.
- The defeated set has **scale-free positive density** in every residue class mod 4.
- So no finite certificate built from such a menu can cover a full dyadic band, in any congruence class.

The mechanism is identified exactly (§4), together with the quantitative freedom a successful cover would need.

## 1. The construction (verified)

**Even dyadic root** [paper; Lean identity `Q_even_diff`]. Q(2s) − Q(2t) = (s−t)(4(s² + st + t²) − 1)/3, where the second factor is odd. So s ↦ Q(2s) is a bijection mod 2^a, and for every n there is a unique even w₀ ∈ [0, 2H) with Q(w₀) ≡ n (mod H), where H = 2^a.

**Comb step** [Lean identity `Q_comb_step`]. [Q(w₀ + 2kH) − Q(w₀)]/H = k(3w₀² + 6kHw₀ + 4k²H² − 1)/3.

**Seven terms** [Lean `seven_of_three_centres`]: n = Q(w) + 2Q(A) + 2Q(B) + 2Q(C) + Ax² + By² + Cz² with x ≤ A, y ≤ B, z ≤ C. Taking A, B, C = c_i·jH and m = (n − C₀ − Q(w))/(jH), the sufficient condition 0 ≤ m ≤ c_min³(jH)² gives x_i ≤ c_i·jH.

**Forms and criteria** [paper, from Legendre]:

| Form | Exceptions | Derivation |
|---|---|---|
| (1,1,1) | 4^e(8l+7) | Legendre |
| (1,2,2) | 4^e(8l+7) | x² + 2y² + 2z² = x² + (y+z)² + (y−z)² |
| (1,1,2) | 4^e(16l+14) | 2m is a sum of three squares |

**Single 2-adic object** [paper]. Every candidate's admissible w is tied to the 2-adic roots of w³ − w = 6n:
- **n ≢ 0 (mod 4):** one root, ω₀ (even). A multiplier j with 2-part 2^e needs w ≡ ω₀ (mod 2^{e+1}H). Combs at level e+1 are sub-combs of level e, and their offsets are the binary digits of ω₀ above position a.
- **n ≡ 0 (mod 4):** **the cubic splits over ℚ₂.** With ω₀ = 2s, 4 | n ⇔ 4 | s ⇔ 1 − 3s² is a 2-adic square. The three roots satisfy ω₀ + ω₊ + ω₋ = 0, with ω± = −s ± √(1−3s²), odd and in the classes 1 and 3 mod 4.

**3-adic multipliers.** The 2-part of j uses the 2-adic comb. The 3-part 3^f needs Q(w) ≡ n + 2^e·3^{f−1}·HΣc_i (mod 3^f): three 3-adic classes of w mod 3^{f+1}.
- Divisibility of C₀ is exact: C₀/(jH) = (Σc_i³ j²H² − Σc_i)/3, which is integral unless 3 | j and 3 ∤ Σc_i.

**State and realisability** [paper].
- Candidate verdicts depend on the real data (t = n/H³, the σ-positions of the roots mod 2^{e+1}H, measured in units of H), up to O(H⁻²), and on finitely many digits:
  - the low bits of the roots;
  - the 2-adic digits above position a (comb offsets and class of m);
  - n mod 3^F and H mod 3^{F+1}.
- n mod 2^{a+E}·3^F and the real size of n are independent. For n ≢ 0 (mod 4), (σ₀, low bits, high digits, n mod 3^F) range over a product, so every state is realised. `lift.py` reconstructs n from a state.
- For n ≡ 0 (mod 4), the odd roots' top bits are determined by ω₀ through a square root that mixes all bits. They are treated as free in the over-approximation; realised failures were found directly (§3).

## 2. Scaling: how much one candidate can cover

For a candidate (j, F) with u = t/j³ and γ = Σc_i³/3, the σ-window has length j·[(6(u−γ))^{1/3} − (6(u−γ−κ))₊^{1/3}], with κ = c_min³.
- **n ≢ 0 (mod 4):** one root, so admissible points have spacing 2j. The fraction of its phase a candidate covers is at most (6κ)^{1/3}/2 = **0.909 for κ = 1** (all Legendre-type forms). No single candidate is size-certain.
- **n ≡ 0 (mod 4):** three roots with gaps ≤ j. For κ = 1, a candidate is size-certain for u − γ ∈ [1/6, 1.115]. In log₂ t mod 3 the three forms cover [0.222, 1.081] ∪ [1.807, 2.153] ∪ [2.544, 2.762]: total 1.43 of the period 3.
- **3-multipliers fill the gaps only probabilistically.** Their admissible points are thinned to three classes mod 3^{f+1}, so their worst-case gaps are up to about 6j.

## 3. Failures: realised, lifted, scale-free [comp]

**Fixed-depth menus.** H = 2^a, t = n/H³ ∈ [8^g, 8^{g+1}), j ranging over all 3-smooth numbers ≤ 2^{g+1}. The checker is exact integer arithmetic over all admissible w on the comb.

| Menu | n ≢ 0 (mod 4) fail rate | n ≡ 0 (mod 4) fail rate |
|---|---|---|
| even branch only, g = 1, 2, 3, 4 (all classes together) | 37%, 24%, 18%, 11% | — |
| all branches, g = 2 (J = 8) | 21–22% | 2·10⁻³ (6/3000) |
| all branches, g = 3 (J = 16), H = 2¹² / 2⁴⁰ / 2⁸⁰ | — / 16.8% / 16.3% | 3.0·10⁻⁴ / 2.5·10⁻⁴ / 4.5·10⁻⁴ |
| all branches, g = 4 (J = 32) | ≈ 10% | 1·10⁻⁴ |

The densities do not change with scale. Failing integers were exhibited up to H = 2⁸⁰ (n ≈ 2²⁴⁰).

**Lifting** (`lift.py`) [comp]. Two failing states of the even-branch menu were extracted and rebuilt at H = 2^{30+54k}. The 54 is the order of 2 mod 81, which keeps n mod 81 and H mod 81 fixed.
- **State 1:** t = 13940.6168, σ₀ = 1.19335, n mod 81 = 49 (J = 32).
- **State 2:** t = 3609.1603, σ₀ = 1.05379, n mod 81 = 37 (J = 16).
- **Both fail for every menu member** at a = 30, 84, 138, 192, i.e. integers of 31–178 digits.
- **[paper] Lifting lemma.** All verdicts are open conditions in (t, σ-positions) plus finite residue data. A state failing with positive margin therefore fails at every scale a ≡ a₀ (mod 54), a ≥ a₀.

**Anatomy of failures.**
- State 2 (n = 4467923988000890251618462428217): only five (j, F, w) points fall in any size window. Four fail 3-divisibility (j = 9); the fifth (j = 12, (1,1,1)) has m ∈ 4^e(8l+7).
- n ≡ 0 (mod 4) failures (g = 3, 150000 samples, 39 failures) concentrate at fractional log₈ t ∈ [0, 0.17] ∪ [0.55, 0.58].
  - Example: n = 37454939628068, t = 545.04, has **exactly one** admissible witness: j = 8, (1,1,1), w ≡ 3 (mod 4).
  - That witness has m = 61047431 ≡ 7 (mod 8).

**Growing menu** (all 3-smooth h = 16j up to n^{1/3}; comparable to agentC's best variant, but with 3 provable forms instead of 17 empirical ones):

| n | Failure rate |
|---|---|
| ~10¹² | 0.93% |
| ~10¹⁵ | 0.27% |
| ~10¹⁸ | 0.05% |
| ~10²¹ | 0/1000 |

This decay, roughly n^{−0.2}, is too slow to exclude infinitely many failures heuristically.

## 4. Why no finite menu of this kind covers: the exact obstruction

**Single-witness cells** [paper].
- Suppose an open set of states (t, root positions, low residues) admits exactly one admissible (j, F, w).
- Its m mod 2^L is affine in the 2-adic digits of the root above level e + 1. Those digits do not affect the geometry of that cell.
- So they can be chosen to make m ≡ 7 (mod 8), or any exceptional class.
- **Hence a positive density of n fails.**
- The data above locate such cells for every menu tested, in every class mod 4.

**What does remove the class obstruction** [paper; `Q_comb_step`].
- On the even branch, consecutive admissible points w, w + 2jH (f = 0) change m by −(3w² + 6wjH + 4j²H² − 1)/3, which is **odd**.
- Any three residues r, r+δ, r+2δ (mod 8) with δ odd include one outside {0, 4, 7}. So **three consecutive even-branch witnesses always contain a certified success** for (1,1,1) and (1,2,2).
- Guaranteeing three witnesses in one window needs window length ≥ 6j, i.e. (6κ)^{1/3} ≥ 6, i.e. **κ ≥ 36 (c_min ≥ 4)**.
- Odd-branch witnesses shift m by even amounts, so they do not chain.
- With κ = 1, a window holds at most two even-branch points, and single-witness cells persist.

**The step that prevents an exact cover.** One would need a family of ternary forms with **provable** representation criteria whose candidates are both:
- **size-certain:** window ≥ maximal root gap, i.e. κ ≥ 8 for n ≢ 0 (mod 4);
- **class-certain:** ≥ 3 chained witnesses, κ ≥ 36, or an equivalent residue argument for the form's own exceptional set.

Their size-certain t-intervals must also tile the log-period 3 in log₂ t, using 2-power multipliers (3-adic thinning destroys certainty).

**Comparison with the older results.**
- Legendre-derived forms all have c_min = 1.
- agentC's regular forms with c_min ≥ 2 ((2,3,3), (2,5,6), (3,3,7), (3,7,7)) have only empirically fitted criteria. Even with pure 2-power multipliers they cover log₂ t mod 3 only on [0.879, 2.11] (size-certain intervals for λ = 2: (2,3,3) [1.459, 1.887]; (3,3,7) [1.063, 1.42]; (3,7,7) [1.9, 2.11]; (2,5,6) [0.879, 0.969]).
- **So even granting their criteria, more than half the log-period is uncovered.**

**New relative to agentC.**
1. The split-cubic dichotomy: n ≡ 0 (mod 4) ⇔ w³ − w − 6n has three 2-adic roots with sum 0.
2. Realised, lifted obstructions with scale-free densities for fixed finite menus, in every class mod 4.
3. The single-witness mechanism and the κ ≥ 36 chaining threshold.

## 5. Strongest statements this round

- **[Lean]** `seven_of_three_centres`; identities `Q_even_diff` and `Q_comb_step`. Standard axioms only.
- **[paper + comp] Obstruction theorem** for the tested finite menus (three Legendre forms, 3-smooth j ≤ 32, all root branches, fixed dyadic depth):
  - there are integers at every tested scale, up to 2²⁴⁰, that defeat every member;
  - for the even-branch menus, explicit lifted families at H = 2^{30+54k} were verified for k = 0, …, 3;
  - the lifting lemma extends them to all k.
- **No uniform positive theorem:** neither a congruence class mod 4 nor a full dyadic band is covered.
- **The simplest remaining obstruction** is the single-witness cell: an open region of states with exactly one admissible point, killed by m ≡ 7 (mod 8).
