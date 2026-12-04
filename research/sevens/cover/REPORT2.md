# Bounded three-square representations: do the old failures persist?

**Status labels.**

| Label | Meaning |
|---|---|
| [Lean] | kernel-checked, standard axioms |
| [paper] | written proof |
| [exact] | exact integer computation |
| [num] | floating-point numerics |
| [unres] | unresolved |

**Scripts:** `abctest.py` (tests A/B/C and exact bounded search), `lemmas.py`, `run_hard.py`, `rateB.py`, `survivors.py`, `need.py`, `rot3.py`, `rot35.py`. The old checker in `menu.py` is unchanged and serves as test A.

## Answer

**The old failures do not persist because of the centres.**
- Every hard target passes the necessary test C, as do 4800 + 30000 random targets.
- Every hard target is also certified, either by the new provable lemma (B) or by an explicit, verified seven-term witness.
- This includes the lifted family that defeated last round's menu at a = 30, 84, 138, 192.
- **The previous "obstruction" was the artificial cutoff m ≤ h².**

**But bounded representations do not yet give a provable cover.**
- For n ≢ 0 (mod 4), B still fails at a scale-free rate of about 10–20% for fixed depth.
- Those targets would need a guaranteed bounded-representation ratio up to about 3, with median 1.75.
- No single-step rational-rotation argument (denominators 3 and 5, every signed variant) beats **6/5**, which is sharp [num].
- Beyond that, the needed statement is an equidistribution theorem for lattice points on spheres.
- For **n ≡ 0 (mod 4)**, B together with L122 failed on none of 30000 targets (g = 3). That class is the candidate for an exact cover. The cover itself (a finite-state proof over the three dependent 2-adic roots) was not completed.

## 1. Regressions [exact]

| Case | Identity | 7 Q-values sum to n | m = x²+y²+z², \|·\| ≤ h | m/h² | 6/5 lemma | Old all-branch verdict |
|---|---|---|---|---|---|---|
| n = 37454939628068, h = 24576 | ✓ | ✓ | ✓ | 1.3295 | no (needs an explicit witness) | rejected |
| n = 4467923988000890251618462428217, h = 12884901888 | ✓ | ✓ | ✓ | 1.0885 | **yes** (m ≡ 0 (mod 3)) | rejected |

This matches the stated expectation exactly.

## 2. The 6/5 lemma

**[Lean] `Tetrahedral.bounded_three_sq`** (lean/Proofs/BoundedSquares.lean):

> For integers a, b, c, h ≥ 0 with a² + b² + c² = m, m mod 3 ≠ 1 and 5m ≤ 6h², there are x, y, z with x² + y² + z² = m and |x|, |y|, |z| ≤ h.

**Proof.**
1. **Sign normalisation.** A `decide` over ZMod 3 shows that if a² + b² + c² ≢ 1 (mod 3), there are signs s, t with a − sb − tc ≡ 0 (mod 3).
2. **The rotation.** Put v = (a, sb, tc). Then Av ≡ 0 (mod 3) and ‖Av/3‖² = m, since AAᵀ = 9I.
3. **Bound.** For each of the 9 pairs (i, j) and both signs, Cauchy–Schwarz with ‖3eᵢ ± Aⱼ‖² ≤ 30 gives (3vᵢ ± 3uⱼ)² ≤ 30m ≤ 36h².
4. **Contradiction.** If |vᵢ| > h and |uⱼ| > h, then max over the two signs of (3vᵢ ± 3uⱼ)² > 36h². ∎

The boundary case 5m = 6h² is included, because the inequalities |vᵢ| > h and |uⱼ| > h are strict.

**Corollaries** [Lean]:
- `seven_of_bounded_sq`: n = Q(w) + 6Q(h) + h·m, with m a sum of three squares, m mod 3 ≠ 1 and 5m ≤ 6h², is a sum of at most 7 tetrahedral numbers. It uses `seven_of_three_centres`.
- `seven_of_bounded_sq_mod8`: unconditional when m ≡ 3 (mod 8), via the repository's three-square theorem.

**Remaining paper dependency.** Legendre's criterion, "m ≠ 4^e(8l+7) ⇒ m is a sum of three squares", outside m ≡ 3 (mod 8). Mathlib and the repository prove only the 8l+3 case.

**Compile.** 7.2 s, peak 4.0 GB (Mathlib imports via ThreeSquares), single thread. Axioms: [propext, Classical.choice, Quot.sound].

**L122 lemma [paper; checked against exact search on 1539 cases, 0 counterexamples].** m = x² + 2y² + 2z² with |x| ≤ h and |y|, |z| ≤ 2h holds whenever m is a sum of three squares and either:
- m ≡ 0, 3 (mod 4) and m ≤ 3h²; or
- m ≡ 1, 2 (mod 4), m mod 3 ≠ 1 and 2m ≤ 3h².

*Proof.* Use x² + 2y² + 2z² = X² + (y+z)² + (y−z)².
- **m ≡ 0, 3 (mod 4):** take X the smallest coordinate of a three-square representation, so X² ≤ m/3.
- **m ≡ 1, 2 (mod 4):** X is forced to be the odd-one-out coordinate. U preserves coordinate parity and has |U_kk| = 1/3, so Cauchy–Schwarz on (v_k, (Uv)_k) gives the bound.

**Limits of the rotation method [num, `rot3.py`, `rot35.py`].**

| Rotations used | Worst guaranteed ratio λ |
|---|---|
| all 240 integer A with AAᵀ = 9I | v mod 3 of count 3: 1.2001 (**6/5 is sharp**); count 2: 1.224; v ≡ 0 (mod 3): 1.556 |
| denominator 5 (336 matrices) | 1.0: v ≡ (0, 1, 0) (mod 5) has no compatible genuine rotation |
| denominators 3 and 5 combined | 1.2002 |

The m = 4^k axial obstruction rules out any universal factor above 1. The 6/5 lemma avoids it only because m ≡ 1 (mod 3) is excluded.

## 3. Tests A/B/C on identical menus (all root branches, C's full w-window) [exact]

- **Regression 1:** A 0, B 1, C 28. B certifies j = 3, (1,1,1), m/h² = 1.0989. Explicit verified witnesses exist for 26 of the other 27 C-candidates, up to m/h² = 14.5 for (1,2,2).
- **Regression 2:** A 0, B 2 (j = 12, m/h² = 1.0885 and 1.0171), C 11. Six C-only candidates have explicit witnesses; three are [unres] (search budget).

**Lifted states of last round** (H = 2^a, same J):

| State | a = 30 | a = 84 | a = 138 | a = 192 |
|---|---|---|---|---|
| g = 4, t = 13940.6 | A0 / B1 / C8 | A0 / B1 / C8 | A0 / B1 / C8 | A0 / B1 / C8 |
| g = 3, t = 3609.2 | A0 / B2 / C11 | A0 / B2 / C11 | A0 / B2 / C11 | A0 / B2 / C11 |

**These lifted families are certified by B at every computed scale.** By the lifting lemma (verdicts are open conditions plus fixed residue data) the same holds for all a ≡ 30 (mod 54) [paper].

**Recorded n ≡ 0 (mod 4) failures (10 targets):**
- 1 passes A in the fuller 3-smooth menu;
- 7 pass B;
- 2 have verified witnesses:
  - n = 14781537974572: (1,2,2), j = 3, m/h² = 1.247, x = (40, 105, 9703);
  - n = 115598103923168: (1,1,2), j = 4, m/h² = 1.176, x = (66, 308, 12560).

**Random targets [exact].** Fixed menus g = 2, 3, 4, at H = 2²⁴ and 2⁴⁰, 400 per class mod 4:
- **C never fails** (0/4800).
- n ≡ 0 (mod 4): A, B and C all have 0 failures.
- n ≢ 0 (mod 4): A fails 9–26%, B fails 8–24%. B gives only a 10–20% relative gain; for example, 70 → 63 failures at g = 3, class 1, H = 2⁴⁰.

**Adding L122.** At g = 3 (591 targets with n ≢ 0 (mod 4), H = 2⁴⁰), failures go 85 → 68.

**Anatomy of the survivors** (`survivors.py`, `need.py`):
- The (1,1,1) candidates spread over all classes mod 3 and mod 4, and mostly have m/h² > 1.5.
- Among 119 B+L122 failures at H = 2¹², 58 have no (1,1,1) candidate with m ≢ 1 (mod 3).
- The ratio λ* needed for the rest has quartiles **1.377 / 1.745 / 2.180**, maximum 2.952.

## 4. What the outcome of C decides

**No target fails C, so there is no infinite C-obstruction to prove.** The research direction is therefore bounded representation theory, and there the gap is sharp:
- **Proved:** λ = 6/5 for (1,1,1) with m ≢ 1 (mod 3) [Lean]; L122 for (1,2,2) [paper].
- **Needed:** λ up to about 3 on all classes (median 1.75) for n ≢ 0 (mod 4).
- **Why rotations cannot close it:** finite rational-rotation arguments plateau at 6/5 [num].
- **What the needed statement is:** "every admissible m ≤ λh² outside explicit square classes has a representation in the cube [−h, h]³", for λ ∈ (6/5, 3). This is equidistribution of lattice points on spheres in a region of positive measure (Linnik's problem). The known proofs (Duke; Golubeva–Fomenko) go through the class-number lower bound, which is ineffective because of a possible Siegel zero. It is not a finite or elementary lemma.

## 5. Uniform result: status

**Most favourable class: n ≡ 0 (mod 4).**
- With the menu "3-smooth j ≤ 16, forms (1,1,1), (1,1,2), (1,2,2), all root branches", certificate B + L122 failed on 0/30000 targets at H = 2¹².
- Test A had failed at a density of about 3·10⁻⁴ in last round's sampling.

**Useful partial structure [paper].**
- Along an odd-root comb at level j = 2^e, the step is Δm ≡ 2 (mod 4) (from `Q_comb_step`). So **any two consecutive odd-branch points include a certified three-square m.**
- The mod-3 condition of the 6/5 lemma is not chained the same way: m mod 3 along a comb is a cubic in k.

**Not achieved: an exact cover of a band for n ≡ 0 (mod 4).** It would have to range over the states (t, σ₀, σ₊; digits; residues).
- The three 2-adic roots satisfy ω₀ + ω₊ + ω₋ = 0 and e₂ = −1, so the third position is determined and the top bits of ω₊ depend on all bits of ω₀.
- Any proposed counterexample would have to respect these dependences.
- **No interval with a certificate is claimed.**

## Strongest statements

- **[Lean]** `bounded_three_sq` (the 6/5 lemma), `seven_of_bounded_sq` (conditional on a three-square representation, i.e. Legendre on paper), and `seven_of_bounded_sq_mod8` (unconditional).
- **[exact]** Both regressions, both lifted families at four scales, and all ten recorded hard targets with n ≡ 0 (mod 4) are sums of 7 tetrahedral numbers of the coupled-centre shape. Each is certified by B or by a verified witness.
- **[paper]** L122, and the lifting of B-certificates to all a ≡ 30 (mod 54).
- **First remaining obstruction:** the B+L122 failures with n ≢ 0 (mod 4), for example n = 3595388862363531287506764456050718736167 (H = 2⁴⁰, J = 16).
  - Every such target passes C and needs a bounded representation at ratio > 6/5. The needed λ* has median 1.75 over the failures sampled.
  - **The inequality that would unlock this route:** a provable bound λ(class) ≥ about 3 for (1,1,1), or ≥ 17 for (1,2,2), on the classes that occur. Equivalently, an effective count of three-square representations inside a cube.
