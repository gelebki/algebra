# Round: residue masks, a measured decision, and the six-term band reduction — PARTIAL

**Main results:**
- **[Lean]** a conditional reduction from the six-term band hypothesis `SixBand` to the all-n statement;
- a residue-mask leaf, exact against the validated model;
- a measured negative decision on expanding the seven-term tree;
- measurements and an obstruction analysis for Watson's six-term lemma.

No uniform window theorem, no all-n theorem.

## What the kernel accepts (kept separate)

| Statement | Status |
|---|---|
| `∀ n, Simplex.SumOfAtMost 3 7 n` | **not proved** |
| `seven_of_sixBand : SixBand → ∀ n, SumOfAtMost 3 7 n` | **[Lean, conditional reduction]**, axioms propext, Classical.choice, Quot.sound |
| `SixBand` (∀ a ≥ 26, 4 ∣ r, 935·8^a ≤ r, 2r ≤ 1873·8^a ⇒ six terms) | **open hypothesis** |
| Uniform window theorem (4 \| n, 935 ≤ n/8^a ≤ 1873/2) | **not proved**, neither in Lean nor by complete replay |
| Single-cell Lean theorem | not produced; only the complete leaf `leaf_A111` exists |
| Python replay | 1326 of 2048 cells of the corrected certificate (unchanged archive). A cell fraction is not a fraction of the proof. |

**Validation performed.**
- `lake env lean` compiled the entry point `Proofs.lean` and the new modules against built dependencies, with 0 errors.
- `#check` / `#print axioms` gave:
  - `seven_of_sixBand : Tetrahedral.SixBand → ∀ (n : ℕ), Simplex.SumOfAtMost 3 7 n`;
  - `SixBand` unfolds to exactly the stated band;
  - `seven_of_sixBand`, `leaf_A111`, `legendre`, `seven_upto_B` depend only on [propext, Classical.choice, Quot.sound].

**Lake failure, isolated (not fixed).** `lake build` aborts with "Stack overflow detected".
- **Cause.** The per-file warning "imports `Mathlib` … designed for use with the module system" is copied into each module's log once per import path. Example: `Weyl.lean`'s warning appears 524,286 = 2^19 − 2 times in Assembly's stored log.
- **Growth.** Stored traces double along chains: Assembly 255 MB, Assembly2 511 MB, Assembly3 1.02 GB, Cert4/Top_full_c7 1.09 GB.
- **Trimming did not help.** Emptying the stored logs leaves the abort in place, so the duplication also happens in memory.
- **Scope.** It occurs with or without this round's files.
- **Side effect.** A disk-full episode removed `Assembly4.olean`. It was recompiled directly (0 errors).

## 1. The six-term band reduction [Lean, `lean/Proofs/Uniform/SixBand.lean`]

**Proof.**
- For n ≤ B = 600034713267865034226469569, use `seven_upto_B`.
- For n > B, let a = `Nat.find` of n < 1873·8^{a+1}. Then 1873·8^a ≤ n, and a ≥ 26 because 1873·8^26 ≤ B.
- **`select_k`.** Take k₀ = 2·(n mod 4), so that tet k₀ ≡ n (mod 4), and k = k₀ + 8j with j minimal such that tet(k + 8) > n − 935·8^a.
  - The minimality of j gives tet k ≤ n − 935·8^a, and tet(k₀) ≤ 35 handles j = 0.
  - `tet_cube_le` (k³ ≤ 8·tet k for k ≥ 2) gives k < 50·2^a.
  - The comb step 4k² + 32k + 84 then satisfies 2·step ≤ 3·8^a, using 2^a ≥ 2^26.
  - Hence 2(n − tet k) ≤ 1873·8^a. Divisibility by 4 comes from `tet_mod4_class`.
- `seven_of_six_add` adds tet k as a seventh term; tet k = 0 for k < 2.

## 2. Residue masks (objective 1) [Python, exact against the validated model]

**The leaf.** At a node with fixed geometry and 2-adic data, a single `mask` leaf asserts: for every global (n mod 3^{r−1}, a mod 2·3^{r−1}), with
  B_ι = { ρ ∈ ℤ/3^r : no candidate of root ι is certified },
the target satisfies cs·H ∉ B₀ + B₊ + B₋ (mod 3^r).

**Soundness:**
- the base-point residues satisfy ρ₀ + ρ₊ + ρ₋ ≡ cs·H, because λ₀ + λ₊ + λ₋ = cs·H exactly [Lean, `root_cell`];
- so some root's actual residue lies outside its B_ι.

**Modulus from the menu.** 27 for the base menu (f ≤ 1); 81 for the extended menu (9H, H/2, 3H/2, 9H/2).

**Implementation** (`masks2.py`, `masks3.py`).
- status = three_ok(c, ρ, nn, aa) ∧ two_adic(c, S) = 'ok'.
- The 3-adic part is a cached bitmask over ρ. The sumset test uses bit rotations.

**Cross-checks** against `tree3.status` on full states with partially known Z and ℓ:

| Check | Comparisons | Includes | Mismatches |
|---|---|---|---|
| mod 27, base menu | 6000 | — | 0 |
| mod 81, extended menu | 6000 | 1860 half-centre, 1177 even-root candidates | 0 |

The even-root precision fix is inherited: `two_adic` uses q_U = sh + nz.

**Not done.** Lean verification of mask leaves: the per-residue justification and the sumset test. It was deferred because of the decision in §3.

## 3. Measured decision (objective 2)

Tree sizes in nodes, with generator CPU time:

| Cell | Old certificate | Masks (lookahead, two tiers) | CPU | Result |
|---|---|---|---|---|
| 1914 (control, replayed) | 135,291 | 7,711 | 7.7 s | done, 0 failures |
| 1836 (control, replayed) | 49,167 | 49,747 | 22.3 s | done, no gain |
| 106 | — | > 12,600 | > 566 s | timeout; extended tier entered 3,809× |
| 602 | — | > 14,552 | > 566 s | timeout; 4,175× |
| 1332 | — | > 12,258 | > 566 s | timeout; 3,694× |
| 1853 | — | > 22,268 | > 566 s | timeout; **6,775 failures** even with mod-81 masks at 2^−12 |

**Distinct masks per test.** Up to 18·9 = 162 global combinations mod 27, and 54·27 = 1458 mod 81; the extended tier is the cost driver.

**Decision.** Masks compress some cells (1914: 17×) but do not close the hard cells cheaply, and cell 1853 has persistent failures. Following the stated rule, I stopped expanding the seven-term tree. No Lean replay cost for a hard cell is available.

## 4. Six-term structures on the band (objective 3)

### (a) Watson's six-term lemma (`watson_six`: odd M \| r, M³ < 8r, 4r < M³)

**Band residuals alone** (`watson_band.py`, 4 \| r).
- 88–92% have no such divisor (a = 6, 8, 10).
- The family r = 4p (p prime) never has one: its odd divisors are 1 and p, and p ≫ r^{1/3}.
- So Watson alone cannot cover the band.

**With the selectable index** (`watson_sel.py`, r = n − tet k over all admissible k in the class mod 8):

| a | admissible k per n (min / median) | per-k Watson rate | k tried until success (median / max) | n with none |
|---|---|---|---|---|
| 14 | 3 / 6 | 0.084 | 5 / 32 | 31/60 |
| 18 | 51 / 103 | 0.084 | 8 / 49 | 0/40 |
| 22 | 820 / 1782 | 0.120 | 3 / 34 | 0/25 |
| 26 | 13722 / 26004 | 0.119 | 7 / 24 | 0/10 |

**First uniform existence inequality needed.** Some k in an interval K of length ≈ 2^a/192 must have n − tet k divisible by an odd M ∈ (c₁ r^{1/3}, c₂ r^{1/3}), with c₂/c₁ = 2^{1/3}.
- Since |K| ≈ M/2000, this is an equidistribution statement for the roots of the cubic congruence tet k ≡ n (mod M) across many moduli M. That is the unresolved middle-divisor estimate of the earlier staggered/divisor reports.
- **Elementary escape fails.** tet is surjective mod 3^j (and 2^j) but not mod any prime p ≥ 5 (x³ − x is not a permutation polynomial).
  - Choosing M = 3^j makes a full residue period fit into the k-range only when 0.125·M³ < n ≲ 0.146·M³: a ratio window of about 1.17 per factor 27.
  - This is the reason Watson's argument gives eight, not seven.

### (b) Two symmetric pairs and two free indices

r = 4Q(h) + Q(u) + Q(v) + h(x² + y²) with |x|, |y| ≤ h.
- The residual must be represented by a density-zero set: sums of two tetrahedral numbers (≍ N^{2/3} values up to N), or x² + y² when u, v are fixed.
- The heuristic count of solutions is about h/√(log h) → ∞.
- **First uniform existence inequality.** A lower bound for #{(u, v, x, y) : 4Q(h) + Q(u) + Q(v) + h(x² + y²) = r}, a binary-cubic-plus-binary-quadratic representation count. No elementary proof is known. I found no proved subclass with exact size bounds this round.

**Conclusion of objective 3.** The reduction is proved. Both six-term structures are heuristically abundant at a ≥ 26 but need analytic equidistribution or representation counts. The six-term route moves the difficulty into analytic number theory rather than removing it.

## Next steps

1. Lean-verify mask leaves (per-residue certificate plus the sumset test) for the cells the masks do close (e.g. 1914), giving a first kernel-checked hard cell.
2. Cell 1853: extract a persistent failure state and test realizability. If realizable, find the centre that covers its neighbourhood.
3. For `SixBand`: try a different six-term structure with a provable class-number-one criterion and κ ≥ 8, or a band whose selection lemma uses several k residues at once. Each must come with an explicit uniform existence inequality before large computations.
