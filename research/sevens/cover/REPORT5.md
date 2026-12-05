# Round: a uniform interval for 4 | n — certificate search, Lean infrastructure, first realizable gaps

**Status: PARTIAL.** No Lean theorem, and no complete replayed certificate, yet covers a whole interval at
every dyadic scale. The final goal `∀ n, Simplex.SumOfAtMost 3 7 n` is not met.

Status labels:

| Label | Meaning |
|---|---|
| [Lean] | kernel-checked, standard axioms |
| [replay] | exact certificate checked by the independent replayer `replay.py` |
| [exact] | exact integer computation |
| [paper] | written proof |

## 1. Checker ↔ Lean agreement

**The case in the brief is reproduced** [exact]. For n = 1198232433350382496942621204751 at H = 2³⁰, depth 0, the only accepted candidate is:
- F = (1,1,2), h = 6442450944, w = 6824113950;
- m = 39418348705677634627 (odd), accepted through A112.

**New theorems for the small-size branches** [Lean, `lean/Proofs/Unconditional.lean`]:
- `seven_112_small`: m ≤ h² and NotExc(2m). Legendre is applied to 2m; the even coordinate E is chosen so that A ≡ B (mod 2); then x = (A+B)/2, y = (A−B)/2, z = E/2.
- `seven_122_small`: m ≤ h² and NotExc(m). Two coordinates of equal parity are combined by half-sum and half-difference.

**Every accepted checker case now has a named theorem.** `cover/rules.py` is the single rule table, used by the point checker (`check3.py`, `p2.py`), the interval checker (`intervals2.py`) and the state model (`tree3.py`). The paper-only L122 branch (m ≡ 1, 2 mod 4) is absent from all of them.

| Rule | Lean theorem | Wrapper taking residue data (`Uniform/Apply.lean`) |
|---|---|---|
| A111 | `seven_A` | `apply_A111` |
| B111 | `seven_B` | `apply_B111` |
| A122 | `seven_122_small` | `apply_A122` |
| L122a | `seven_122` | `apply_L122a` |
| A112 | `seven_112_small` | `apply_A112` |
| L112 | `seven_112` | `apply_L112` |
| F236 | `seven_236` | `apply_F236` |

**Point and interval tests agree.** The interval residue status `rules.rule_status` was cross-checked exhaustively for soundness against the point predicates (m < 4000, s ≤ 8, 40 members per class): no violations. The Lean `defS3` / `def112` agree with `classify.py` on all (r, s) with s ≤ 14.

## 2. Normalised state model (scale-free, sound over-approximation) [paper; validated exactly]

Fix 4 | n, H = 2^a with a ≥ 26, and τ = n/H³.

**Roots** [Lean `three_roots`]. There are three 2-adic roots:
- ω₀ ≡ 0 (mod 8), ω₊ ≡ 1 (mod 4), ω₋ ≡ 3 (mod 4);
- each satisfies 2^{K−2} | tet ω − n;
- 2^K | ω₀ + ω₊ + ω₋.

**State variables.**
- Positions: X_ι = f_ι + (Ω_ι mod 32), where f_ι = (ω_ι mod H)/H and Ω_ι = ω_ι ≫ a.
- Integer parts satisfy Σ I_ι + cs = 32g, with cs = Σ f_ι ∈ {1,2} and g ∈ {1,2}.
- Digits: Z_ι = Ω_ι ≫ 5, with Σ Z_ι ≡ −g.
- Low bits: ℓ = n mod 2^L.
- 3-adic data: ρ_ι = (ω_ι mod H) mod 3^r, n mod 3^q, a mod 2·3^k.

**Candidates.** A candidate (centre h = 2^e·3^f·H, form, root, comb index k, rule) has:
- comb point w = (ω_ι mod 2^{a+e+d}) + k·2^{a+e+d};
- window conditions on (τ, W), with ε = 2^{−40} absorbing every O(H⁻²) term for a ≥ 26 [Lean `window_upper` / `window_lower`];
- residue identity 3^{f+1}·m ≡ 3^f·Σc − U(3ω²−1)/2 (mod 2^t) [Lean `m_residue`];
- mod-3 conditions taken from the 3-adic data.

**Validation** [exact]. The model was checked against the integer checker on point states at a = 30, 31, 32, 33: no mismatches, and every point state was certified.

## 3. Findings on the window [756, 1117]·H³ near τ = 936

**(a) Pure power-of-two centres are not enough** [exact].
- n = 1157506780619235437905293507368, τ ≈ 935.027, 4 | n, a = 30.
- No candidate with h = 2^e·H, e = 0…4, any form, any rule.
- It lies in a realisable minimum-width box of the search.
- Covered by 6H, (1,1,2), A112/L112 or B111, and by 9H.

**(b) The whole depth-0 3-smooth menu has gaps inside [935, 937]** [exact]. Example:
- n = 91897758008814146030577021456759926905370629836495115985664;
- a = 62 (≡ 8 mod 54), τ ≈ 936.9701, 4 | n;
- the exact depth-0 checker (all 3-smooth j ≤ 16, all formal rules) finds no certificate;
- depth 1 covers it: h = 9H/2, (1,2,2), A122/L122a, w = 62259519224899954945, m/h² = 0.1152.

**Mechanism of the gap.** In the cell I = (29, 15, 19), g = 2, cs = 1, two candidates use the same even-root comb point:
- the e = 3 (8H) point is valid while (13+f₀)³ ≤ 6(τ − 512);
- the 6H point is valid while (1+f₀)³ ≥ 6(τ − 936).

The two curves cross at τ* ≈ 936.761. For τ > τ* there is a wedge where neither applies. For the residue state (Z₀ ≡ 6 mod 8, Z₊ ≡ 4 mod 8, n ≡ 0 mod 64, n ≡ 6 mod 27, a ≡ 8 mod 54, ρ₀ ≡ 2, ρ₊ ≡ 1 mod 81) no other depth-0 candidate exists. Depth-1 centres (9H/2) cover the realised cases. Gaps of the 2-power menu at τ ≈ 939–940 (a = 38) are covered by 9H.

**(c) Subinterval [935, 936.5]** (it avoids τ*):
- The hierarchical search uses the base menu (h = 2^e·3^f·H, e = 0…4, f ≤ 1, all formal rules); an extended menu would be called only on failures, and none were needed.
- Status: see §4.

## 4. Certificate status for 4 | n, 935·8^a ≤ n ≤ 936.5·8^a, all a ≥ 26

**CORRECTION (supersedes an earlier version of this section).**
- **The bug.** An earlier version claimed a full replay. That certificate and the replay shared a soundness bug.
  - For the even root, U/2 is known only modulo 2^{sh+nz}, not 2^{1+sh+nz}.
  - 48,688 of its 1,336,322 leaves relied on the unjustified bit.
- **How it was found.** While writing the Lean residue glue.
- **The fix.** Both the search model (`tree3.py`) and the replay (`replay.py`) are corrected.
- **New tests.**
  - `validate_partial.py` / `validate_partial_replay.py` truncate the 2-adic and 3-adic data to random precisions and require every 'ok' verdict to hold for the actual n.
  - They flag the old model (20 unsound in 35k checks).
  - They pass the corrected model and the replay spec: 0 unsound in more than 400k checks, at a = 28…37.

**Regenerated certificate.** Two tiers: the base menu with geometry limit 2^−7, then failure leaves patched with the extended menu (adds 9H, H/2, 3H/2, 9H/2) at 2^−12.

| | Cells | Nodes | Unresolved failures | Corrected replay |
|---|---|---|---|---|
| Finished | 1326 of 2048 | 975,796 | 0 | **OK** (541,108 leaves) |
| Not finished | 722 | — | — | — |

The 722 unfinished cells are much heavier after the fix:
- in cell 602 the base menu yields tens of thousands of failure leaves even at the coarse limit;
- with the extended menu from the root there are 0 failures within 120 s, but more than 180k nodes without finishing.

**Status: NO interval result is claimed.** The interval [935, 936.5]·8^a for 4 | n is not yet covered, either by replay or in Lean.

## 5. Lean infrastructure added (all compile, standard axioms, imported from `lean/Proofs.lean`)

| File | Contents |
|---|---|
| `Uniform/Roots.lean` | Hensel lifting `odd_root` / `even_root`; `tet_congr_even`, `tet_congr_odd`, `tet_congr_three` |
| `Uniform/ThreeRoots.lean` | `three_roots` (ω₀ ≡ 0 mod 8, ω₊ ≡ 1 mod 4, ω₋ ≡ 3 mod 4, sum relation); `lowroot_even` / `lowroot_odd` |
| `Uniform/Cells.lean` | `root_cell`: cs, g ∈ {1,2}; Σλ = cs·H; cs + ΣI = 32g; 2^{K−a−5} \| g + ΣZ |
| `Uniform/Comb.lean` | `comb_mod`, `comb_div` (comb points via I, Z); `comb_dvd_even` / `comb_dvd_odd`; `C_dvd` |
| `Uniform/Residue.lean` | `m_residue` |
| `Uniform/Window.lean` | `window_upper` / `window_lower` in ℚ |
| `Uniform/LeafCheck.lean` | kernel-evaluable `goodS3`, `good112`, `residueOK`; integer `upperOK` / `lowerOK` with soundness `upperOK_sound` / `lowerOK_sound` |
| `Uniform/Classify.lean` | `defS3` / `def112` ⇒ NotExc |
| `Uniform/Apply.lean` | `apply_A111` … `apply_F236` |
| `Uniform/Glue.lean` | `leaf_upper`, `leaf_lower` (integer window checks plus box bounds give 0 ≤ m ≤ λh²); **`leaf_A111`**: a complete leaf from checker facts to `SumOfAtMost 3 7 n` |
| `Uniform/LeafCheck.lean` (additions) | `mres` / `residueOK2` with `mres_spec` (computed m mod 2^s is the true residue); `goodS3_def`, `good112_def` |

## 6. What is missing for the interval theorem in Lean

**Next steps, in order:**
1. **A smaller certificate.** The corrected model needs a smarter argument: lemma-level handling of the 3-adic admissibility, or a better menu. Brute-force trees are 10⁶–10⁷ nodes.
2. **Leaf theorems for the remaining cases.** `leaf_A111` exists; the other rules, the forms (1,2,2), (1,1,2), (2,3,6), and the f = 1 centres still need theorems. For f = 1 the 3-adic glue uses `tet_congr_three`.
3. **The tree checker and its exhaustiveness proof.** `root_cell` is already proved, as are the low-root lemmas and `comb_mod` / `comb_div`.

**Earlier notes on this section:**

**A reflective checker.** It has to:
- consume the encoded tree;
- regenerate split children;
- verify leaves with integer arithmetic, i.e. `replay.py`'s spec.

**Its soundness proof.** Every n in the interval must land in a leaf (exhaustiveness of the root cells and of the splits). The leaf facts then give `apply_*` via `three_roots`, `m_residue`, `window_*`, the `tet` congruences and the classifier.

**The size problem.** The base-menu tree has about 2·10⁵ nodes on two-thirds of the cells, and some cells (I₀ ∈ {30, 31}, g = cs = 2) need 10⁵–10⁶ nodes each. Kernel `decide` over 10⁵ packed naturals costs about 1 min (benchmarked). The heavy cells therefore need compression first:
- share discrete subtrees by candidate signature;
- try a better split order: geometry splits before 3-adic splits.
