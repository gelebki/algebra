# Round: the 27H/4 repair, depth-2 centres, and the next cell-1853 obstruction — PARTIAL

The all-n theorem is **not** proved. The uniform window theorem is **not** proved.

## 1. Lean family theorem (kernel-checked)

File `lean/Proofs/Uniform/Rule27.lean` (commit ca90871), imported by `Proofs.lean`.

```lean
theorem Tetrahedral.seven_rule_27_4 (a n ω₀ : ℕ) (ha : 26 ≤ a) (ha54 : a % 54 = 5)
    (hroot : (2 : ℤ) ^ (a + 1) ∣ (tet ω₀ : ℤ) - n)
    (hdig : (ω₀ / 2 ^ a) % 4 = 1) (hlam : (ω₀ % 2 ^ a) % 81 = 10) (hn27 : n % 27 = 1)
    (hlo : 935 * 8 ^ a ≤ n) (hhi : 2 * n ≤ 1873 * 8 ^ a) : Simplex.SumOfAtMost 3 7 n
theorem Tetrahedral.seven_rule_27_4_regression : Simplex.SumOfAtMost 3 7 6130368785…727296   -- a = 167
```

- **Axioms.** Both depend only on [propext, Classical.choice, Quot.sound] (`#print axioms`).
- **Proof.** w = λ₀ + 13H and h = 27H/4.
  - 2-adic: w ≡ ω₀ mod 4H.
  - 3-adic: H ≡ 32 and w ≡ 21 (mod 81), and Q(21) = 1540 ≡ 1 (mod 27).
  - These give 8h | n − Q(w), so m ≡ 1 (mod 8) and m is not exceptional.
  - Size bounds 0 ≤ m ≤ h² hold on the whole window. Then `seven_A` applies.

**What it covers.** Every n in the window, at any level a ≡ 5 (mod 54), with:
- n ≡ 1 (mod 27);
- λ₀ ≡ 10 (mod 81);
- Ω₀ ≡ 1 (mod 4), where Ω₀ = ⌊ω₀/H⌋.

It needs nothing about f, Z, ℓ or the odd roots. The hypotheses were read off the cell-1853 state: I₀ = 25 gives Ω₀ ≡ 1 (mod 4); the rest is the state's 3-adic data.

**What it does not cover.** In the residue-triple data (ρ₀, ρ₊, ρ₋), it removes only the triples with ρ₀ ≡ 10 (mod 81). Within cell 1853 this is one residue family; it does not settle the cell.

**Reproduction of the given point.** Done in Python. All stated data match:
- I = (25, 14, 23); g = cs = 2.
- Z₀ ≡ 1 (mod 2048), Z₊ ≡ 19 (mod 32).
- n ≡ 0 (mod 2048), n ≡ 1 (mod 27).
- Low-part residues (10, 34, 20) (mod 81).
- Depth counts 0, 0, 2.
- Both successes are at h = 27H/4 with form (1,1,1).
- The even-root witness w is as stated, with m ≡ 1 (mod 8) and 0 ≤ m ≤ h².

## 2. Python-only coverage (not kernel-checked)

**Rule menu.** Rules have the form h = (3^f/2^j)H, w = λ_i + sH. The window-valid A111 rules (`../rules/rules111.py`) are:
- 9H, s = 0..9;
- 27H/4, s ∈ {13, 14}.

They group by the data they need:
- **even root:** Ω₀ mod 4;
- **odd roots:** Ω parity only;
- **all:** tet(λ + sH) ≡ n (mod 27), i.e. ρ mod 81 and n mod 27.

**27H/4 rules alone on cell 1853** (`rulecover.py`, 6 failure boxes, before depth 2):
- bad (n mod 27, a mod 54) states: 324 → 324;
- bad residue triples: 2916 → 1296.

**Depth-2 centres in the model.** All centres h = 3^f·H/4 were added to the extended tier (`tree3.DEPTH2`).
- Soundness checks, 0 errors:
  - point states: 7467 checks, 0 mismatches;
  - partial information: 59,224 checks, 0 unsound;
  - mod-81 masks: 4800 checks, 0 mismatches.

**Re-solving the hard cells**, 560 s each:

| cell | nodes | leaves | mask leaves | failures | result |
|---|---|---|---|---|---|
| 106 | 8580 | 108 | 2908 | **0** | timeout (cost only) |
| 602 | 10801 | 892 | 3000 | **0** | timeout (cost only) |
| 1332 | 8512 | 313 | 2653 | **0** | timeout (cost only) |
| 1853 | 13169 | 425 | 105 | 4027 | timeout, failures remain |

**Surviving failure family in cell 1853** (`fails2.py`, 40 boxes analysed):
- all at I = (25, 14, 23);
- a ≡ 5 (mod 9);
- n ≢ 0 (mod 3);
- residue triples (mod 27) form exactly 6 classes: (19,16,2), (8,11,25), (10,7,20), (1,25,11), (26,2,16), (17,20,7).
- The family repaired by Lean (ρ₀ ≡ 10 mod 81) no longer appears.

## 3. First exact obstruction and its realization

**First surviving state:**
- a ≡ 5 (mod 54), n ≡ 1 (mod 27);
- (ρ₀, ρ₊, ρ₋) ≡ (64, 61, 20) (mod 81);
- Z₀ ≡ 1 (mod 2⁸), Z₊ ≡ 19 (mod 32), n ≡ 0 (mod 2¹⁰).

**Realization at a = 59.** The odd roots are determined 2-adically by ω₀. `c/scan2.c` scans all λ₀ ≡ 0 (mod 2¹¹), λ₀ ≡ 64 (mod 81) in the failure f₀-window: 2.6·10⁹ values in 112 s, giving 26 hits. `real3.py` builds n by CRT at three τ values each, for 78 points.

All 78 points reproduce the state exactly. Results:
- 33 are model failures: no menu candidate is certified at full point information.
- 29 of these 33 are nevertheless covered exactly by a menu candidate the model cannot certify. Mostly this is A111 at h = 8H; the model marks it dead.
- **4 are exact failures of the whole depth-2 menu.** Example:
  n = 179378411496409682634737224726385950385913685186829099008 (a = 59).
- **All 4 are covered exactly by one depth-3 candidate:** h = 9H/8, form (2,3,6) (F236), root ω₋, lift k = 135 (`deep3.py`).
- With centres down to 3^f·H/8, there are 0 exact failures out of 78.

**Consequence.** The state is realizable, so it cannot be excluded by a compatibility relation. The next rule to prove is the F236 rule at h = 9H/8 for this family. It has not been proved in Lean.

## 4. Six-term route

The six-term route is unchanged: `six_of_witness`, `six_of_divisor` and `seven_of_good_selection` are kept. No forcing mechanism was found this round, so no new six-term lemma was attempted.

## 5. Status, separately

| Item | Status |
|---|---|
| Lean family theorem `seven_rule_27_4` + regression | proved, standard axioms |
| Python coverage (depth-2 menu) | cells 106/602/1332 failure-free but unfinished; 1853 has a realized obstruction, repaired exactly by depth 3 |
| Uniform window theorem | not proved |
| ∀ n, SumOfAtMost 3 7 n | not proved (`seven_upto_B` intact; 1326-cell archive intact) |
| Direct compilation | `lake env lean Proofs.lean`: exit 0, 0 errors |
| Clean Lake build | not achieved; `lake build` still aborts (log duplication, REPORT6) |
