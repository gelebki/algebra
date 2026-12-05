# Overnight round: Legendre in Lean, unconditional certificates, sound classifier — PARTIAL

**Completion condition (`∀ n, Simplex.SumOfAtMost 3 7 n`) is NOT met.** This is a partial checkpoint.

## What is now kernel-checked (standard axioms only: propext, Classical.choice, Quot.sound)

| Theorem | File | Content |
|---|---|---|
| `ThreeSquares.legendre` | `lean/Proofs/ThreeSquares/Legendre.lean` | `(∀ e l, n ≠ 4^e(8l+7)) → ∃ a b c, a²+b²+c² = n` |
| `Tetrahedral.rep236`, `seven_of_236` | `lean/Proofs/Form236.lean` | three squares with `m % 3 ≠ 1` ⇒ `m = 2x²+3y²+6z²`; seven-term certificate with centres 2h, 3h, 6h, `m ≤ 8h²` |
| `seven_A`, `seven_B`, `seven_236`, `seven_112`, `seven_122` | `lean/Proofs/Unconditional.lean` | the five certificate types, with only `NotExc m` (resp. `NotExc (2m)`) as the residue hypothesis |
| `Tetrahedral.seven_upto_B` (pre-existing) | `lean/Proofs/SevenBridge.lean` | every `n ≤ 600034713267865034226469569` |

**Legendre proof.** Ankeny's argument, already in the repo for `m ≡ 3 (mod 8)` with auxiliary coefficient `2q`, is rerun with coefficient `a = q` for squarefree `m ≡ 1, 2 (mod 4)`:
- **Choice of q.** Dirichlet gives a prime `q ≡ c (mod 4m)`:
  - `c = 2m − 1` for `m ≡ 1 (mod 4)`;
  - `c = m − 1` for `m = 2m'`, where `q mod 8` then fixes `(2/q) = (−1/m')`.
- **Consequences.** `m ∣ q+1`, and `−m` is a square mod `q` by reciprocity.
- **Lattice step.** Minkowski on `R² + (qx² + 2bxy + cy²)` with `b² + m = qc` gives the value `m`.
- **Two-squares step.** `N = m − R²` satisfies `qN = A² + my²`, so `N` is a sum of two squares by descent.
- **General n.** Stripping 4s and the squarefree decomposition finish the proof.
- **Build.** Compile 29 s, peak 4.2 GB, single thread.

**Consequence.** Every "paper Legendre" dependency of earlier rounds is discharged: the 6/5 lemma, L112, (2,3,6), and the first branch of L122. The only paper item left is the L122 branch `m ≡ 1, 2 (mod 4)`, which uses the U-rotation. Measured on random n at a = 30, it costs little:

| depth | paper lemmas, fail rate (n mod 4 = 0,1,2,3) | Lean lemmas, fail rate |
|---|---|---|
| 0 | 0, .079, .069, .063 | 0, .083, .072, .070 |
| 1 | 0, .036, .033, .040 | 0, .043, .039, .047 |
| 2 | 0, .020, .018, .020 | 0, .023, .024, .023 |

(`cmp3.py`, 1200 samples per depth.)

## sq_status bug (first priority) — fixed

- **Old bug.** `intervals.py`'s stripping loop stopped at modulus 64 and then read `k % 8`. This classified 448 (s3) and 896 (s112) mod 256 as definite when the true status is undetermined.
- **New classifier.** `classify.py` is a sound classifier: strip 4s while the residue is known, and treat 0 separately. It was cross-checked exhaustively for s ≤ 12. Both cases are kept as asserted regressions.
- **New interval checker.** `intervals2.py` computes the period from the actual menu as `L = lcm(3·2^8·h)`, asserts every divisibility, and adds the forms (2,3,6) and L112.
- **Regression classes** (H = 2³⁰):

| Class | Old menu | With L112 + (2,3,6) |
|---|---|---|
| 2137837048427698181359836785788 | needs depth 3 | gap-free at depth 2 |
| 4021491305994704981952348843532 | needs depth 3 | gap-free at depth 0 |
| 2784041027784245409005998191256 | gaps until depth 3 | gap-free at depth 2 |

## Why the tail is still open

1. **Literature.** Brady (arXiv:1509.04316), Theorem 2, applies to Q(t) (a=1, b=c=0, p=3). It proves that seven values suffice for all n above an *effective* constant. The method is Linnik's: powers q = 3^k and several diagonal ternary forms. The explicit constant obtained in the octahedral case is e^(10^7); nothing near B ≈ 6·10^26 is available, so there is no feasible finite bridge on that route.
2. **The centre-pair route (this project).** Every certificate is now formal, but each fixed finite menu is defeated by explicit residue classes (REPORT.md §4, REPORT3.md §3). Failure rates decrease about 2× per extra depth for n ≢ 0 (mod 4) and fall to 0 in the samples for 4 | n. Depth is bounded by a, because centres must be integers. So no finite scale-independent cover has been found.

## First open quantified lemma

> For every `n > B` there exist `h, w, m` and one of the five certificate types in `Unconditional.lean` whose hypotheses hold.

Equivalently: a scale-uniform cover of every band `512H³ ≤ n < 4096H³`, H = 2^a, a ≥ 26, for all four classes mod 4.

## Exact next experiments

- **Class 4 | n first.** Run the decision-tree cell certificate of REPORT3 §5 on `[756,1117]H³` with the corrected classifier and the formal lemma set. Over-approximate the three roots' free bits as independent; that is safe for coverage.
- **Then the gap-free t-ranges for 4 | n.** For the classes n ≢ 0 (mod 4), the sampled failure rates are 2–5%, and fixed finite menus have been shown to fail on residue classes. These classes therefore need a new idea: a certificate type with a chaining or class-certain property (κ ≥ 36), or Watson-type moduli.
