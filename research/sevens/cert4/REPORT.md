# Four-term base by block certificates: pilot, batch, full run

## Encoding (lean/Proofs/BlockCert.lean)

`Cert s L M` means: every set bit `i` of `M` gives `SumOfAtMost 3 s (L + i)`. Only soundness is tracked.

Generic lemmas, all proved for arbitrary inputs (no large literals):

| Lemma | What it gives |
|---|---|
| `cert_pairMask` | Level 2 from any list of index pairs (decoded by `unpack`; any decoding is sound) |
| `cert_win` | A window at offset `d` of two consecutive aligned blocks, via `M₀ ||| M₁ <<< W` then `>>> d` then `&&& (2^W − 1)`. Covers straddling, zero padding and partial blocks |
| `cert_shift` | Base raised by a genuine tetrahedral number `tv j = C(j,3)` raises the level by one |
| `cert_lift` + `liftOK_auto` | OR of shifted parent windows; shift terms are computed by the kernel (`autoTerms`) |
| `BT.Good`, `BT.cert_get` | Binary-tree tables of certified parent literals (logarithmic lookup) |

Structure of a certified high block:
- The untrusted generator writes each high n as `Q(a(n) − i) + m`. Here `a(n)` is the largest index with `Q(a(n)) ≤ n`, and `i ≤ 62`.
- So `m ≤ 3.3·10⁷`. A high block therefore needs only level-3 blocks below that bound, which are shared by every high block. Level-3 blocks in turn need level-2 blocks, built from pair witnesses.
- Each parent block is certified once, as a literal mask in its own declaration. No 248-million-bit global mask is ever built.

The light predicate file `Proofs/SimplexCore.lean` holds the same `Simplex.SumOfAtMost` with minimal imports; `Simplex.lean` re-exports it. This lowers the import floor from 3.83 GB to 0.95 GB.

## Pilot: block [248019763 − 65535, 248019763]

`Tetrahedral.four_pilot_247954228 : ∀ n, 247954228 ≤ n → n ≤ 248019763 → SumOfAtMost 3 4 n`
- axioms: `[propext, Classical.choice, Quot.sound]`
- data: 32 top shifts, 64 level-3 parents, 327 level-2 parents, 112,458 pair witnesses
- single build thread, fresh process per module:

| Module | Wall | Peak RSS | .olean |
|---|---|---|---|
| P2 (327 blocks) | 86.6 s | 2463 MB | 5.6 MB |
| P3 chunks (4 × 16 blocks) | 14.9–18.9 s each | ≤ 1827 MB | 0.2 MB each |
| P3 tree | 3.1 s | 1501 MB | 1.2 MB |
| Top | 2.0 s | 916 MB | 43 KB |

Generated input: P2 6.1 MB, P3 1.1 MB.

**Fix found by the pilot.** A list table (`List.lookup` over 327 literals) cost 4.37 GB and 21.5 s for one level-3 block. Replacing it with a binary-tree table brought this to 1.66 GB and 3.1 s.

## Failure detection (`failtest.py`, `lean/Proofs/Cert4/FailTest.lean`)

- **(a)** Level-2 block 300: the literal keeps bit 19,662,825, whose sole witness pair (70, 491) was deleted from the code. Result: `decide proved that the proposition is false` (rejected).
- **(b)** Top block with its last shift removed (the simulation confirms coverage is then incomplete). Result: kernel rejection.

Every bit of the pilot top block had at least 3 derivations. So no single witness there is a sole support, and isolated-bit tests were done where isolation exists.

## Batch: 16 adjacent top blocks ending at B

- 322 distinct level-3 parents, out of 930 references (reuse ×2.9); 408 level-2 parents.
- P2: 101 s, 2620 MB peak.
- P3: 21 chunks of 12.6–19.9 s each, ≤ 1860 MB.
- Top: all 16 blocks in 2.6 s.

**Scaling.** Parents are bounded by the remainder ceiling (≤ 3.3·10⁷): about 500 blocks per level in total, independent of the number of top blocks. Projected cost was about 25–35 min.

## Full run: [1997620, 248019763] (3,754 top blocks)

- Data: 427 level-3 parents, 503 level-2 parents, 149,863 pair witnesses; 95 modules, 39 MB of source, 101 MB of .olean.
- **Total wall 958 s** (one build thread); **max peak RSS 2026 MB**.
- `Tetrahedral.four_full : ∀ n, 1997620 ≤ n → n ≤ 248019763 → SumOfAtMost 3 4 n`
  - axioms `[propext, Classical.choice, Quot.sound]`.

Generated files are not committed; they are reproducible with `python3 emit_full.py` then `./build_full.sh`.

## Endpoint bookkeeping

| Quantity | Value |
|---|---|
| N* | 600000000000000000000000000 |
| reach(B − 1) | 599853053206057509742149012 |
| reach(B) | 600034713267865034226469569 |

`reach(B−1) < N* − 1 ≤ reach(B)` holds.

Extension constants: a = 22257, 1917205, 1532648420, reaching
- 1837838050819 (five terms),
- 1174505589742629639 (six terms),
- 600034713267865034226469569 (seven terms).

## Assembly (lean/Proofs/SevenBridge.lean): compiled

- `Tetrahedral.four_upto_B : ∀ n, 343868 ≤ n → n ≤ 248019763 → SumOfAtMost 3 4 n`
  - combines the existing `four_base` with `four_full`.
- **`Tetrahedral.seven_below_6e26 : ∀ n, n < 6 * 10 ^ 26 → SumOfAtMost 3 7 n`**
  - unconditional; axioms `[propext, Classical.choice, Quot.sound]`.
- **`Tetrahedral.seven_all_of_splitPrime : SplitPrimeHyp → ∀ n, SumOfAtMost 3 7 n`**
  - axioms `[propext, Classical.choice, Quot.sound]`.
  - `SplitPrimeHyp`: for every n ≥ 6·10²⁶ that is not a single tetrahedral number, there is a prime p = 2m+1 ≥ 5 with `4n ≤ p³`, `113p³ ≤ 648n`, and three distinct roots of x³ − x ≡ 6n (mod p).
  - That GRH implies `SplitPrimeHyp` is a **paper** result (research/sevens/grh/grh_bridge.md, via Grenié–Molteni Thm 1.1); it is not formalised.
- **Measured cost:** SevenBridge took 6.7 s with a **peak RSS of 4362 MB**. The cause is the full-Mathlib import floor (≈ 3.9 GB) of `SevenRange`/`VietaSeven`; the file does no heavy checking. All certificate checking stayed ≤ 2026 MB. The `SevenRange` base bitmask (2·10⁶, inherited) also sits on the Mathlib floor.
  - Fix if needed: move `extend`, `four_base` and `seven_of_prime` onto light imports.
- **Build requirement.** SevenBridge depends on the generated (uncommitted) `lean/Proofs/Cert4/` files: run `python3 research/sevens/cert4/emit_full.py`, then `build_full.sh`. It is therefore not imported by `Proofs.lean`.
