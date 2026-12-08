# Lean catch-up status (takeover of the coverage branch)

**Lean-proved coverage of the normalized grid (15,032,385,536 cells): 3,520,754 cells = 0.02342%.** These are
`Proofs.Uniform.CoverageStrips` (equal-centre row, Legendre in Lean). The computational ledger reaches
84.1013551024454% in the repo archives (replayed exactly). The 93.39%, 94.90% and 99.9220% (Kim's 39 forms, arXiv 2007.05017) checkpoints are not in the repo.

Separate and not additive: `Tetrahedral.broad99` (Lean) proves that at least 99% of the integers in
`[50g³, 400g³)` are sums of seven tetrahedral numbers for every `g = 2^k ≥ 2^19`. It is a counting theorem and does
not identify which integers.

Built and axiom-checked (propext, Classical.choice, Quot.sound only):
- ThreeSquares.legendre, CoverageStrips (strip_sound, shifted_strip, counts), SingletonProgressions,
  CoveragePilot, CoverageBound112, HarmonicBox, NaturalBoxClosure, NaturalBoxSelectorSound.

New in this takeover: `Proofs/Uniform/WideCaps.lean`. These are the widened caps that `turbo.cpp` and
`progression_sweep.cpp` use (`f1`: cap 6/5, `M ≢ 1 mod 3`) and that previously had no proof:
- cap111: `5M ≤ 6g²`, `M ≢ 1 (mod 3)`, `M = X² + Y² + Z²` ⇒ a representation with all `|coords| ≤ g`, with the same
  parities. The proof is a denominator-3 reflection along `(1, ±1, ±1)`.
- cap122 / cap114 / cap144: the corresponding row witnesses for `(1,2,2)`, `(1,1,4)` (needs `M ≢ 3 mod 8`) and
  `(1,4,4)` (needs `M ≡ 0, 1 mod 4`).

- cap122_two (the `f2` cap): `M ≤ 2g²`, `M ≡ 2 (mod 3)` ⇒ a `(1,2,2)` witness with `|x| ≤ g`, `|y|, |z| ≤ 2g`.
  - Two of the four reflection sign choices are admissible mod 3, and one of them pulls the parity-distinct
    coordinate inside `[-g, g]`.
  - Also checked by brute force for every `g ≤ 300` (`src/capcheck.c`).

All widened caps used by the C++ certifier now have Lean proofs. Without the mod-3 condition the 6/5 cap is false:
for example `g = 14`, `M = 235`.

The other 85 forms of the 90-form table rely on regularity (Doyle–Muskat–Pehlivan–Williams, Table 1). They have no
Lean proofs, so any cell whose certificate uses them is not yet Lean-provable.
