# Lean catch-up: first uniform slice and the progression iterator

This checkpoint does **not** Lean-certify the full computational sweep.

Build from the repository's lean directory using the pinned toolchain:

    lake build Proofs.Uniform.SingletonProgressions Proofs.Uniform.CoverageStrips

- SingletonProgressions.lean implements the base-three root recurrence,
  proves its canonical bounds, proves that all eligible singleton lifts
  lie in precisely the three progressions, and proves sound and complete
  enumeration inside a geometric interval. The result is exact for every
  ternary depth and for negative as well as positive lift indices.
- CoveragePilot.lean proves existence and uniqueness of the even canonical
  root and kernel-checks a 19-by-32 subrectangle from the new checkpoint.
  It also proves a reusable equal-centre row for endpoint certificates.
- CoverageStrips.lean kernel-checks a family of original-grid strips for
  every dyadic h >= 2^26, with Legendre and the three pair identities.
  The two disjoint strip families have 369,793 and 3,150,961 cells.
  Their exact sum of 3,520,754 is reduced inside Lean. There are no
  added axioms, placeholders, or native_decide calls.

The paper/software checkpoint before this sweep covers 84.1013551024454%
of the normalized grid. Of the 3,520,754 independently Lean-covered cells,
2,335,685 are also in that earlier checkpoint. The overlap is a comparison
of two explicit cell sets, not a Lean theorem about the external archive.
Run lean_strip_overlap.py on that checkpoint's four accepted logs to
reproduce the exact overlap; its inputs are accepted rectangle logs in the
original coordinates, not raw tilted coordinates.

The production C++ iterator remains a separately tested implementation,
not extracted verified Lean code. Its 3,000-case residue test and exact
rectangle replays supplement, but do not replace, the mathematical proof.
The next formal coverage task is adding the other quadratic forms and
verifying the residue-branch certificate for their combined geometry.

## Parity-based box improvements

CoverageBound112.lean also kernel-checks four widened coordinate caps,
conditional on ordinary three-square representability of the relevant norm:

- (1,1,2), M even: 3g²/2. All coordinates of a representation of 2M
  are even; place the largest coordinate in the slot 2z.
- (1,2,2), M = 0 or 3 mod 4: 3g². All the ordinary coordinates have
  the same parity. Put the smallest in the weight-one slot and use
  (u+v)/2 and (u−v)/2 for the other two slots.
- (1,1,4), 4 divides M: 2g². Place the largest even coordinate in
  the weight-four slot and halve it.
- (1,4,4), 4 divides M: 3g². Place the two largest even coordinates
  in the weight-four slots and halve them.

These are representation lemmas, not yet a Lean replay of the C++
selection algorithm. The optional progression_parity_boxes.cpp enables
the new branches through the binary masks. Its 5,000-visit benchmark
accepted 4,732,453 cells, compared to 2,197,841 for the unchanged
three-progression sweep over the same queue prefix, at comparable CPU
time. These are exploratory comparative measurements, not additive
coverage counts.

Build the widened-bound lemmas with:

    lake build Proofs.Uniform.CoverageBound112
