# Progression-based continuation sweep

`progression_sweep.cpp` uses the same forms, geometry, binary masks,
3-adic/5-adic tests, and partition policy as `turbo.cpp`. It changes how
geometric lift candidates are enumerated, not the proof criterion.

For each fixed rectangle, scale, and row, the geometric conditions on
the lift are monotone lower/upper conditions in the integer index j.
Thus the accepted geometric indices are stored as an interval rather
than expanded. The final binary mask still excludes empty candidates.

For a fixed ternary phase use P = 2^(k-i), E = 2^i, d = 3^a, and

    F(j) = 3 E R - j(3 r0^2 - 1) - 6 P j^2 r0 - 4 P^2 j^3.

Because P is a unit modulo 3, F(j) = 0 modulo 3 for all j and
F'(j) = 1 modulo 3. Starting at 0,1,2, each root lifts uniquely at
every digit. If r is a root at precision q, the next root is
r + q*(-F(r)/q mod 3), with the quotient computed modulo 3.
These root prefixes are shared across rows at the same scale.

At full integral precision, for a >= 1, the numerator F(j) -
d(A d^2 P^2 - B) reduces to F(j) + dB modulo 3d, and the roots
of this polynomial are shifted roots of F: j = root(F) - dB
modulo 3d. For a = 0, A = B modulo 3 and integrality is automatic.
At partial precision b < a the row correction vanishes modulo
3^(b+1), so no shift applies. Intersect the three progressions with
the geometric interval and only examine the surviving lift indices.
For the early pruning check, membership and the binary mask are all
that matter, so 64 lifts per progression suffice to see every binary
mask; more lifts repeat exactly since the masks have period 64.

Build and test (from this directory):

    g++ -O3 -std=c++17 progression_sweep.cpp -o progression_sweep
    g++ -O3 -std=c++17 progression_selftest.cpp -o progression_selftest
    ./progression_selftest
    ./turbo 1000 80 audit0.in > old.log
    ./progression_sweep 1000 80 audit0.in > new.log
    cmp old.log new.log

The self-test compares against explicit modular brute force on 3,000
phase/interval cases, containing 383,268 lift indices. The audit-list
comparison covers 494 input rectangles and matched byte for byte,
including its certificates and queue output. Concurrent benchmark
wall time was 4.410s old, 1.551s new (2.84x); these numbers are workload
specific. This remains a computational verifier, not Lean certification.

The continuation starts from the disjoint P rows of `extra_out0.log`
through `extra_out7.log`; `progression_out0.log` through
`progression_out3.log` contain its certificates and residual partitions.

On a busy benchmark of the actual continuation queue `extra_in0`, the
old sweep visited 9,570 boxes in 120.25 seconds; the new sweep visited
10,000 in 24.82 seconds (5.06x visits per second). The old run's 3,268
accepted records exactly matched the corresponding new certificate prefix.
The initial new continuation certified 250,586,697 disjoint cells in
40,890 rectangles. The separate integer-geometry verifier independently
replayed a deterministic mix of the largest accepted rectangles and a
seeded random sample: 399 of 399 put through that replay were accepted.

The initial batch used four workers on the paired residual partitions
(0,4), (1,5), (2,6), and (3,7). Stage 2 balances the residual P records
by round-robin sharding to six workers; its exact C records need no
sampling extrapolation. `run_progression_continuation.sh` repeats that
job. Optional fifth argument `deep` or `deeper` permits deeper ternary
precision, but default was faster in cells certified per second on the
measured continuation prefix. The default has the same mathematical
parameter limits as the original sweep.

For a further continuation, `run_progression_followup.sh INPUT_STAGE
OUTPUT_STAGE BINARY [SECONDS] [WORKERS] [MODE]` waits for complete
partitions and then consumes only their disjoint P records. The
finished certificate union can be recomputed at any time using
`./progression_checkpoint.sh OUTPUT [complement]`. This unions all
accepted rectangles, rather than adding counts, so it remains exact
when including a parallel tilted sweep that overlaps axis rectangles.

The later build also precomputes the p=5 base masks and uses only
64-bit products for the bounded ternary representatives (precision at
most 3^12). The stronger test directly compares 1,000 such cached
p=5 masks against their original numerator calculation in addition
to the independent lift enumeration check. Benchmark comparison of
4,000 later queue visits produced byte-identical complete output.

For deterministic step-for-step replay, use each saved SUMMARY's first
integer as the visit limit and set the time limit high. Wall-time-limited
runs record only the completed C lines and their resumable partition.
The exact cell-count script never counts an incomplete last output line.

Checkpointing defaults to axis rectangles only. To include separately
converted tilted certificates explicitly, pass a third argument
`tilt`: `./progression_checkpoint.sh OUTPUT complement tilt`.
All candidate output records are checked against the original
coordinate bounds before counting. Raw tilted coordinates must not be
treated as axis rectangle coordinates.
