# Seven-term normalized band coverage checkpoint

This is a research backup, not an all-integer seven-term theorem and not
a Lean formalization. No files outside this directory were changed.
The cumulative computational certificate uses a fixed grid of
15,032,385,536 cells on (r0/h, n/h^3) in [0,2) x [1,8), with grid denominator
32768. Its proofs apply to every dyadic h >= 2^26. See RESULT.txt and
REMAINING.txt for the exact core-checkpoint union and complement.
Do not interpret the uncertified cells as nonrepresentable integers.

## Replay the exact counts

The ordered archive chunks are normal binary files. Concatenate and extract:

    cat chunks/checkpoint_data.tar.gz.part-* > checkpoint_data.tar.gz
    sha256sum -c SHA256.txt
    tar -xzf checkpoint_data.tar.gz
    python3 src/union_count.py data/baseline.log data/prior_accepted.log data/accepted_this_round.log
    python3 src/complement.py data/baseline.log data/prior_accepted.log data/accepted_this_round.log > recomputed_open.txt
    cmp data/remaining_cells.txt recomputed_open.txt

The .log files use C lines for entire accepted rectangles and never credit
pending boxes or centre-only diagnostic runs. Compile any C++ verifier with
g++ -O3 -std=c++17. The source takes (box budget, seconds, file containing
four integer bounds per line). For example:

    g++ -O3 -std=c++17 src/turbo.cpp -o turbo
    awk '$1=="C"{print $2,$3,$4,$5}' data/accepted_this_round.log > candidate_boxes.txt
    ./turbo 10000000 86400 candidate_boxes.txt > replay.log

Replay sources and arithmetic tests are included, but the transcript is not
a stand-alone Lean certificate. In the independent axis geometry replay,
1,976 targeted or deterministically sampled accepted rectangles were all
reproduced; the exact candidate bounds in that replay use integer binary
search rather than floating-point candidate seeds. The arithmetic uses
the same sound local rules in both runs. Proof coverage comes from the
certificate calculation, not from extrapolating the diagnostic sample.

## Why some boxes are open

Of the 80 largest open rectangles profiled before this pass, none passed
as a whole, but 66 passed at the exact normalized centre when every
required residue class was checked. Of 21 unresolved centre points
across the two diagnostic groups, deeper checks cleared 17. The other
four were not proved to be failures of the frozen selector. In one
stubborn phase the necessary-filter audit could not eliminate every
shot. That does not prove a bounded representation exists.

## Exact compression for the next checker

For the ternary exponent a >= 1, set d=3^a, p=h/2^i, E=2^i, and write

    F(j)=3 E R - j(3 r0^2-1) - 6 p j^2 r0 - 4 p^2 j^3.
    3 d M = F(j) - d(A d^2 p^2 - B).

For j and j' in the same class mod 3, F(j')-F(j) is (j'-j) times
a factor congruent to 1 mod 3. Thus F(j)/3 on each fixed j mod 3
branch is a bijection modulo 3^a as j ranges modulo 3^(a+1) in that
branch. The A term vanishes modulo 3^(a+1); integrality is exactly
F(j)+d B = 0 modulo 3^(a+1), depending on the row only through B mod 3.
For each fixed arithmetic state and scale there are three progressions
per B group. Intersect these with the geometric lift interval instead
of expanding all integer lifts. src/lift_classes.py rechecks this
against exact brute force in 3,000 deterministic seeded test cases.
This is prototype work: the fast sweep does not yet use this inversion.

## Lean work still required

The intended formalization separates (1) the tetrahedral pair identity and
index bounds, (2) soundness of the local tests and the specific regular
ternary forms, (3) the periodic residue and rectangle verifier, and
(4) checked coverage of the entire tail and its overlap with the finite
theorem. The finite theorem alone does not close the tail. No new Lean
axiom, placeholder, or unchecked native decision is proposed here.
