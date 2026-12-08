# Optional 7-adic extension

The additional six diagonal forms are (1,1,21), (3,3,7), (3,7,7),
(1,9,21), (1,21,21), and (3,7,63), rows 43, 104, 189, 198, 305,
and 419 in Table 1 of
[Doyle–Muskat–Pehlivan–Williams](https://math.colgate.edu/~integers/t45/t45.pdf).
Their regularity is also recorded in that paper's Table 3.
Their coefficient sums are at most 73, within the original ≤193
bound for the geometric correction. The scale bound remains i≤20.
The new forms are not run through the smooth branch.

For any ternary phase of depth b≥1, the phase period for k is
2·3^b, so k modulo 3 is fixed. Because the multiplicative order
of 2 modulo 7 is 3, the value p=2^(k-i) modulo 7 is fixed too.
For each eligible progression lift, test the 49 possibilities for
(r0,R) mod 7 by the exact scaled quotient formula (with 3d a
unit modulo 7). The certifier accepts a residue only if the
form represents it mod 7 using a unit coefficient and nonzero
coordinate; lifting the coordinate by Hensel proves every lift
of that residue. This is a sufficient test, not a claim that the
other residues always fail over the 7-adic integers.

The p=7 reduction removes a binary mask bit only when the union
of available shots covers that bit for every one of the 49 phase
pairs. It is safe to do this after the p=5 all-phases reduction;
this does not assume independence of underlying phase parameters.

Build:
    g++ -O3 -std=c++17 progression_seven_experiment.cpp -o progression_seven
    ./progression_seven VISITS SECONDS BOX_INPUT seven

On a common 5,000-visit Stage-3 queue prefix the default
accepted 2,197,841 cells in 17.273 CPU seconds and the p=7
catalogue accepted 3,343,214 in 18.269, +44% area/CPU.
On a later repeated match the p=7 run reproduced the same count.
The exploratory p7+wide row122 cap mode is not used by Stage 4.

The independent audit implementation `progression_p7_audit.cpp`
uses no floating geometric seeds, computes exact lift endpoints
by monotone bisection, tests the literal ternary numerator at
each candidate lift, and uses literal p7 quotient calculations
rather than the optimized p7 table. It replayed 343 out of 343
stratified p7 certificates (largest plus deterministic sample).

The separate trial run under progression_p7_trial overlaps Stage 3,
so use exact union, not the sum of those counts. The production
Stage 4 consumes only disjoint P records from Stage 3.
