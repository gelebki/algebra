# Adaptive proof coverage: full-band sweep

This is a deterministic computational certificate generator, not a Lean theorem and not a proof of full coverage. Its mathematical inputs are the regular diagonal forms from Table 1 of https://math.colgate.edu/~integers/t45/t45.pdf and the standard local-to-global definition of regularity.

Build and replay:
  g++ -O3 -std=c++17 global_sweep.cpp -o global_sweep
  g++ -O3 -std=c++17 global_sweep5.cpp -o global_sweep5
  ./global_sweep 500000 0 > global_sweep_500k.log
  ./global_sweep5 35000 0 > global_sweep5.log
  python3 union_count.py global_sweep_500k.log global_sweep5.log

Each C line lists rho_L rho_U nu_L nu_U grid_denominator. Here rho = r0/h for the unique even singleton root modulo 2h, and nu = n/h^3. A line certifies the entire half-open rectangle, all arithmetic states, and every dyadic h >= 2^25. Larger adaptive runs were not needed for this deliverable. A pending box is neither a failure nor counted as covered.

The exact union has normalized grid area 8347996160 of 15032385536, i.e. 55.533409118652344%. At h=2^30, this is 4812292146619690432677806080 integers of 8665580274997661924293869568. The uniform percentage is exact: each horizontal endpoint is on a grid dividing h/2, so the number of even roots per half-open horizontal interval is exact; likewise each vertical interval has length an integer multiple of h, so for each root, the number of matching integers n is exactly its interval length divided by h.

Correctness sketch.
  For h=2^k, p=h/2^i, g=d p, r=r0+2p j, n=Q(r0)+h R, let (a,b,c) denote the row, A=a^3+b^3+c^3 and B=a+b+c. Then
     3d M = 3*2^i R - j(3r0^2-1) - 6 p j^2 r0 - 4 p^2 j^3 - d(A d^2 p^2-B).
  Every accepted shot guarantees 0 <= M <= min(a,b,c)^3 g^2. The exact geometric inequalities use a positive slack of at least 10^-12 in the upper bound for nu. Because r/h <= 4, g/h <= 2 and B <= 193, the omitted correction is <= (2B+2)/(3h^2) < 10^-12 at h >= 2^25. This cutoff also makes p divisible by 64 at i <= 19, as used in the binary reduction. The representative exponents k=30..47 are the full set of residue classes at the first ternary level, not a lower bound in the argument.
  At each prime the sufficient local tests are obtained by varying a unit coordinate (odd squares fill 1 mod 8), or first factoring a common prime square out of the norm. Primes not dividing the determinant are automatic in dimension three over odd residue fields. For smooth 2,3 forms the arithmetic recursion splits each unresolved ternary class into 27 refinements; the second generator also considers extra forms at the prime 5 and exhausts their residues when using them. Regularity converts a certificate at each prime into an integral solution. The coordinate cap turns that solution into three admissible tetrahedral pairs and one singleton.
  Cbrt is only a candidate-enumeration shortcut. A missed candidate can cause an unnecessary open box, but cannot create a false certificate; every accepted bound is checked with exact integers.

This does not establish how much lies outside the earlier Lean 99% density theorem. It does not certify the unclosed 44.466590881347656% of the band.
