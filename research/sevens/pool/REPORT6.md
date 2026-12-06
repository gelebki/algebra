# Prime-pool second moment: 99% on original integers, and what a fixed pool cannot reach

All results below are kernel-checked unless marked *computation*. Axioms are [propext, Classical.choice,
Quot.sound], with no sorry, admit or native_decide. `Proofs.lean` loads everything. Sampled rates, exact counts
and Lean theorems are kept separate.

## Lean theorems

**Construction.** In `PoolCore`, write `D = BE` with `E = 2^e`, and let `v` be the dyadic root mod `E`. Set
`S = (n − Q(2v))/E` and `k_j = 2(v + jE)` for `j < 3B`. Use the equal centre `H = pE` with `19B ≤ 4p ≤ 21B`, and
let `m = (S − C_j)/p − H² + 1`. A certificate exists when `p | S − C_j` and `(m mod 8)` is in `{1,2,3,5,6}`.
- `pool_witness`: that certificate gives seven terms.
- `good_count`: exactly `15B/8` indices `j` are mod-8 safe.
- `fiber_le_three`: each residue has at most 3 preimages `j`, via a cubic over `ZMod p`.
- `pool_row`: so each row `(v, s)` has a certified residue set of size `L = 5B/8` mod `p`.

**Second moment.** `SecondMoment.pool_second_moment` (renamed from `second_moment`, which clashed with
`Proofs.AlmostSeven`) is the weighted Cauchy–Schwarz bound
`(tL(M−U))² ≤ (M·tL[U+(t−1)L] + U²[tL+t(t−1)L²]) · #certified`.
It uses `period_single` and `period_pair` (CRT pair counts). `Pool99.pool99` turns this into a multiplicative 99%
bound on any interval `[lo, hi]` inside a band, with row tails included.

**Narrow interval.** `Narrow99.narrow99`: for every `i ≥ 18`, with `D = 2^i`,
`99·(207D³ − 5D + 1 − 189D³) ≤ 100·#{n ∈ [189D³, 207D³ − 5D] : n is a sum of at most seven tetrahedral numbers}`.
- Fixed pool: the first 800 primes above 155648 (155653 … 165443), certified by trial division.
- Parameters: `B = 32768`, `t = 800`, `U = 172032`.

**Broad band.** `Broad99.broad99`: for every `k ≥ 19`, with `g = 2^k`,
`99·350g³ ≤ 100·#{n ∈ [50g³, 400g³) : n is a sum of at most seven tetrahedral numbers}`.
This covers at least 99% of **all** integers in `[50g³, 400g³)` for every dyadic `g ≥ 2^19`.
- The band is split into 350 slices `[ag³, (a+1)g³)`, one theorem each (`Cert/Slices0..6`), joined by
  `band_split` and `slices_all`.
- Each slice uses `B` = the largest multiple of 8 with `192B³ ≤ a·65536³` and `(a+1)·65536³ ≤ 206B³`, so `B`
  runs over 41848 … 83624.
- Each slice uses 800 primes from `bigP`: 16552 primes in 198779 … 407807, each certified by trial division
  against `smallP`.

*Computation* (`check.py`):
- Narrow: margin 99.083% at `i = 18`.
- Broad: weakest slice is `a = 399`, `B = 83624`, at 99.0751%; the largest per-slice `M` threshold is 2.26·10¹⁴,
  below `2^51`.

## Obstruction: what a fixed prime pool cannot reach (`PoolObstruction.lean`)

This is an obstruction to the construction, not to seven tetrahedral terms.

- `equal_centre_forces`: if `n = Q(k) + 6Q(H) + H·M` and `p | H`, then `n ≡ Q(k) (mod p)`. The reason is
  `6Q(H) = H³ − H ≡ 0` mod `H`. Every `pool_witness` certificate has this shape with `H = pE`.
- `tet_misses`: for a prime `p ≥ 5`, some residue `c < p` is never `Q(k) mod p`. The proof uses two facts:
  - `Q` is `p`-periodic mod `p` (`tet_period`, `tet_reduce`);
  - `Q(0) ≡ Q(1) ≡ 0`, so the image has at most `p − 1` values.

  *Computation:* for the narrow pool primes, the image has size about `2p/3`; exactly 1/3 of residues are
  missed.
- `pool_defeated`: for any finite set `P` of primes `≥ 5`, there are residues `c_p` such that:
  - no `n` with `n ≡ c_p (mod p)` for all `p ∈ P` has an equal-centre certificate at any scale divisible by a
    prime of `P`;
  - every interval of length `≥ ∏P` contains such an `n` (CRT).
- `narrow_pool_defeated`: for every `i ≥ 4800`, the band `[189D³, 207D³ − 5D]` contains an `n` that the
  narrow99 pool cannot certify.
  - Size condition used: `∏ poolN ≤ 2^(18·800) ≤ 18D³ − 5D`.
  - *Computation:* `log₂ ∏ poolN = 13833.7`, so `∏ ≈ 10^4164`. The least `i` with band length `≥ ∏` is 4610.
  - Below that scale the CRT class need not meet the band. The product is not small, and nothing is claimed
    there.
- Broad pools (*computation*): every slice pool has primes `< 2^19`, so `∏ < 2^15200`. The same argument gives
  defeated integers in a slice once `g³ ≥ 2^15200`, i.e. `k ≥ 5067`. This is not instantiated in Lean.
- Density (corrected in REPORT7): the fully defeated set is a union of residue classes modulo the fixed
  product `P = ∏ poolN`, so it has **positive** density. A single class has density `1/P`. The union over the
  `∏(p − |Q mod p|)` defeated classes has density about `(1/3)^800 ≈ 10^−382` (*computation*). That is consistent
  with 99%, but it is a positive proportion: a fixed pool misses a positive-density set, not a density-zero one.

## Mixed-centre test on the REPORT5 survivor family

**Family.** Blind for the old selector, `n ≡ 2,3 (mod 5)`, and failing both `81D/16` and `5D` equal centres.
`no_equal_centre_mod5` and `survivor_i*_not_equal` prove in Lean that no equal-centre certificate exists at any
scale divisible by 5, because `Q mod 5 ∈ {0,1,4}`.

**Rule.** Use `six_of_witness` with centres `h − b, h, h + b` at `h = 5D`. The parameters are:
- `k = 2(u₀ + jD)`, using the dyadic root `u₀`;
- `b = βD/4`, signed `u`, and `d`;
- then `r = n − Q(k) = 6Q(h) + h(2b² + 2u² + 2d² + y²) + 4bud`.

`mixed_mod` shows that `r ≡ 4bud (mod h)`. Mod 5 the rule therefore needs `βud ≡ (n − Q(k))/D`, not
`n ≡ Q(k)`, so success does not require `n` to lie in the cubic image.

**Lean (`seven_of_mixed`).** Four of the five REPORT5 representatives are certified at `h = 5D`, the very scale
the equal-centre rule cannot use:

| i | n | k | b | d | y | u |
|---|---|---|---|---|---|---|
| 8 | 3209782758 | 1628 | 64 | 2 | 547 | 2 |
| 10 | 218188836558 | 2028 | 2304 | 12 | 2347 | −48 |
| 12 | 13865864127523 | 26630 | 6144 | 13 | 5332 | −19 |
| 16 | 56483119095205962 | 22148 | 180224 | 57 | 5630 | 39 |

**Computation** (`mix.py`, `mix2.py`, `mix3.py`), on random survivors:

| i | survivors sampled | box A: `j<6`, `β≤8`, `\|u\|, d ≤ 12` | box B: `j<10`, `β<20`, `\|u\|, d ≤ 40` (60 at i=8) |
|---|---|---|---|
| 6 | 300 | 246 certified | 300 certified |
| 8 | 100 | 38 certified | 100 certified |

The box B counts include the box A successes.

**Exact obstruction to the proposed repair (computation).** For the i = 20 representative
`233405463502471701453`, no witness exists in the box `j < 10`, `β < 20`, `|u|, d ≤ 400`.

The mechanism is that the rule ends in a single free square. After `(j, β, u, d)` are fixed, success needs
`(R − βD·ud)/(5D) − 2b² − 2u² − 2d²` to be a perfect square `y² ≤ h²`.
- That quantity has size about `D²`.
- A box with a fixed number of parameters therefore succeeds with expected count about `#box/D`, which tends
  to 0.
- So **no uniform subclass theorem follows from a bounded mixed-centre box.**

A uniform version would have to let `u` and `d` range up to about `D`. It then becomes a representation problem
for the ternary form `10u² + βud + 10d² + 5y²` with the congruence `βud ≡ c (mod 5)`. That is not attempted here.

## Scoreboard

| Item | Result |
|---|---|
| Broad-band Lean coverage | **new**: ≥ 99% of all of `[50g³, 400g³)` for every dyadic `g ≥ 2^19` (`broad99`) |
| Narrow-interval Lean coverage | **new**: ≥ 99% of `[189D³, 207D³ − 5D]` for every `D = 2^i`, `i ≥ 18` (`narrow99`) |
| Recovery on the old blind progressions | **unchanged**: one-eighth (`seven_count_blind_explicit`, REPORT5) |
| Mixed-centre recovery on the REPORT5 survivors | 4 representatives in Lean; sampled 300/300 (i=6) and 100/100 (i=8); no uniform theorem |
| Complete SixScale families | **unchanged**: 0 of 5 |
