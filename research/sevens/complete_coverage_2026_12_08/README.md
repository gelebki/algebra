# Seven tetrahedral numbers: complete computational band coverage

The accepted rectangles cover the entire half-open normalized region
`[0,2) × [1,8)` on the grid with denominator 32,768: **15,032,385,536
out of 15,032,385,536 cells**. The C++ certificate is uniform for all
dyadic `h = 2^k` with `k ≥ 26`. It is not a finite scan of integers
and is not a Lean replay of the band.

## What closed the gap

The previous checkpoint left 11,726,931 cells. A continuation with the old
menu closed 2,783,889; square transfers and six restored entries from the
regular catalogue closed the last 8,943,042. The menu gained 69 new
restricted forms and six regular forms; 26 existing odd-regular forms
also gained admissible residues. A certificate generator derives the
1,226 new binary residue rules. The separate mask checker verifies each
rule's coordinate identity and all compatible binary residue classes.

Let the target diagonal form be `F` and the published source form be
`G`. If positive powers of two `D,N,s_i` satisfy
`D F(s_1 x,s_2 y,s_3 z) = N G(x,y,z)`, a representation by `G`
at `T = D M/N` gives a representation by `F` at `M`.
At every odd prime, division by the multipliers is legal over the local
integers, so the existing local tests for `F,M` transfer to `G,T`.
At 2, every compatible class of `T` modulo 64 is checked separately;
an odd-regular source is used only when `T` is odd. The zero norm
is represented by zero coordinates. For example,
`2x² + 3(2z)² + 4y² = 2(x² + 2y² + 6z²)`.
A transferred form is **not** asserted to be regular.

Sources: [Doyle, Muskat and Pehlivan, Table 1](https://math.colgate.edu/~integers/t45/t45.pdf);
[Kim, regular catalogue](https://arxiv.org/abs/2204.08018);
[Kim, odd-regular Theorems 4.10 and 5.8](https://arxiv.org/abs/2007.05017).
No unproved candidate from the odd-regular table is used.

## Why the coverage is uniform

Use `Q(x) = (x³−x)/6`, allowing zero. For any target `n` in the
band `[h³,8h³)`, choose the unique even singleton root
`r0 ∈ [0,2h)` with `Q(r0) ≡ n (mod h)`. Indeed, the difference
`Q(2u)−Q(2v)=(u−v)(4(u²+uv+v²)−1)/3` has the same 2-adic
valuation as `u−v` when `u ≠ v`. Write `n=Q(r0)+hR`.
The rectangle containing `(r0/h,n/h³)` supplies admissible shots
for every arithmetic state, not just for a representative value of n.

For a shot `p=h/2^i`, `g=3^a p`, `r=r0+2p j`, and quadratic
row `F(x,y,z)=a₁x²+a₂y²+a₃z²`, put
`M=(n−Q(r)−2 Σ Q(a_l g))/g`. The rectangle checker
bounds `M` with exact integer inequalities and certifies its
integrality and local conditions through finite residue checks.
At `i≤20, k≥26`, `p` is divisible by 64. Odd moduli use finite
periods of powers of two, not a bound on k. The default cap is
`M≤min(a_l)³g²`, which forces `|x_l|≤a_l g`; the inherited
parity and reflection caps are documented separately. Finally
`Q(a_l g+x_l)+Q(a_l g−x_l)=2Q(a_l g)+a_l g x_l²`.
The three pairs and singleton give at most seven tetrahedral numbers.

## Finite overlap and status

The dyadic bands meeting at `8^(k+1)` start at
`8^26 = 302231454903657293676544`. The existing Lean theorem
`Tetrahedral.NaturalBox.FiniteProof.seven_upto_B` covers n through
`600034713267865034226469569`. The supplied Lean assembly
`seven_all_of_verified_bands` checks the overlap and reduces the
all-n theorem to band coverage. Its only reported axioms are the three
standard Lean axioms. The abstract square transfer also compiles.

Thus there is a complete **computer-assisted route to seven for all n**,
using the published quadratic-form theorems and the rectangle verifier.
The remaining formal job is a kernel-checkable certificate for the
band, including the applicable regularity inputs. This is not a
claim of five or six terms for every n.

## Replay

The replay requires GNU C++17 and Python 3.

`bash replay.sh` compiles the independent rectangle verifier (exact
geometry and literal lifts), checks the frozen union, and replays all
89,585 new rectangles; it compares the exact accepted rectangle
multisets, not just the areas. Pass `all` as its sole argument to
replay the inherited rectangle ledger too. The full baseline ledger
is supplied, so the exact union check does not need another archive.
The two independently implemented union counts agree; the complement
has no rectangles. The generator script uses the two included prior
sources (as documented in its own header) to reproduce the new masks.

The independent replay completed for **all 1,460,737 ledger entries**:
1,371,152 inherited and 89,585 new. Both exact rectangle multisets
match; rerunning the coverage union on the independently replayed
records alone again gives zero open grid cells. This checks the
computational proof at the C++ level; it is not external peer review
or Lean certification of the band.

## Reconstruct this checkpoint's archive

Check out this branch or download it as a GitHub repository ZIP. From this
directory run `bash assemble.sh`. It combines the 48 ordered binary
parts and checks the archive's SHA-256. Extract the reconstructed ZIP and
run `bash replay.sh all` for the full check. The sources and finite Lean
overlay are inside the archive; the main argument and audit output can
also be read directly here.
