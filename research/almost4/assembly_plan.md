# Almost-all-4: assembly plan (discrete circle method)

## What is already proved in Lean

| Piece | File | Main theorem |
|---|---|---|
| Lemma S (β-aware reciprocal sum) | LemmaS.lean | `lemmaS` |
| β-aware Weyl; Dirichlet with coprimality | WeylBeta.lean | `weyl_beta`, `dirichlet_coprime` |
| Kusmin–Landau | KusminLandau.lean | `kusmin_landau` |
| Twisted Weyl; twisted complete sums | TwistedWeyl.lean | `S4tw_bound` |
| Major-arc approximation, first-derivative bound | Approx.lean | `major_approx_pow`, `GQ_first_deriv` |
| Theorem A (mixed mean value) | MixedMoment.lean | `theoremA` |
| Majorant machinery | MixedMoment.lean | `Vmaj`, `sum_Vmaj_le` |
| Summable q·\|S\|⁸ | Mordell8.lean | `S8_bound`, `g4_summable` |
| 4-variable singular series, large for most n | LocalDensity4, LocalLower4, SeriesMost4 | `SS4_most_uniform` |
| (in progress) Pointwise q\|S\|⁴ ≪ τ(q)⁴ q^{-1/3} | PointwiseS / StationaryPhase | — |

## Parameters (single base t)

All quantities are powers of t:

| Symbol | Value | Meaning |
|---|---|---|
| P | t¹⁰ | large range |
| R | t⁸ | small range B = [1, R] |
| A | (P/2, P] | a₁ = P/2 + 1, a₂ = P |
| Λ | t⁹ | major arcs: q ≤ Λ, \|β\| ≤ Λ/(2qP³) |
| Λ₀ | t | core denominators |
| T | t³ | core half-width T/P³, i.e. L = N·T/P³ in grid units |
| N | huge | divisible by all q ≤ max(Λ, 2HL), with N > 2P³ |

Here H ≍ 24R³/P² = 24t⁴ and L ≍ P/2, so M = HL ≍ 12t¹⁴.

Windows: n ∈ [0.07P³, 0.18P³). Consecutive t cover all large n.

Main term size: J(n) ≳ R²/(120P) = t⁶/120. Target for Σ_n\|E(n)\|²: o(t³⁰·t¹²) = o(t⁴²).

## Decomposition

Write F(j) = f_A(j/N)²·f_B(j/N)², so r(n) = (1/N)Σ_j F(j)e(−jn/N).

Let w(j) be the Fejér weight on the core arcs (q ≤ Λ₀, a reduced, |m| < L):

w = cnt(L, m)/L = 1 − |m|/L.

Then R_w(n) = (1/N)Σ_j w F e(·), and E = r − R_w. Parseval gives

Σ_n \|E\|² = (1/N)Σ_j (1−w)²\|F\|².

Split the j by type:

| Type | Which j | How | Bound | Exponent |
|---|---|---|---|---|
| (a) minor | j ∉ 𝔐(Λ) | weyl_beta gives \|f_A\|⁴ ≪ D log P³(30 + 16P/Λ) | sup\|f_A\|²·J_A | t^{15.5}·t^{26} = t^{41.5} |
| (b1) error in f_A | j ∈ 𝔐(Λ) | \|f_A\| ≤ \|S G_A\| + \|E_A\|, with E_A ≪ Λ^{0.775} log | \|E_A\|⁴·(1/N)Σ_{𝔐(Λ)}\|f_B\|⁴, using the majorant with weight 1: (Λ/P³)(ΛJ₂ + D'R⁴) | t^{27.9}·t^{11} = t^{38.9} |
| (b2) pruned | j ∈ 𝔐(Λ), q > Λ₀ | \|S\|⁴ ≤ Cτ⁴q^{−4/3} (pointwise); \|G_A\|⁴ ≤ min(P, 4/(\|β\|P²/4))⁴; Σ_m min(...)/N ≪ P | P·Λ₀^{−1/3+ε}(ΛJ₂ + D'R⁴) | t^{42−1/3} |
| (b3) core tails | q ≤ Λ₀, \|m\| ≥ L | as (b2), but the β-tail gives P·T^{−3} | P T^{−3}(Λ₀J₂ + D'R⁴) | t^{33} |
| (b4) core body | q ≤ Λ₀, \|m\| < L | (1−w)² = m²/L²; Σ_m (m/L)² min(P⁴, c/(β⁴P⁸))/N ≪ P/T² | — | t^{36} |

In (b1)–(b4) the inequality \|F\|² ≤ 8\|S G_A\|⁴\|f_B\|⁴ + 8\|E_A\|⁴\|f_B\|⁴ is used, and the majorant handles all a mod q.

Main term: R_w(n) = Σ_{q≤Λ₀} Σ_a Σ_{|m|<L} (cnt/L)(1/N) F(a/q + m/N) e(·). Replace F by S⁴G_A²G_B², with pointwise error ≤ 2P R² E_A + 2P² R E_B. Then

\|R_w − SS4(Λ₀, n)·J(n)\| ≤ Λ₀²(2T/P³)(2PR²E_A + 2P²R E_B) ≈ (R²/P)·Λ₀^{2.8}T/R = (R²/P)·t^{−1.2}.

Here J(n) = (1/N)Σ_{|m|<L}(cnt/L) G_A²G_B²(m/N) e(−mn/N). It is a Fejér-smoothed count, so J(n) ≥ (L/4N)·#{(x, y) : |ΣQ − n| ≤ P³/(6T)} ≳ R²/(120P).

## Conclusion in a window

If r(n) = 0 and \|SS4\| ≥ c/4, then \|E(n)\| ≥ (c/8)·J(n). Chebyshev then gives

#bad ≤ (t^{41.5+o(1)} + …)/(t^{12}) + #(SS4 small) = o(t³⁰).

The divisor-bound losses D^{O(1)} must stay below t^{0.33}. Use divisor_bound with a large m (about 1000).

## Status (formalised, all with standard axioms only)

- **Error term.** FourMajorant (`sum_Vgen_le`), FourError (`err_pointwise`, `err_total`), FourBounds (g_A majorants, `sum_W4_le`), FourMinor (`fA_minor`) and FourExplicit (`err_explicit`) are all done.
- **Pointwise complete sums.**
  - StationaryPhase / PointwiseS: S(q,a) = 0 if 3 | q or 8 | q.
  - |S(p^k)| ≤ 2p^{−⌊k/2⌋}.
  - q|S|⁴ ≤ 8τ(q)⁴q^{−1/3}.
- **Main term.** FourMain / FourSingular / FourMainE / FourMainS give r4 = Rw4 + Ew4, Rw4 ≈ SS4·J4w, and J4w ≥ c·t⁶.
- **Window lemma.** FourWindow (`window_bad`).
- **Remaining.** The parameter instantiation and asymptotics (window_four), and the density theorem (almost_all_four).
