# GRH explicit prime ideal theorem: audit of sources

Audited 2026-12-04 from the arXiv PDFs (text extracted with pdftotext). arXiv.org could be read.
export.arxiv.org, api.crossref.org and the publishers' sites were blocked (proxy 403), so the journal
volumes and pages below are taken from the arXiv DOI fields and from citations in later papers.
I did not read the publishers' versions.

Notation used in all of the Grenié–Molteni (GM) papers:
- n_K = [K:Q].
- Δ_K = |absolute discriminant|.
- log is the natural log.
- r1, r2 are the numbers of real and complex places, and d_K := r1 + r2 − 1.
- ψ_K(x) = Σ_{N p^m ≤ x} log N p. This counts prime-ideal powers, with m ≥ 1.
- The main term is x, not Li(x).
- "GRH" means ζ_K(s) ≠ 0 for Re s > 1/2. That is RH for the Dedekind zeta function of the field
  itself. In the Chebotarev paper it means RH for ζ_L of the top field.

## 1. RECOMMENDED: GM, "An explicit Chebotarev density theorem under GRH"
arXiv 1709.07609v3, J. Number Theory, DOI 10.1016/j.jnt.2018.12.005. The journal volume and pages
were not verified.

Setup: L/K is a Galois extension with G = Gal(L/K), and C is a conjugacy class.
- ψ_C(x) = Σ over ideals I ⊂ O_K that are unramified in L/K, with NI ≤ x, of ε_C(Artin symbol of I)·Λ_K(I).
  This counts prime powers p^m whose Frobenius^m lies in C.
- ψ(C;x) is the same sum, but it also includes ramified primes with a weight θ(C; p^m) ∈ [0,1].
- 0 ≤ ψ_C ≤ ψ(C;x).
- Δ_L and n_L are the absolute discriminant and degree of L.

Verbatim statement:
> Theorem 1.1. Assume GRH holds. Then ∀x ≥ 1
>   | |G|/|C| ψ(C;x) − x | ≤ √x [ (log x/(2π) + 2) log Δ_L + (log² x/(8π) + 2) n_L ],
>   | |G|/|C| ψ_C(x) − x | ≤ √x [ (log x/(2π) + 2) log Δ_L + (log² x/(8π) + 2) n_L ].   (1.5)

The extracted text drops the outer bars, but the result is two-sided. Section 5 proves both
(5.1), the upper bound for ψ(C;x), and (5.2), the lower bound −(|G|/|C| ψ_C(x) − x) ≤ ... .
The zeros used are those of ζ_L ("Riemann hypothesis for the Dedekind zeta functions").

The paper also gives a variant, √x[(log x/2π + 2) log Δ_L + (log² x/8π) n_L + 40] for x ≥ 1, but
only for the ψ(C;x) form that includes ramified primes. Its remark says "all remarks apply also to
ψ_C(x)". The "+40" can be dropped if n_L ≥ 7.

Corollary 1.2 (GRH), for x ≥ 2:
  | |G|/|C| π_C(x) − ∫_2^x du/log u | ≤ √x [ (1/(2π) + 3/log x) log Δ_L + (log x/(8π) + 1/(4π) + 6/log x) n_L ].
The same bound holds for π(C;x).

This paper also gives a corrected statement of Corollary 1.4 from GM 2016 (Section 2): the
constants are 5.8 / 3.6 / 14 and the range is x ≥ 2.

Specialisation L = K, which is my own step: G is trivial and C = {id}, so ψ_C = ψ(C;x) = ψ_K. This gives

  **|ψ_K(x) − x| ≤ √x [ (log x/(2π) + 2) log Δ_K + (log² x/(8π) + 2) n_K ]   for all x ≥ 1, under RH for ζ_K.**

This is exactly the shape you remembered. In GM 2016 (Section 2) it holds only for x ≥ 100. The
Chebotarev paper extends it to x ≥ 1.

## 2. GM, "Explicit versions of the prime ideal theorem for Dedekind zeta functions under GRH"
Math. Comp. 85 (2016), no. 298, 889–906, DOI 10.1090/mcom3031, arXiv 1312.4463v4. The volume,
issue and pages come from GM's own citation in 1709.07609. The DOI comes from the arXiv page.

The hypothesis throughout is "(GRH)": ζ_K(s) ≠ 0 for Re(s) > 1/2.

Verbatim statements:
- Theorem 1.1. (GRH) For every x ≥ 3 and T ≥ 5:
  |ψ_K(x) − x| ≤ F(x,T) log Δ_K + G(x,T) n_K + H(x,T), where
  - F = (√x/π)[log(T/2π) + 6.01 + 5.84/T + 5.52/T²] + 1.02
  - G = (√x/π)[½ log²(T/2π) + 2 + (5.84/T + 5.52/T²) log(T/2π) − 1.41 + 29.04/T + 31.46/T²] − 2.10
  - H = x/T + (√x/π)[25.57 + 25.97/T + 28.57/T²] + ε_K(x,T) + 8.35 + 1.22 δ_{n_K≤2}/x
  - ε_K(x,T) := max{0, d_K log x − 1.44 n_K √x/T}
- **Corollary 1.2. (GRH) Suppose x ≥ 100. Then
  |ψ_K(x) − x| ≤ √x [ (log x/(2π) + 2) log Δ_K + (log² x/(8π) + 2) n_K ].**
  - The range extends to x ≥ 24 if n_K ≥ 8, x ≥ 29 if n_K = 7, x ≥ 43 if n_K = 6, and x ≥ 72 if n_K = 5.
  - For K = Q the result follows from Schoenfeld's bound (1/(8π))√x log² x, which holds for x ≥ 73.2.
  - The case x ≥ 100 rests on a large PARI computation over small quadratic, cubic and quartic fields.
- Corollary 1.3. (GRH)
  - For x ≥ 3: |ψ_K(x) − x| ≤ √x[(1/2π) log(18.8x/log² x) + 2.3) log Δ_K + ((1/8π) log²(18.8x/log² x) + 1.3) n_K + 0.3 log x + 14.6].
  - For x ≥ 2000: the same form with 18.8 → 1, and with 2.3, 1.3, 0.3, 14.6 → 1.8, 1.1, 1.2, 10.2.
- Corollary 1.4 (π_K). As stated in this paper it is wrong. See the correction in §1.
- Useful inequality (proof of Cor. 1.4): |ψ_K(x) − θ_K(x)| ≤ n_K |ψ_Q(x) − θ_Q(x)| ≤ 1.43 n_K √x,
  where θ_K = Σ_{Np≤x} log Np. The source for 1.43 is Rosser–Schoenfeld 1962, Theorem 13. I did not
  check that against R–S itself.
- The same paper also states Λ̃_K(n) ≤ n_K Λ(n).

## 3. GM, "Explicit versions ... under GRH, II"
arXiv 1602.03515v3, DOI 10.7169/facm/1611 (Funct. Approx.). The volume was not verified.

Theorem 1.1 (Assume GRH, x ≥ 3) uses a Lambert-W choice of T. It is asymptotically sharper, with a
log Δ_K coefficient of about (√x/2π) log(x/log² x). The bound is messy:
- ψ error ≤ (√x/π)[½ log²(e^{w+1} + 33.5251 δ_K) − ½ log² δ_K + 3.9792 log δ_K − 3.4969) n_K + 25.5362]
  + 1.0155 log Δ_K − 2.1042 n_K + 8.8590 + ε_K(x,T),
- where δ_K = Δ_K^{1/n_K}, w = W((e/2π)√δ_K[(√5−1)π√x/(2n_K) + 21.3270 + 33.3542/n_K]),
  and ε uses the constant 3.6133.

There is also a Chebyshev-type bound (1.2): |ψ_K(x) − x| ≤ (2.2543√x + 1.0155) log Δ_K
+ (0.9722√x − 2.1042) n_K + x/10 + 9.0458√x + 7.0320 + ε_K(x,10). Its x/10 term makes it useless
for interval counts.

## 4. Smoothed version: GM, "Explicit smoothed prime ideals theorems under GRH"
Math. Comp. 85 (2016), no. 300, 1875–1899, DOI 10.1090/mcom3039, arXiv 1312.4465v5.

Definitions: ψ^(1)_K(x) = ∫_0^x ψ_K = Σ_{n≤x} Λ̃_K(n)(x − n), and ψ^(2)_K(x) = Σ Λ̃_K(n)(x − n)².

Verbatim statement:
> Theorem 1.1. (GRH) For every x ≥ 3, when K ≠ Q:
> |ψ^(1)_K(x) − x²/2| ≤ x^{3/2}(0.5375 log Δ_K − 1.0355 n_K + 5.3879) + (n_K − 1) x log x
>                     + x(1.0155 log Δ_K − 2.1041 n_K + 8.3419) + log Δ_K − 1.415 n_K + 4 =: E1(x),
> |ψ^(2)_K(x) − x³/3| ≤ x^{5/2}(0.3526 log Δ_K − 0.8212 n_K + 4.4992) + (n_K − 1) x²(log x − ½)
>                     + x²(1.0155 log Δ_K − 2.1041 n_K + 8.3419) + 2x(log Δ_K − 1.415 n_K + 4) + log Δ_K − 0.9151 n_K + 2.
> For Q: |ψ^(1)_Q − x²/2| ≤ 0.0462 x^{3/2} + 1.838 x, and |ψ^(2)_Q − x³/3| ≤ 0.0015 x^{5/2} + 1.838 x².

The bars are missing in the extracted text, but the abstract says "|·|", and Corollary 2.1 uses "the
lower bound for ψ^(1)_K(x) in Theorem 1.1".

Applications in the same paper:
- Corollary 2.1 (GRH): there are more than κ degree-one prime ideals with
  Np ≤ (L_K + √(8κ) log(L_K + ∛κ log κ))², where L_K = 1.075(log Δ_K + 13).
- Corollary 2.2: the same for unramified primes, with κ' = κ + log Δ_K.

### Lower bound for primes with norm in (A, B] from ψ^(1)
Take 3 ≤ A and 0 < h ≤ (B − A)/2. Then ψ^(1)(B) − ψ^(1)(B−h) − ψ^(1)(A+h) + ψ^(1)(A) = Σ_n Λ̃_K(n) w(n).
The weight w is a trapezoid: it is 0 for n ≤ A, n − A on (A, A+h], h on [A+h, B−h], B − n on
[B−h, B], and 0 for n ≥ B. It is supported in (A, B) and satisfies 0 ≤ w ≤ h. Its main term is
B²/2 − (B−h)²/2 − (A+h)²/2 + A²/2 = h(B − A − h). Hence

  Σ_{A < N p^m < B} log N p  ≥  (B − A − h) − [E1(B) + E1(B−h) + E1(A+h) + E1(A)]/h  ≥  (B − A − h) − 4E1(B)/h.

(E1 is increasing in x whenever its leading coefficient is positive. Otherwise keep the four terms.)

This is the same as Ingham's one-sided inequalities (1709.07609, eq. (2.1)):
ψ(B) ≥ [ψ^(1)(B) − ψ^(1)(B−h)]/h and ψ(A) ≤ [ψ^(1)(A+h) − ψ^(1)(A)]/h.

Optimising with h ≈ 2√E1(B) gives a loss of about 4√E1(B) ≈ 4 B^{3/4} (0.5375 log Δ)^{1/2}. The
cumulative method loses 2√B[(log B/2π + 2) log Δ + (log² B/8π + 2) n].

So the smoothed route beats subtracting two cumulative bounds only when B is small relative to the
field, roughly when B^{1/4} ≲ 0.7 (log B/2π + 2) √(log Δ), that is B ≲ (log Δ)² × logs. For large B
it is worse, because it loses B^{3/4} instead of √B log² B.

To pass from prime powers to primes, subtract Σ_{m≥2} ≤ n_K(ψ_Q − θ_Q)(B) ≤ 1.43 n_K √B (see §2).

The prime-power subtraction in the proof of Cor. 2.1 is done in a smoothed form: (5.1) of the
smoothed paper bounds S2 ≤ n_K(2√x ψ^(1)_Q(√x) − ψ^(2)_Q(√x)).

## 5. Recommended interval bound (cumulative)
Under RH for ζ_K, for 1 ≤ A < B, using §1 with L = K and the ψ − θ bound in §2:

  Σ_{A < Np ≤ B} log Np  ≥  (B − A) − E(B) − E(A) − 1.43 n_K √B,
  with E(x) = √x[(log x/(2π) + 2) log Δ_K + (log² x/(8π) + 2) n_K].

For unramified primes in a Frobenius class C, apply (1.5) of 1709.07609 to ψ_C. It already excludes
ramified primes. Multiply by |C|/|G|. The prime-power correction must then be bounded separately,
for example by n_K·1.43√B with K the base field.

## 6. Other sources
- Oesterlé (Astérisque 61 (1979), 165–167): an announcement only, and the proof never appeared (GM
  confirm this). In ψ form, as quoted by GM (1.2): |ψ_K − x| ≤ √x[(log x/π + 2) log Δ_K + (log² x/(2π) + 2) n_K]
  for x ≥ 1. In π_C form, as quoted by Winckler: |π_C − (|C|/|G|) Li(x)| ≤ (|C|/|G|)√x[log d_L(1/π + 5.3/ln x) + n_L(2 + ln x/(2π))].
  That matches your recollection, but it is unpublished, so do not cite it as proved.
- Winckler, "Théorème de Chebotarev effectif", arXiv 1311.5715v1 (2013). I found no journal
  version: GM 2019 cite only the arXiv preprint.
  - Th. 1.2 (RH for ζ_L, x ≥ 2): |π_C − (|C|/|G|) Li(x)| ≤ (|C|/|G|)√x[(32 + 181/ln x) ln d_L + (28 ln x + 330 + 1655/ln x) n_L].
  - Th. 8.1 (RH for ζ_L, x ≥ 2): |ψ_C − (|C|/|G|) x| ≤ (|C|/|G|)√x ln x[(23/3 + 4781/(96 ln x)) ln d_L + ((863/31) ln x + 68/3 + 58681/(113 ln x)) n_L].
  - Its constants are much weaker than GM's.
- Grenié–Molteni–Perelli, "Primes and prime ideals in short intervals", Mathematika 63 (2017) 364–371
  (arXiv 1602.02906). Under RH for ζ_K: π_K(x+h) − π_K(x) ≥ c2 h/log x for c1(n_K log x + log d_K)√x ≤ h ≤ x
  and x ≥ x0. The constants x0, c1, c2 are absolute but NOT explicit, so it cannot be used.
- GM, "Conditional upper bound for the k-th prime ideal with given Artin symbol", arXiv 1906.01994
  (journal not verified). Under GRH: if √x ≥ 1.075 log Δ_L + 2√((|G|/|C|) k log((|G|/|C|) k)) + 2|G|/|C| + 15,
  then π_C(x) ≥ k + 1.
- Bach–Sorenson (least prime in a Frobenius class): not read. It gives no interval counts.
- Not checked: 2506.17416 and 2610.14257, two recent GM papers on bounds for the zeta residue.

## Not verified
- The publisher texts: I read the arXiv final versions only.
- The journal volumes and pages for the Chebotarev paper (JNT) and Paper II (Funct. Approx.).
- The Rosser–Schoenfeld 1.43 constant, which I have only as GM cite it.
- The Oesterlé announcement itself.
- Whether the published Chebotarev Theorem 1.1 differs from arXiv v3.
