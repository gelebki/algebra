# Priority check: is E₄(X) ≪ X^{1−δ} (or E₄(X) = o(X)) for tetrahedral numbers already published?

## Setup

- Q(x) = (x³ − x)/6 = C(x+1, 3), with x ≥ 0. Q(0) = Q(1) = 0, so "at most four values" is the same as "exactly four values with x ≥ 0".
- E₄(X) = #{n ≤ X : n is not a sum of four values of Q}.
- In the "polynomial summands" literature, Q is the case a = 1, b = c = d = 0 of Hua's normal form f(x) = a(x³−x)/6 + b(x²−x)/2 + cx + d, with (a, b, c) = 1 and a > 0. Equivalently, f = C(x+1, 3) in the binomial basis of Brady/Mit'kin.
- Q is integer-valued but has rational coefficients. It is odd, and it has no fixed prime divisor: Q(2) = 1.

Tags used throughout:
- **[read]**: I read the statement in the full text.
- **[2nd]**: quoted second-hand, from a citing paper or a search snippet.
- **[inf]**: my own inference, not checked against the source.

---

## 0. Access report

| Host | Status |
|---|---|
| arxiv.org (abs, pdf, search) | Reachable |
| en.wikipedia.org | Reachable (WebFetch) |
| ams.org (Math. Comp.: Chou–Deng 1997, Salzer–Levine 1958; MathSciNet) | Blocked |
| zbmath.org | Blocked |
| eudml.org | Blocked |
| link.springer.com (Hua, Math. Ann. 111) | Blocked |
| londmathsoc.onlinelibrary.wiley.com (Ford 2000, Watson 1952) | Blocked |
| academic.oup.com, cambridge.org | Blocked |
| ford126.web.illinois.edu, experts.illinois.edu | Blocked |
| math.purdue.edu (Wooley preprints) | Blocked |
| numdam.org, journals.msp.org, dialnet | Blocked |
| semanticscholar, crossref, openalex, archive.org, books.google, mathoverflow, oeis.org (curl) | Blocked |

- "Blocked" means DNS failure or a proxy 403.
- oeis.org did work once through WebFetch.
- Everything about Ford 2000, Hua 1935/1940, Watson 1952, Salzer–Levine 1958, Chou–Deng 1997 and Wooley 1997 is therefore **[2nd]**, from search-engine snippets and from citing arXiv papers.

---

## 1. Ford, "Waring's problem with polynomial summands", JLMS (2) 61 (2000) 671–680

**Not on arXiv.**
- An arXiv author search for "Ford, Kevin" lists no such paper.
- A full-text search for "polynomial summands" returns nothing relevant.

What the snippets show [2nd, abstract only]:
- f is an integer-valued polynomial with no fixed integer divisor ≥ 2. The paper studies solubility of f(x₁) + … + f(x_s) = n in positive integers.
- G(f) is defined as "the least number s so that for every δ > 0 and every n > n₀(δ) with S_{s,f}(n) ≥ δ, (1.1) is soluble". This is representability conditional on the singular series.
- The abstract says local solubility is "more delicate" than in the classical case. It names Pillai, Hua, Vinogradov and Načaev as earlier authors on bounding G(f).
- The paper also studies Γ₀(f), the least s for which the congruence problem is soluble for all n and q. Snippet fragments: "Γ₀(x^k) ≤ 4k", and a lower bound "Γ₀(f_k) ≥ 2k − 1" for a Hua family.

Assessment [inf]:
- This is a large-k paper about the local problem plus a G(f) ≲ k log k–type global bound.
- I found no indication of an exceptional-set or almost-all statement, and nothing specific to k = 3 and s = 4.
- Even if such a statement were there, its "δ" hypothesis on S_{s,f} would need a separate check for Q.
- **I could not read any theorem number.** Status: unverified, but very unlikely to bear on E₄.

## 2. Wooley, "On exponential sums over smooth numbers", Crelle 488 (1997) 79–140

- Not accessible, and not on arXiv.
- zbMATH keywords include "Waring's problem with polynomial summands" [2nd, from earlier notes in lit_inhomog.md].
- Assessment [inf]: smooth-number methods need the summand to be a pure k-th power in the smooth variable (see Wooley ICM 2002, math/0304237 §2 [read]). Polynomial-summand applications of this machinery are large-k G(f) bounds. Nothing indicates an s = 4, k = 3 almost-all result.

## 3. Hua's polynomial-summand theorems

### 3(a) G₃(f) ≤ 8

**Read in Brady, arXiv 1509.04316, §1, p. 1:**

> "When n = 3 … Hua proved in 1935 that G₃(f) ≤ 8 when f is odd in [4], and then in 1940 Hua extended this to all cubic polynomials f in [6], showing that G₃ ≤ 8."

- [4] = Hua, "On Waring theorems with cubic polynomial summands", Math. Ann. 111 (1935) 622–628.
- [6] = Hua, "On Waring's problem with cubic polynomial summands", J. Indian Math. Soc. (N.S.) 4 (1940) 127–135.
- G₃(f) is the least k such that every sufficiently large n is a sum of k **positive** values of f.

**Read in Basak–Dong–Saettone–Zaharescu, arXiv 2608.08019, §1:**

> "Hua [14,15,16] showed that any sufficiently large integer can be expressed as a sum of at most 8 cubic polynomials of the form f(x) = a(x³−x)/6 + b(x²−x)/2 + cx + d, where a, b, c, d are integers with (a,b,c)=1 and a>0."

- The references are Amer. J. Math. 58 (1936); Proc. LMS 43 (1937); J. Indian MS 4 (1940).
- **Q is covered** (a = 1, b = c = d = 0), with rational coefficients allowed.

This is an every-large-n result with 8 summands. It says nothing directly about E₄.

### 3(b) The key lead: Salzer–Levine attribute an "almost all" result to Hua

**[2nd, search snippet of Salzer & Levine, "Table of integers not exceeding 10 00000 that are not expressible as the sum of four tetrahedral numbers", Math. Comp. 12 (1958) 141–144]:**

> "The scarcity of exceptional numbers in the higher ranges is in accordance with Hua's result that 'almost all' positive integers are expressible as a [OCR-garbled: '24'] [15], [16]."

- The garbled phrase most plausibly reads "sum of four tetrahedral numbers" [inf]. The sentence is about the scarcity of exceptions to *four*, and a result about five or eight summands would not be "in accordance" with that.
- **I could not read** the sentence, the references [15] and [16], or the theorem.
- Probable sources [inf]:
  - Hua, J. Indian Math. Soc. 4 (1940) 127–135;
  - Hua, "Sur le problème de Waring relatif à un polynome du troisième degré", C. R. Acad. Sci. Paris 210 (1940) 650–652 (the title is from memory, unverified).

Why this is plausible [inf]:
- Davenport (Acta Math. 71, 1939) proved that almost all n are sums of four positive cubes, with E₄ ≪ N^{29/30+ε}.
- Hua worked with Davenport in Cambridge in 1936–38.
- If almost all n (in the admissible classes) are sums of four values of f, then G(f) ≤ 8 follows by a density / pigeonhole argument (A + A covers n when A has lower density > 1/2). Hua's 1940 extension of G₃(f) ≤ 8 to *all* cubics may well have gone this way.
- Davenport's 1939 method is real-analytic (diminishing ranges). Earlier notes (lit_inhomog.md §2b) argue that this kind of method does not use homogeneity, so a power saving for four values of a general cubic is plausible.
- **Whether Hua stated a power saving or just o(N) is unknown.**

### 3(c) Hua's lemma for polynomials

**[read: Wikipedia, "Hua's lemma", citing Hua, Quart. J. Math. 9 (1938) 199–202]:** the lemma is stated "if P is an integral-valued polynomial of degree k". So it covers Q.

Consequence [inf, standard Bessel bookkeeping]:
- With Weyl's bound, Hua's lemma gives E₅^f(N) ≪ N^{1−δ}, about N^{5/6+ε}, for every integer-valued cubic f.
- It gives nothing for s = 4, since ∫|f|⁸ ≪ P^{5+ε} is borderline there.
- I did not find this E₅ statement written out as a numbered theorem for polynomials. It is folklore and implicit in Hua's work.

### 3(d) Hua's book

"Additive Theory of Prime Numbers" is about prime variables. I could not access it. I have no evidence that it contains an s = 4 almost-all statement for polynomial summands of integer variables.

## 4. Kawada–Wooley

### 4(a) "Relations between exceptional sets for additive problems", arXiv 1001.2495 [read]

- **Theorem 1.1** (A, B ⊆ ℕ arbitrary):

  |B|₀^N · |(A+B)^c ∩ (2N,3N]|² ≤ |A^c ∩ (N,3N]| · Υ(A+B, B; N)

- **Theorem 7.1 and the §7 remark.** For B supported on values of a polynomial of degree > 1, a divisor bound gives Υ ≪ N^ε |(A+B)^c|². The theorem then yields |(A+B)^c ∩ (2N,3N]| ≤ 2|A^c ∩ (N,3N]| / |B|₀^N **provided** condition (7.2) holds: |B|₀^N > N^δ · |A^c ∩ (N,3N]|^{1/2}.
- **Specialization to Q** [inf]:
  - Take B = {Q(x)}, so |B|₀^N ≍ N^{1/3}, and A = sums of three values of Q.
  - The density of A is at most 1/6 + o(1) (there are C(P+2,3) ~ P³/6 triples), so |A^c ∩ (N,3N]| ≫ N.
  - (7.2) would need N^{1/3} > N^{1/2+δ}. **It fails.**
- **Theorem 1.3** (high-density subsets of the *cubes*) needs C ⊆ cubes. It does not cover Q, and in any case it needs a nontrivial starting exceptional set.
- **Conclusion:** these results bootstrap from E₄ to E₅ and E₆. They give nothing for E₄ from scratch.

### 4(b) "Davenport's method and slim exceptional sets: the asymptotic formulae in Waring's problem", arXiv 1004.2670 [read]

- Everything is for k-th powers R_{s,k}(n).
- Eq. (1.3) quotes Vaughan:

  Ẽ_{s,k}(N; ψ) ≪ N^{1−(s2^{2−k}−2)/k} (log N)^{−ν} ψ(N)², for 2^{k−1} ≤ s ≤ 2^k, with ν > 0 when s = 2^{k−1}.

  For k = 3 and s = 4 this says the asymptotic formula for four cubes holds for almost all n, with a log saving only.
- Theorem 1.1 is about E_{7,3}.
- **Pure powers only. Nothing on polynomial summands.**

## 5. Other sources checked

- **Brady, arXiv 1509.04316 (JLMS 93, 2016) [read].**
  - Theorem 1: an odd integer-valued cubic f, taking ≥ 2 values mod every prime and not of the form x³ + 6kx, has every n > C(f) a sum of seven positive values.
  - **Covers Q**, so every large n is a sum of 7 tetrahedral numbers.
  - No almost-all statement.
- **Basak–Dong–Saettone–Zaharescu, arXiv 2608.08019 [read].**
  - Icosahedral and dodecahedral numbers: asymptotic formula for s ≥ 9, and 8 summands for m ≥ 10³⁶.
  - No tetrahedral and no almost-all statement.
- **Dong–Nguyen–Zaharescu, "Admissible pairs", arXiv 2608.03309 [read].**
  - Remark 2.6: their method needs ≥ 8 terms, and for tetrahedral numbers "the method fails".
  - No almost-all statement.
- **Chow, "Sums of cubes with shifts", arXiv 1409.4258 [read, earlier notes].**
  - Real irrational shifts (inequality setting); Thm 1.3 is the s ≥ 5 almost-all result.
  - Does not cover integer Q, and has no s = 4 statement.
- **Povolotsky, arXiv 2604.24828 [read].**
  - Claims "H(3) = 5" is known and gives a two-line "Theorem 2" (five distinct C(n,3)).
  - The argument is not a proof: it telescopes triangular numbers.
  - **Unreliable. Do not cite** as prior art for Pollock or for almost-all.
- **Other arXiv tetrahedral and figurate papers** (1904.02787, 1706.04378, 2507.08646, 2506.15015) [read or grepped]: none contains almost-all or exceptional-set results.
- **Watson, "Sums of eight values of a cubic polynomial", JLMS 27 (1952) 217–224 [2nd].** An elementary proof of 8 values. Not almost-all.
- **Chou–Deng, Math. Comp. 66 (1997) 893–901 [2nd].** Computation: every 343867 < n < 4·10¹⁰ is a sum of ≤ 4. Could not read its literature survey, which is where a Hua "almost all four" citation would most likely be repeated.
- **Wikipedia (Pollock's conjectures, Tetrahedral number) and OEIS A000797 [read].** No almost-all result is mentioned.
- **Brüdern, "A problem in additive number theory", Math. Proc. Camb. 103 (1988) 27–33.** Contents not retrievable.
- **Brüdern–Kawada–Wooley, "Additive representation in thin sequences" [2nd; Wooley ICM 2002 read].** These are about *values of* a cubic polynomial being sums of cubes (for example, six cubes), the reverse problem. Not relevant.
- **Vaughan's eighth moment for polynomials (1986):** not found.

## 6. Hypothesis checklist for applying any of the above to Q

| Theorem | Integer-valued with rational coefficients OK? | x ≥ 0 vs x ≥ 1 | What it gives |
|---|---|---|---|
| Hua G₃(f) ≤ 8 | Yes (binomial normal form) | Positive arguments. Harmless: Q(1) = 0 = Q(0) and the shift x → x+1 maps to C(x+2,3) | Every large n, 8 summands |
| Brady Thm 1 | Yes ("odd cubic integer-valued") | Positive; same remark | Every large n, 7 summands |
| Hua's lemma | Yes ("integral-valued") | Not applicable | Folklore E₅ ≪ N^{1−δ}; nothing for E₄ |
| Kawada–Wooley 1001.2495 Thm 1.1 / 7.1 | Sets arbitrary | Not applicable | Needs E₄ small to start; gives nothing for E₄ |
| Kawada–Wooley 1004.2670 | Cubes only | Not applicable | Not applicable |
| Ford 2000 | Yes, no fixed divisor | Positive | Large-k G(f); nothing for E₄ found |
| Hua (via Salzer–Levine) "almost all … [four?] tetrahedral" | Tetrahedral numbers explicitly | Unknown | **o(X), possibly a power saving. Unverified** |

Notes on the remaining checklist items:
- **Local conditions:** Q is not a permutation mod any p ≥ 5. Every residue class is still a sum of ≤ 4 values mod every prime power; otherwise Chou–Deng's data (all 343867 < n < 4·10¹⁰ are sums of ≤ 4) could not hold. So no congruence-class exclusion is needed for "almost all".
- **Asymptotic formula vs representability:** Vaughan's s = 4 log-saving result is an *asymptotic-formula* exceptional set, and for cubes only. Davenport and Brüdern give *representability* with a power saving, also for cubes only.

---

## 7. Verdict

**(c) with a strong caveat.** I found no published theorem that I could **read** which implies E₄(X) ≪ X^{1−δ} for Q, or even E₄(X) = o(X).

Every result I read either:
- needs ≥ 5 summands (Hua's lemma / Bessel; Chow), or
- needs ≥ 7–8 summands (Hua, Watson, Brady), or
- is for pure cubes (Davenport, Vaughan, Brüdern, Kawada–Wooley, Wooley), or
- bootstraps from an already-small E₄ (Kawada–Wooley 1001.2495).

**Caveat (likely (b), possibly (a)).** Salzer & Levine (Math. Comp. 12 (1958) 141–144), read only through an OCR'd search snippet, cite "Hua's result that 'almost all' positive integers are expressible as a [garbled] [15],[16]". It appears in a table of numbers that are *not* sums of four tetrahedral numbers. The most natural reading is that **Hua (probably J. Indian Math. Soc. 4 (1940) 127–135 and/or C. R. Acad. Sci. 210 (1940)) proved that almost all n are sums of four tetrahedral numbers**, or of four values of a general cubic. That would be a Davenport-1939-type result, which may well include a power saving.

**Before claiming priority for even E₄ = o(X), someone with library access must read:**
1. Salzer–Levine 1958, p. 141 and refs [15], [16].
2. Hua, J. Indian Math. Soc. (N.S.) 4 (1940) 127–135, plus its MR/zbMATH review.
3. Hua, Math. Ann. 111 (1935) 622–628.
4. The introduction of Chou–Deng, Math. Comp. 66 (1997).
5. Ford, JLMS 61 (2000) §1 (its historical survey of cubic G(f)).

Hosts to allow for these: ams.org, zbmath.org, link.springer.com, londmathsoc.onlinelibrary.wiley.com.

**Safe wording until then:** "We are not aware of an explicit power-saving bound for E₄ for tetrahedral numbers in the modern literature. Salzer and Levine (1958) attribute an 'almost all' result to Hua, which we have not been able to consult." Do **not** claim that "E₄ = o(X) is new".

### Searches performed

**arXiv full-text and title searches:**
- "tetrahedral numbers", "tetrahedral number"
- Pollock conjecture
- "polynomial summands"; Waring polynomial summands
- "cubic polynomial" Waring
- "figurate numbers"
- "four cubes" almost
- "integer-valued polynomial" Waring
- "values of a cubic polynomial"
- "exceptional set" cubic polynomial
- author Ford, Kevin

**Web searches:**
- "almost all" sums of four tetrahedral numbers
- Ford abstract (three variants)
- Hua tetrahedral almost all (four variants)
- Hua Math. Ann. 1935
- Hua J. Indian MS 1940
- Watson 1952
- Brüdern 1988
- "sums of four" cubic polynomial exceptional set
- Salzer–Levine Hua quote (two variants)
- Chou–Deng introduction
- Ponomarenko/MAA Pollock

**Read in full or grepped:** 1509.04316, 2608.08019, 2608.03309, 1001.2495, 1004.2670, 1409.4258, 2604.24828, 1904.02787, 1706.04378, 2507.08646, math/0304237, 1404.3508, 2411.06153, 0712.2527 (irrelevant: algebraic Waring), 2611.38310 (irrelevant: number fields).
