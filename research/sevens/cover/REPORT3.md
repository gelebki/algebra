# The class 4 | n: interval covers, centre changes, and what still blocks a uniform theorem

**Status labels.**

| Label | Meaning |
|---|---|
| [Lean] | kernel-checked |
| [paper] | written proof |
| [exact] | exact integer computation |
| [num] | floating point / sampling |
| [conj] | conjecture |

**Baseline preserved:** `menu.py`, `abctest.py`, `lemmas.py`, and `BoundedSquares.lean` are unchanged in content. **New scripts:** `depth.py`, `intervals.py`, `census.py`, `hist.py`, `pure2*.py`, `deep.py`, `nearmiss.py`, `withL112.py`, `withO112.py`, `rot5cls.py`.

## Verdict

**No uniform theorem was proved; no interval [u, v] is certified at every scale.**

Decisive findings:
1. **The exact interval method works and reproduces the regressions** (§2).
2. **Every finite menu tested is defeated by explicit integers** (§3):
   - for the full depth-3 menu with certificate D, the integers N₁ and N₂ below; they pass the necessary test C, so these are certificate failures, not centre failures;
   - with the new proved lemma L112 added, N₂ still fails at depth 3.
3. **Each extra depth cuts the failing classes by roughly 5×**, but the failures concentrate in a "centre desert" around t ≈ 1625–1760 (§4).
4. **The pure 2-power menu fails even in its most favourable ranges**, by realisable classes at H = 2³⁰ and 2⁵⁰ (§5). So a proof cannot avoid the 3-adic data.

## 1. Reproduction [exact]

D means: B succeeds, or F = (1,2,2) and L122 succeeds. All root branches are used, with C's full window, at a fixed original H. Depth d means base H/2^d with 3-smooth j ≤ 16·2^d.

| n | H | D fails at | Rescue (depth, physical h, form, w, m, m/h², residues) |
|---|---|---|---|
| 38850811854848 | 2¹² | d = 0 (A0 B0 D0 C37) | d = 1: h = 9H/2 = 18432, (1,1,1), w = 57344, m = 62990571, m/h² = 0.1854; m ≡ 0 (mod 3), ≡ 3 (mod 4), reduced class 3 (mod 8); 5m = 314952855 ≤ 6h² = 2038431744 |
| 2108907619588391199863082677176 | 2³⁰ | d = 0 (A0 B0 D0 C32) | d = 1: h = 9H/2 = 4831838208, (1,2,2), w = 20521150087, m = 6077069465212507394, m/h² = 0.2603; m ≡ 2 (mod 4), ≡ 2 (mod 3); L122 branch "m ≡ 1, 2 (mod 4), m ≢ 1 (mod 3), 2m ≤ 3h²" |
| 2137837048427698181359836785788 | 2³⁰ | d = 0, 1, 2 (C = 31, 44, 51) | d = 3: h = 81H/8 = 10871635968, (1,1,1), w = 5691206424, m = 75625111916700100518 (m/h² = 0.6398, m ≡ 0 (mod 3)); second witness w = 2145688445, m = 78299632843433070758 (m/h² = 0.6625, m ≡ 2 (mod 3)) |

In every case (n − P)/h = m was rechecked as an exact integer. The sum-of-three-squares hypothesis of L122 and of the 6/5 lemma is Legendre's criterion: a paper dependency except for m ≡ 3 (mod 8).

**L122 proof** (paper; REPORT2 §2): x² + 2y² + 2z² = X² + (y+z)² + (y−z)², applied to a three-square representation.
- **m ≡ 0, 3 (mod 4):** take X the smallest coordinate.
- **m ≡ 1, 2 (mod 4):** X is the parity-forced coordinate. Use U = A/3, which preserves coordinate parity and has |U_kk| = 1/3; Cauchy–Schwarz then gives 2m ≤ 3h².
- **Where Legendre enters:** only in the existence of the initial three-square representation.

## 2. Exact interval method (`intervals.py`)

**Setup.**
- Fix b = n mod L with L = 2^{a+12}·3⁵, which is divisible by 3·2⁸·h for every centre up to depth 3. Then the admissible w and m mod 3·2⁸ are fixed for every candidate.
- Each certificate (h, F, w, λ) covers exactly n ∈ [P, P + h·⌊λh²⌋], where P = Q(w) + 2ΣQ(c_i h).
- The three-square status is computed from m mod 2⁸: **definite** (decided), **bad**, or **possible** (m ≡ 0 (mod 2⁶) after stripping powers of 4).
- Intervals are merged with exact endpoints. Gaps are counted as progression points.

**Regression classes** (H fixed): the target lies in a definite gap at the failing depths, and every gap in the band [512, 4096) closes at the rescuing depth. For example, the class of the third regression has a gap at t ∈ [1725.39, 1728.47] for d = 1, 2, closed at d = 3.

## 3. Census over classes and explicit obstructions [exact per class; frequencies are num]

Each run covers 4 × 40000 random classes with 4 | n, over the whole band [512, 4096).

| H | depth 0 | depth 1 | depth 2 | depth 3 |
|---|---|---|---|---|
| 2³⁰ | 429 | 71 | 16 | **2** |
| 2⁵⁰ | 748 | 93 | 14 | 0 |

The frequencies are scale-free up to a periodic dependence on a mod 6 (H mod 9).

**Explicit integers defeating the depth-3 menu with certificate D** (H = 2³⁰), all rechecked directly with `abc` and L122:

| Integer | t | D fails at | C counts | Rescued by |
|---|---|---|---|---|
| N₁ = 2129636021527285483939965726220 | 1720.306 | depths 0–4 | 32 → 68 | depth 5: h = 81H/32, (1,2,2), m/h² = 2.23; **also** by L112 at depth 0 (h = 4H, (1,1,2), m/h² = 1.147, m even) |
| N₂ = 2072472325666714671554449650328 | 1674.130 | depths 0–3, **even with L112** | 31 → 58 | depth 4: h = 81H/16, (1,2,2), w = 18695881767, m/h² = 0.4555; explicit offsets (64348, 214346, 2594033202), seven-term sum verified |

**Smallest explicit uncovered region found.** The residue class b = N₂ mod 2⁴²·3⁵ at H = 2³⁰, t ∈ [1674.13, 1709.49]. Here 27.6 units of t remain uncovered by D + L112 at depth 3. The centre that closes it is 81H/16 (depth 4).

## 4. What changing the centre buys

- **Each depth adds 3-smooth ratios** j/2^d (9/2, 27/2, 27/4, 81/8, 81/16, 81/32, …). On the census this cuts failing classes by about 5× per depth.
- **Depth-0 gaps** (histogram over 160000 classes, H = 2³⁰):
  - occur only in t ∈ [512, 756), [1117, 1357), [1596, 1818), [2282, 2685), [3838, 4096);
  - **none** in [756, 1117), [1357, 1596), [1818, 2282), [2685, 3838).
- **Deep failures sit at t ≈ 1625–1760**, a centre desert:
  - (1,1,1) needs r³ ∈ [t/2, t], i.e. r ∈ [9.47, 11.93], where the only 3-smooth ratios are 81/8 (depth 3) and 729/64 (depth 6);
  - (1,1,2) needs r ∈ [7.3, 7.99], where there are none;
  - (1,2,2) has only r = 6.
- **Effect of the lemmas on the hard classes** (`withL112.py`, `withO112.py`):
  - **L112** closes N₁'s class entirely, already at depth 0, and closes several depth-2 gaps.
  - **O112** [conj] would close N₂'s class at depth 2, and every other known deep gap. It cuts depth-0 gap classes from 39 to 23 per 20000.

## 5. Why a scale-uniform proof did not go through

**Normalised state** [paper].
- Each candidate of root ι at centre r = 2^ε·3^f has:
  - comb positions σ_ι mod 2^{ε+1} (even root) or mod 2^ε (odd roots);
  - m mod 2⁸ ≡ (S/h)(U − k)(3ŵ² − 1)/6 + Σc/3, where U consists of the bits of ω_ι just above position a+ε.
- **For ε < 0** those bits are fractional bits of σ_ι, so the class is fixed by the geometry.
- **For large ε** they are free top bits T_ι.
- For the even root, (3ŵ² − 1)/3 mod 2⁸ depends only on ŵ mod 16 (one free bit); for odd roots it depends on ŵ mod 8.

**Per-root factorisation** [paper]. When the three roots' free data are over-approximated as independent (which is safe for coverage), an uncovered state is uncovered root by root.

**3-adic admissibility** for f ≥ 1 depends on:
- one free residue ρ_ι mod 3⁵ per root (the other levels follow from the σ-bits and H mod 3⁵);
- the global data n mod 3⁵ and a mod 162.

**This freedom is genuine.** The pure 2-power menu (centres 2^ε, ε = −3…4), which avoids 3-adic data, is defeated by realisable classes even in its best ranges:

| Range of t | Classes with a gap meeting it |
|---|---|
| [919, 1013] | 106, 218, 139 per 15000 at H = 2³⁰; 99 per 15000 at H = 2⁵⁰ |
| [1878, 2209] | 41, 94, 29 per 15000 at H = 2³⁰; 0 at H = 2⁵⁰ |

So a proof must include 3-centres and their free 3-adic data.

**Size of the required certificate.** The full cell enumeration is:
- (t-cell) × (σ-cells at resolution ≤ 1/4 for depth-3 classes);
- × per-root (μ/ν bits, ≤ 8 T-bits, ρ mod 3⁵);
- × global (n mod 243, a mod 162).

That is about 10¹⁰ or more candidate evaluations, and it was not attempted.

**Most favourable target statement** (open):

> For every a ≥ a₀ and every n with 4 | n and 756H³ ≤ n ≤ 1117H³ (relative width 1.48), some depth-0 candidate certifies.

- [num] No gap in 160000 classes at H = 2³⁰.
- Pure 2-power centres alone fail on [781, 1081] (gaps in 1–14 classes per log-bin out of 3000), so 3-centres (6, 9, 12, …) are essential there.

## 6. New lemmas

**L112** [paper; 1929 exact checks, 0 counterexamples]. If m is even, m ≠ 4^e(16l+14) and 2m ≤ 3h², then m = x² + y² + 2z² with |x|, |y| ≤ h and |z| ≤ 2h.

*Proof.*
1. 2m is a sum of three squares, by Legendre (2m ≠ 4^e(8l+7) ⇔ m ≠ 4^e(16l+14) for even m).
2. Since 4 | 2m, all three coordinates A, B, E are even. Take E the largest.
3. Then E² ≥ 2m/3, so (|A| + |B|)² ≤ 2(A² + B²) ≤ 8m/3 ≤ 4h².
4. Put x = (A+B)/2, y = (A−B)/2, z = E/2. Then |x|, |y| ≤ h, and |z| ≤ √(2m)/2 ≤ 2h. ∎

**Limits [num, `rot5cls.py`].** Denominator-5 rotations give no bound beyond λ = 1 for any class of m mod 5. Together with REPORT2, no bounded lemma for (1,1,1) with m ≡ 1 (mod 3) is available from denominator-3 or denominator-5 rotations.

## 7. The precise lemma that would most directly help

> **O112 [conj].** If m is odd and 2m is a sum of three squares (m ≠ 4^e(16l+14)) with m ≤ (3/2)h², then m = x² + y² + 2z² with |x|, |y| ≤ h and |z| ≤ 2h.

- **Evidence:** 15058 exact checks (h < 90), 0 counterexamples.
- **Equivalent statement:** 2m = A² + B² + E² with A, B odd has a representation whose even coordinate satisfies E² ≥ 2m − 2h².
- **Payoff:** with it, every deep obstruction found (N₂'s class) closes by depth 2.

**Even with O112, no uniform theorem follows:** depth-0 gap classes remain (23 per 20000). The remaining step is the exhaustive state certificate of §5 on a gap-free t-interval such as [756, 1117].
