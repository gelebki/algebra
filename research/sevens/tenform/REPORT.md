# Ten-form route (idea_B.md): audit and decision

Scripts are in this directory. Everything is exact integer or rational arithmetic in Python, plus PARI (`qfauto`, `qfisom`, `qflllgram`) and passagemath's `Genus` for the local mass factors. **Nothing here is Lean-checked.**

## Verdict

- **No success.** This round gives neither Success A nor Success B.
- **No kill.** The kill criterion is *not* met: there is no locally obstructed or spinor-exceptional infinite family for 5T+2S+2S.
- **Not effective with known tools.** The obstruction is analytic:
  - every target form lies in a spinor genus with ≥ 2 classes, and its theta series has a nonzero cusp component orthogonal to unary theta series;
  - an effective bound therefore needs an effective lower bound for L(1, χ_{−5N}) (the Siegel-zero problem), exactly as for Ramanujan's x²+y²+10z²;
  - Kane–Sun (Trans. AMS 362 (2010), arXiv 0808.2761, p. 15) list *this very form*, 2x²+2y²+5T_z, with "max E = 2748" as a computational observation. They note that only GRH (Ono–Soundararajan / Waldspurger) would make it effective.
- **Finite isometry route.** The finite congruence-and-isometry route is reduced to a sharp necessary condition (§3, Lemma). That condition is not yet decided.

## 1. Audit of the reduction

### Reconstruction

Fix a form F and a scale r = 3^b. Write F as a sum of T-pieces k·T(x) (k odd) and S-pieces j·e².

- **T-piece k.** The pair has sum s = k·r and R = (s−1)/2. Then Q(R+1+x) + Q(R−x) = (s³−s)/24 + s·T(x), valid for 0 ≤ x ≤ R.
- **S-piece j.** Take R = j·r. Then Q(R+e) + Q(R−e) = (R³−R)/3 + R·e², valid for 0 ≤ e ≤ R.
- **Constant.** C_F(r) = Σ_T ((kr)³ − kr)/24 + Σ_S ((jr)³ − jr)/3. Both summands are integers (checked).
- **The free term.** w is the least w ≥ 0 with Q(w) ≡ n − C_F(r) (mod r). Q mod 3^b has period 3r and exactly 3 root classes, whose sum is 3r·s with s ∈ {1, 2}. Hence w ≤ 2r − 1 and Q(w) ≤ Q(2r−1) < (4/3)r³.
- **The quotient.** K = (n − C_F(r) − Q(w))/r ∈ ℤ.
- **Cap.** Every representation of K by F has admissible coordinates iff K < cap_F(r), where cap_F(r) = min over pieces of k·(kr+1)(kr+3)/8 (T-pieces) and j·(jr+1)² (S-pieces).
- **Guaranteed interval.** I_F(b) = [C_F(r) + Q(2r−1) + r(H_F+1), C_F(r) + r(cap_F(r) − 1)]. If F represents every K > H_F, then every n ∈ I_F(b) is Q(w) plus three pairs: 7 terms with nonnegative indices.

`e2e.py` rebuilds the seven terms and checks the sum exactly for 300 random n ∈ [4.2·10⁸, 10¹¹]; there were 0 failures.

### Per-form data

λ = n/r³. The asymptotic window is [γ + 4/3, γ + κ], with γ = Σk³/24 + Σj³/3 and κ = min(k³/8, j³).

| Form | γ | κ | λ-window | Observed H_F |
|---|---|---|---|---|
| 5T+2S+2S | 10.542 | 8 | [11.875, 18.542] | 2748 |
| 5T+2S+3S | 16.875 | 8 | [18.208, 24.875] | 6583 |
| 7T+3S+4S | 44.625 | 27 | [45.958, 71.625] | 28577 |
| 7T+4S+5S | 77.292 | 42.875 | [78.625, 120.167] | 15023 |
| 7T+4S+6S | 107.625 | 42.875 | [108.958, 150.500] | 19214 |
| 9T+11T+5S | 127.5 | 91.125 | [128.833, 218.625] | 78502 |
| 11T+5S+7S | 211.458 | 125 | [212.792, 336.458] | 88516 |
| 17T+8S+9S | 618.375 | 512 | [619.708, 1130.375] | 1159182 |
| 19T+8S+11S | 900.125 | 512 | [901.458, 1412.125] | 1112664 |
| 23T+11S+12S | 1526.625 | 1331 | [1527.958, 2857.625] | 1841698 |

### (a) Threshold as a function of H_F (`threshold.py`, `hmax.py`)

**Method.**
- **Exact union for small scales.** For b < b₁ + 3, take the exact union of the integer intervals I_F(b).
- **Tail lemma for b ≥ b₁.** The intervals contain [(γ+4/3)(1+ε)r³, (γ+κ)(1−ε)r³], with ε = max(H_F + 1, Σk/24 + Σj/3 + 1)/((γ+4/3)r²).
- **Cover margin.** The ten log-arcs cover the circle ℝ/log 27 with margin μ = 0.00907. So for every b with log(1+ε) ≤ μ, scale b and above cover everything.

**Thresholds.**

| H_F (uniform; observed value if larger) | N₀: every n ≥ N₀ is covered |
|---|---|
| observed values | **423,218,655** |
| 10⁶ | 7.78·10⁹ |
| 10⁸ | 5.80·10¹² |
| 10¹⁰ | 4.34·10¹⁵ |
| 10¹² | 7.54·10¹⁹ |
| 10¹⁴ | 5.52·10²² |
| 10¹⁶ | 4.05·10²⁵ |
| 10¹⁷ | 1.10·10²⁷ |

**Sufficient H_F for overlap with a verified endpoint** (binary search on exact coverage):

| | Lean `seven_below_6e26` (n < 6·10²⁶) | C-verified reach 1.141·10²⁷ (not Lean) |
|---|---|---|
| uniform H_F | **≤ 5.00·10¹⁶** | ≤ 2.12·10¹⁷ |
| 5T+2S+2S alone (others at observed values) | ≤ 8.80·10¹⁶ | ≤ 7.92·10¹⁷ |
| 5T+2S+3S alone | ≤ 5.00·10¹⁶ | ≤ 2.12·10¹⁷ |
| others alone | 8.6·10¹⁷ … 6.8·10¹⁸ (endpoint not binding) | same |

**Consequence (paper reduction, Lean-ready).** If each of the ten forms represents every K > 5·10¹⁶, then every n is a sum of at most 7 tetrahedral numbers. The cases n < 6·10²⁶ are already covered by the Lean theorem `seven_below_6e26`.

### (b) Which forms are needed (`asym_cover.py`, `recombine.py`)

**Leave-one-out.** Dropping any one form leaves an uncovered λ-interval (mod ×27) at every large scale:

| Dropped form | Uncovered λ |
|---|---|
| 5T+2S+2S | [12.46, 18.21] |
| 5T+2S+3S | [18.54, 22.95] |
| 7T+3S+4S | [1.937, 2.096] |
| 7T+4S+5S | [3.920, 4.036] |
| 7T+4S+6S | [4.451, 4.772] |
| 9T+11T+5S | [5.574, 7.881] |
| 11T+5S+7S | [8.097, 11.875] |
| 17T+8S+9S | [24.875, 27] ∪ [1, 1.237] |
| 19T+8S+11S | [1.551, 1.702] |
| 23T+11S+12S | [2.653, 2.912] |

**Recombination.**
- Over all 73 numerically almost-universal candidates (`cands73.json`), the minimum circle cover has **10** forms; there are 15 distinct minimal covers.
- No cover exists using only forms with H ≤ 10⁵.
- 5T+2S+2S is *not* strictly indispensable: there is a 10-form cover without it.
- So **Success B is impossible within this candidate pool**: any cover needs ten almost-universality theorems.

## 2. F = 5T+2S+2S

### Equivalence

K = 5T(u) + 2v² + 2w² (u, v, w ≥ 0) ⇔ N := 8K + 5 = 5x² + 16y² + 16z² (x, y, z ∈ ℤ).

- (⇒) Take x = 2u+1, y = v, z = w.
- (⇐) N ≡ 5 (mod 8) forces 5x² ≡ 5 (mod 8), so x is odd. Put u = (|x|−1)/2, v = |y|, w = |z|.
- Signs and parity only change the count (by a factor of 8, or less on axes), never existence.

### Local conditions

- **p ∤ 10.** L0 = ⟨5,16,16⟩ is unimodular at p and represents all of ℤ_p.
- **p = 5.** 16(y²+z²) is isotropic (−1 is a square mod 5), so everything is represented.
- **p = 2.** Every unit ≡ 5 (mod 8) is 5·(a square), so 5x² alone represents all N ≡ 5 (mod 8).
- **Anisotropy.** L0 is anisotropic only at 2 (Hilbert symbol (−1,−5)₂ = −1). But N is odd, so 2-divisibility is bounded.
- **Consequence.** *Every N ≡ 5 (mod 8) is locally represented*, while N = 13 (K = 1) is not represented globally.

### Genus (`classes.py`, `genus_5_16_16.py`)

**Genus symbol.** At 2: [1^-1]_5 : [16^2]_2. At 5: 1^2 5^1. The mass is 3/8 (Conway–Sloane local factors via passagemath; standard mass 1/6).

**Classes** (Kneser 3-, 7-, 11-neighbours; PARI isometry tests). The enumeration is complete because Σ 1/|O(L)| = 3/8 = mass.

| Class | Gram | \|O\| | Spinor genus |
|---|---|---|---|
| L0 | diag(5,16,16) | 16 | A |
| L3 | [[4,−2,0],[−2,5,0],[0,0,80]] | 8 | A |
| L1 | [[4,0,−2],[0,16,0],[−2,0,21]] | 8 | B |
| L2 | [[13,5,−5],[5,13,3],[−5,3,13]] | 16 | B |

**Spinor genera** (`spinor.py`).
- Neighbours at p ≡ 1, 5 (mod 8) (p = 13, 17, 29, 37, 41) stay inside {L0,L3} and inside {L1,L2}.
- Neighbours at p ≡ 3, 7 (mod 8) (p = 3, 7, 11, 19) always switch between the two sets.
- So there are exactly two spinor genera, A = {L0, L3} and B = {L1, L2}, with spinor kernel field ℚ(i).
- **Spinor-exceptional square class:** t = 5 only, i.e. N = 5m².
  - −5t must be −□, so t ∈ 5□.
  - Numerically, the two spinor-genus averages agree at every N ≡ 5 (mod 8) below 1.6·10⁵ outside 5□.
  - Spinor genus B misses 5m² (98 values below 3·10⁶: 5, 125, 845, …).
  - Spinor genus A represents them, and L0 does so trivially via (m, 0, 0).

### The four notions, separated

1. **Local representation.** Holds for all N ≡ 5 (mod 8) (proved above).
2. **Some class in the genus.** Holds for all such N (proved above).
3. **The spinor genus of L0, i.e. L0 or L3.** Holds for every N ≡ 5 (mod 8), unconditionally and algebraically:
   - for N ∉ 5□, r_spn = r_gen > 0 (Siegel's formula and Schulze-Pillot's spinor theory);
   - for N ∈ 5□, use (m, 0, 0).
   - Numerically: 0 misses for L0 ∪ L3 up to 3·10⁶.
4. **L0 itself.** There are 55 exceptions up to N = 3·10⁶, the largest being K = 2748 (N = 21989). They lie in 51 distinct squarefree classes.
   - **Effective "all K > H":** OPEN.
   - Within spinor genus A, θ_L0 − θ_spn is a cusp form in U^⊥ (the orthogonal complement of the unary theta series). It is **nonzero**: at N = 13, which is not in 5□, r_L0 = 0 but r_L3 = 4.
   - So Duke–Schulze-Pillot applies only ineffectively (the Siegel lower bound for the Eisenstein part).

**Why notion 3 does not help the construction.**
- The partner class is L3 = (2x−y)² + 4y² + 80z². On N ≡ 5 (mod 8) it is equivalent to K = T(u) + 4T(v) + 10z² (exceptions K ∈ {2, 8, 9, 26, 198}, checked).
- That form has a coefficient-1 T-piece: cap κ = 1/8 < 4/3. So it cannot sit in a tetrahedral pair window.
- The algebraic theorem about the spinor genus therefore cannot replace the class statement.

### All ten forms (`allgenera.py`, all mass-certified)

| Form | Classes in genus | Classes in the spinor genus of the target (lower bound) |
|---|---|---|
| 5T+2S+2S | 4 | 2 |
| 5T+2S+3S | 3 | 3 |
| 7T+3S+4S | 7 | 7 |
| 7T+4S+5S | 12 | 12 |
| 7T+4S+6S | 9 | 9 |
| 9T+11T+5S | 34 | 34 |
| 11T+5S+7S | 25 | 25 |
| 17T+8S+9S | 38 | 19 |
| 19T+8S+11S | 40 | 40 |
| 23T+11S+12S | 87 | 87 |

None of them has a one-class spinor genus, so none is effective by algebra alone.

## 3. Effective route from the genus to the target class

**Published theorems.** No published effective or unconditional theorem covers this form. Kane–Sun 2010 list exactly this form (2x²+2y²+5T_z, max E = 2748) as conjectural and say that GRH plus the Ono–Soundararajan method would make it effective. No later unconditional result was found (search Dec 2026).

**Model of a finite congruence-and-isometry argument.** It certifies N ∈ Q(L0) through finitely many lattice cosets X ⊂ L0 ⊗ ℚ (sublattice cosets, images of rational isometries, Watson/neighbour descents). Each X has the property:

> P(X): N locally represented by gen(X), and N not in the finitely many spinor-exceptional square classes Ex_X ⇒ N ∈ Q(L0).

This is what spinor-genus-equals-class plus an embedding in L0 provides.

**Lemma (local-closure obstruction).** If finitely many such X certify every large N ≡ 5 (mod 8), then **each of the 55 exceptions N_e of L0 is a spinor-exceptional value of some X that locally represents it.**

*Proof.*
1. Suppose the conclusion fails for some N_e.
2. Then, for each X, N_e ∉ Loc(X). Otherwise P(X) would give N_e ∈ Q(L0), which is false.
3. Q(X ⊗ ℤ_p) is compact, so its complement is open. At primes p away from 2·disc·(denominators), X_p is a unimodular ternary coset and represents all of ℤ_p.
4. So there is a modulus M, with 8 | M, such that no N ≡ N_e (mod M) is locally represented by any X.
5. That infinite progression is never certified, a contradiction. ∎

**Consequences.**
- A finite certificate would need certifying cosets whose spinor-exceptional square classes contain 51 distinct squarefree classes (13, 29, …). Each such X needs ≥ 2 spinor genera.
- The natural transfer L3 → L0 is through 13-neighbours (L0 and L3 are 13-neighbours). It certifies only N that have a representation lying in a good residue class mod 13.
- Bounding the number of such representations from below is again a weight-3/2 coset theta problem with a nonzero cusp part.
- So the "finite congruence" argument ends up needing the same analytic input. This is not a proof that no certificate exists, but no candidate meets the Lemma's condition.

## 4. Decision

- **Success A.** Not achieved. The target statement for 5T+2S+2S is precisely of Ramanujan-x²+y²+10z² type, which has been open unconditionally since 1997 (GRH only).
- **Success B.** Impossible within the 73-form pool (the minimum cover has 10 forms); it would need ten such theorems.
- **Kill.** Not triggered: there is no infinite obstructed family (notion 3 holds for every N ≡ 5 (mod 8)).
- **Route status.** Not effective with known unconditional tools. Under GRH it is redundant: GRH already gives seven via `SplitPrimeHyp`.

**No Lean this round.** No new unconditional lemma survived that is worth formalising. The one Lean-ready statement is the conditional reduction "ten forms with H_F ≤ 5·10¹⁶ ⇒ seven for all n".
