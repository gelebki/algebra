# Idea B: a deterministic covering with many moduli (7 tetrahedral numbers)

Scripts are in `scratchpad/ideaB/`. Q(x) = (x^3-x)/6, T(x) = x(x+1)/2, S(x) = x^2.

## 0. Summary

* **Negative result (proved).** The original single-modulus scheme (odd m, three pairs with sum m, one free term) cannot be made deterministic with a fixed family of moduli. Q is never surjective mod p for p >= 5. The only moduli that work for every n are 3^b (and 2^a). With the Gauss form TTT, the available window is too small by a factor of about 10.7.
* **New idea (works numerically, proof is conditional).** Keep the modulus r = 3^b. Let the three pair sums be different multiples of r: odd sum k·r gives a term k·r·T(x), and even sum 2j·r gives a term j·r·S(e). Then
  - the congruence is always solved deterministically by a 3-adic root w < 2r;
  - the quadratic part becomes a ternary form F (for example 5T+2S+2S) with no coefficient 1, so every variable has a large cap and the window is wide enough.

  With 10 such forms, the windows cover every scale for all n >= 4.24e8 (exact interval check up to about 1e94; the windows are scale-invariant beyond that). The construction then writes n as a sum of <= 7 tetrahedral numbers. **The one unproved input is that each of the 10 ternary forms represents every integer above an explicit small bound** (numerically, exceptions stop at <= 1.84e6, with checks up to 3.2e7). The general theorem for such forms (Duke–Schulze-Pillot) is ineffective. So this is a clean reduction of "7 for large n" to finitely many ternary-form statements, but it is not yet an effective, elementary proof.

## 1. Basic facts (proved, checked in `facts.py`)

1. **The constant drops out mod m.** For odd m, (m^3-m)/8 = m·(m^2-1)/8 ≡ 0 (mod m). So the original criterion is just Q(w) ≡ n (mod m) plus the size conditions.
2. **Pairs with even sum.** Q(R+e) + Q(R-e) = (R^3-R)/3 + R·e^2. Pairs with odd sum s = 2R+1: Q(R+1+x) + Q(R-x) = (s^3-s)/24 + s·T(x).
3. **Dickson obstruction.** x^3 - a·x is a permutation polynomial mod p only if a = 0 and p ≡ 2 (mod 3). Hence Q mod p (p >= 5) hits exactly (2p±1)/3 residues; checked for p <= 113. For composite m coprime to 6, n is good mod m only if it is good mod every prime factor, so composite m only add restrictions.
   * Consequence: for any finite set of moduli (other than 3-powers), CRT gives a positive-density periodic set of n that fails all of them.
   * This is the exact place where tetrahedral numbers differ from cubes. In Linnik/Watson's 7-cubes argument, x -> x^3 is a bijection mod every p ≡ 2 (mod 3). Q has no such primes.
   * With windows that grow with n, the condition becomes "x^3 - x - 6n has a root modulo some m in [c·n^(1/3), C·n^(1/3)] = |disc|^(1/6) scale, with a position condition on the root". This is beyond Burgess and beyond equidistribution of roots of polynomial congruences (Hooley) at this uniformity.
4. **3-adic structure.** The maps t -> Q(3t+j), for j = 0, 1, 2, are bijections of Z_3. Proof: Q(3t) = (9t^3 - t)/2 and Q(3t+1) = (9t^3 + 9t^2 + 2t)/2; each is a bijection mod 3 with unit derivative, and Q(3t-1) = -Q(1-3t) handles the third class.
   * So Q(w) = c has exactly 3 roots in Z_3, one in each class mod 3, and their sum is 0 (the cubic w^3 - w - 6c has no w^2 term).
   * Reduce the roots mod 3^(b+1) into [0, 3^(b+1)): their sum is 3^(b+1) or 2·3^(b+1). Hence **the smallest root is < 2·3^b**.
   * Q mod 2^a: t -> Q(2t) is a 2-adic bijection.
5. **Why the original 3-power version fails.** With modulus r = 3^b and the form TTT, the window for n - Q(w) - C has length r^3/8. But w < 2r means Q(w) can be as large as 4/3·r^3, about 10.7 times bigger.
   * Every universal mixed form (enumerated in `forms.py`: TTT, S+T+T, S+S+T, T+T+5T, ...) has a coefficient-1 variable. Its cap is r^2/8 (if it is T) or r^2 (if it is S), so κ <= 1 < 4/3.
   * Reducing only mod 3^(b-1) (the offset trick) shrinks the needed range to 0.049·r^3. But it then needs universal forms in all three classes of the constant mod r/3 at the same scale, and the finite list of universal forms does not supply that.

## 2. The new construction (deterministic up to ternary forms)

Fix r = 3^b and a form F = Σ k_i·T (k_i odd) + Σ j_i·S, built from pairs with sums k_i·r and 2j_i·r.

* **Representation:** n = Q(w) + C_F(r) + r·F(vars), where
  - C_F(r) = Σ (s^3-s)/24 + Σ (R^3-R)/3, which is ≈ γ·r^3 with γ = Σ k^3/24 + Σ j^3/3;
  - the variable bounds are x <= (k·r-1)/2 and e <= j·r.
* **Window:** if 0 <= K <= κ·r^2, with κ = min over the variables of (k^3/8, j^3), then every representation of K respects the bounds.
* **Congruence:** take w = the smallest 3-adic root of Q(w) ≡ n - C (mod 3^b). It satisfies w < 2r, so Q(w) <= 4/3·r^3.
* **Sufficient condition:** n is represented if, for some b and F,

  C + Q(2r) + K0(F)·r <= n <= C + cap·r,

  and F represents every K > K0(F). In scale terms this is n/r^3 ∈ [γ+4/3, γ+κ], which is non-empty once every coefficient is at least 3 (for T) or at least 2 (for S).
* **Search:** I tested about 1,000 forms (`forms3.py`, `forms4.py`, `targeted*.py`, `verify*.py`). 73 of them look almost universal numerically: the exception counts are identical at limits 4e6 and 3.2e7.
* **Covering:** a greedy cover (`construct.py`, `cover.py`, `exact_threshold.py`) uses these 10 forms:

  | Form | Largest exception |
  |---|---|
  | 5T+2S+2S | 2748 |
  | 5T+2S+3S | 6583 |
  | 7T+3S+4S | 28577 |
  | 7T+4S+5S | 15023 |
  | 7T+4S+6S | 19214 |
  | 9T+11T+5S | 78502 |
  | 11T+5S+7S | 88516 |
  | 17T+8S+9S | 1159182 |
  | 19T+8S+11S | 1112664 |
  | 23T+11S+12S | 1841698 |

  All exception sets are unchanged up to 3.2e7. The exact union of the guaranteed intervals over b <= 66 leaves no gap above 4.24e8.
* **End-to-end check:** the full construction (find the 3-adic root, compute K, search for a bounded representation, rebuild 7 tetrahedral terms and check the sum exactly) succeeded on 60 random n in [1e12, 1e19]. No failures.

**Status.** Every step is elementary and effective, except "F represents all K > K0(F)" for the 10 forms.
* These forms cannot be one-class genera. Each misses K = 1, and a local obstruction would remove a whole p-adic neighbourhood, so there would be infinitely many exceptions. Their finitely many exceptions are therefore global ones.
* Almost-universality therefore needs Duke–Schulze-Pillot-type results. These are ineffective (Siegel zero), or effective under GRH (e.g. Kane-type bounds). One also has to check the anisotropic primes (descent for p^(2a)·u) and that there are no spinor exceptions; the data shows no infinite families.
* So the construction proves "7 for all sufficiently large n" if the 10 forms are almost universal (a statement of Duke–Schulze-Pillot type, not yet checked for these forms). It gives an explicit bound only under GRH-type effective ternary bounds, or with a new effective argument for these specific forms.

## 3. Quantification of the original criterion near 1e12 (`count1e12.py`)

Five random n in [1e12, 2e12], with the safe bound K <= T(r):

* 1340–3221 valid (m, w) pairs, over 969–1890 distinct odd m;
* 344–440 of those m are prime, and 654–1291 are coprime to 3;
* the smallest valid m was 1079–2035, out of (8n)^(1/3) ≈ 2.0–2.5e4.

So there is a large surplus of valid moduli, but no structured subfamily (primes, m = 3^b·k with k small, or divisors of n - Q(c) for small c) has a provable reason to always contain one. Section 2 replaces that need with the 3-adic root plus wide ternary windows.

## 4. Provable vs empirical

* **Proved:**
  - the facts in §1;
  - the deterministic 3-adic congruence step with w < 2·3^b;
  - the window arithmetic in §2;
  - the claim that no fixed finite family of moduli in the single-pair-type scheme works;
  - with a standard large-sieve argument over the primes in the window (sketched here, constants not computed), an exceptional set of size O(X^(2/3)·log X) for the original criterion.
* **Computed exactly:** coverage of all n from 4.24e8 up to about 1e94 by the guaranteed intervals of the 10 forms; scale invariance covers larger n.
* **Empirical:** almost-universality of the 10 ternary forms (verified to 3.2e7).
* **Open:** an effective, ideally elementary, proof of that almost-universality. With it, and Pollock's conjecture verified to 4.7e20, the threshold 4.24e8 would give "every n is a sum of <= 7 tetrahedral numbers".

---

# Follow-up: replacing the almost-universal forms by proven-regular forms (Kim, arXiv 2204.08018, Table 1)

Scripts are in `scratchpad/ideaB2/`.

## Verdict

**The gap is not closed.** I did not obtain an N0.

* Restricting to the 52 regular forms that are 2-adically universal: the steering provably fails in the worst case. This is not just a weak proof: Monte Carlo shows about 15% of n have no option at all.
* Using all 223 usable regular forms: every sampled n had a representation, with at least 2 options each, at sizes 1e9 and 1e12 (1e15 and 1e18 pending, see §5). No worst-case proof was obtained.

What is missing is a finite worst-case check that couples the 2-adic and 3-adic residue data across scales.

## 1. Dictionary and exact represented sets

**Dictionary.** A form K = Σ k_i·T(x_i) + Σ j_l·y_l² corresponds to N = 8K + Σk_i = Σ k_i·X_i² + Σ 8j_l·Y_l². For an all-square form, take N = K directly.
* `cands.py` takes every scaled entry d·⟨a,b,c⟩ from Kim's 97 regular forms (d ≤ 400). Odd coefficients >= 3 become T-pieces; coefficients 8j with j >= 2 become S-pieces.
* It keeps a form only if N ≡ Σk (mod 8) forces every T-coordinate to be odd. Then every representation of N is a representation of K.
* Using scalings is fine: d·f is regular when f is.
* Result: 223 forms with cap κ > 4/3 + 0.05, all of whose bad primes lie in {2, 3}, and γ <= 2e4.

**Exact local predicates (checked).**
* For each form, `local2.py` computes Hensel certificates: residue classes of K mod 2^7 and mod 3^6 on which every lift is p-adically represented.
* Primes not dividing 2·disc are automatic: a unimodular ternary form over Z_p represents everything.
* By regularity, a K whose residues are certified at both primes is represented. This is the sufficient test used below.
* I also fitted closed-form descriptions. Each agrees exactly with brute force for K <= 2e5–3e5 (`fitlocal.py`, `verify_local.py`):
  - 3T+2S+6S ↔ ⟨3,16,48⟩, with N = 8K+3. K fails iff v_3(N) is even and the 3-free part of N is ≡ 2 (mod 3). In particular K ≡ 1 (mod 3) always fails, and K ≡ 3 (mod 9) gives an infinite tower. **Confirmed.**
  - 3T+3T+7T ↔ ⟨3,3,7⟩, with N = 8K+13. All three coordinates are forced odd. K fails iff the same 3-rule holds (in particular K ≡ 2 (mod 3) fails), **or** v_7(N) is odd and the 7-free part of N is a non-residue mod 7. So there is an extra 7-adic obstruction.
  - 3T+5S+15S ↔ ⟨3,40,120⟩, with N = 8K+3. K fails iff the 3-rule holds, or v_5(N) is even and the 5-free part of N is ≡ ±1 (mod 5). This excludes about 64% of K.
  - 2S+3S+3S ↔ ⟨2,3,3⟩ (regular, 2-adically universal). K fails iff K = 9^a·(3m+1).

**Structural fact.** No usable regular form is close to universal. Each one excludes a positive density of K, and the excluded set always includes a deep tower (9^a or p^(2a) times a class), which is unavoidable because the forms are anisotropic at those primes. Usable means κ > 4/3, i.e. no coefficient-1 piece.

## 2. Steering resources

**Shared roots (proved).** Forms F and G at the same scale r = 3^b share the 3-adic root w exactly when C_F ≡ C_G (mod r). This happens iff ε_F = ε_G, where ε = Σk − Σj (mod 3). Their K-values then differ by an explicit integer:
* K_G = K_F + (C_F − C_G)/r;
* modulo 3^6 this equals (E_G − E_F)/24, where E = Σk + 8Σj, once b >= 4.
* The 2-adic part of the shift depends only on b mod 128.

**Three roots and lifts (proved).** The 3-adic roots of Q(w) = N can be written ω_j = w_j + 3r·u_j, where w_j ∈ [0, 3r) is the integer root used. Then:
* exactly, K_j = u_j·(3w_j²−1)/2 + (9/2)·r·w_j·u_j² + (9/2)·r²·u_j³;
* so K_j ≡ u_j·c_j (mod 3^e) for e <= b+2, with c_j = (3w_j²−1)/2 a unit (c ≡ 4 (mod 9) for the root ≡ 0 mod 3, and c ≡ 1 for the others);
* the lift w_j + 3r·i gives K ≡ (u_j − i)·c_j;
* since Σω_j = 0, we get **Σ u_j = −s exactly**, where s = Σw_j/(3r) ∈ {1, 2};
* hence **K_0/c_0 + K_1/c_1 + K_2/c_2 ≡ −s (mod 3^e)**, and in particular K_0 + K_1 + K_2 ≡ −s (mod 3).

So the three K_j are never all ≡ 1 (mod 3), or all ≡ 2. Using the e2 relation shows this is the only constraint: given s, the pair (K_0, K_1) mod 3^e is otherwise arbitrary. Hence a conservative worst-case model with an adversary choosing (K_0, K_1) is essentially exact for a single scale and ε class.

## 3. Worst-case coverage checks

Everything is in the asymptotic window model λ = n/r³. An option (form F, root j, lift i) is usable iff λ ∈ [γ_F + (x_j+3i)³/6, γ_F + κ_F + (x_j+3i)³/6], where x_j = w_j/r. The adversary picks s, the x_j with Σx_j = 3s, and the residue data.

* **`groupcover2.py`** (one root w < 2r; groups of forms sharing that root; ∀ K mod 2^7·3^6). Zero of the log-period is covered. The best group covers 79% of K residues. The cause is that the 3-adic shifts inside a group are almost all ≡ 0 (mod 9), so the K ≡ 1 (mod 3) class and the towers stay uncovered.
* **`rootcover.py`** (52 2-adically universal forms; all three roots plus lifts i <= 2; exact 3-adic adversary mod 3^4 with the Σu constraint). Zero coverage. Reasons:
  - The only 2-adically universal forms with ε = 1 are 2S+3S+3S (γ ≈ 20.7) and 3T+2S+6S (γ ≈ 75.8). Their windows never overlap.
  - All ε = 0 forms of this kind have every coefficient divisible by 3, so they only produce K ≡ 0 (mod 3).
  - The adversary then picks residues with K_j ≢ 0 that satisfy the Σ constraint (e.g. (1,2,2) for s = 1), or pushes one K into a tower.
  - One positive observation: two forms sharing the roots, whose towers sit in different classes mod 9 (2S+3S+3S has its tower at 0 mod 9, 3T+2S+6S at 3 mod 9), would win outright, because the Σ constraint forbids K_j ≡ 1 for all three roots. No such pair has overlapping windows.
* **`montecarlo.py`** (actual random n; every scale, form, root and lift; certificate test). With the 52 2-adically universal forms only, 114/800 n near 1e12 and 235/1500 near 1e9 had **no** certified option. Since the single-system model is exact, this restriction genuinely fails for a positive proportion of n.

## 4. Empirical status with all 223 regular forms

With all 223 forms, including those with 2-adic conditions:

| Size of n | Trials | No certified option | Fewest certified options | Mean options | Mean certified |
|---|---|---|---|---|---|
| ~1e9 | 1500 | 0 | 2 | 284 | 24.4 |
| ~1e12 | 800 | 0 | 2 | 294 | 24.6 |
| ~1e15 / 1e18 | still running | — | — | — | — |

At 1e15 and 1e18, no n with <= 2 certified options had appeared at the time of writing.

## 5. The precise remaining gap

A rigorous proof along these lines needs a finite worst-case covering check that keeps track of all of the following at once:
1. **2-adic data per system:** n mod 2^7, the 2-adic residues of the roots (two free, the third fixed by Σw = 3rs), and b mod 128.
2. **3-adic data per system:** (K_0, K_1) mod 3^e and the c_j classes.
3. **Positions:** the continuous root positions x_j.
4. **Correlation across systems:** different scales b and different ε classes use roots of different targets n − C. The single-system model treats them as independent adversaries, and in that model every single system loses. The Monte Carlo successes come from combining about 10–20 systems per n.

A proof would have to show that those systems cannot all be defeated simultaneously. Their roots are linked (targets n − εr/3 share roots mod 3^b; adjacent scales share digits), but only through carries that I have not been able to control. I did not get such a finite argument, so no N0.

## 6. Suggested next steps

* Look in Kim's list (and its scalings) for **ε = 1 or ε = 2 forms with overlapping windows and complementary towers mod 9**. Two such forms sharing roots, with all three roots inside both windows, give a clean deterministic win by the Σ constraint (§3). The current list has no such pair. Options: allow larger scalings d, or more general T/S parity patterns, such as forms where T-coordinates are odd only on a mod-16 condition.
* Alternatively, prove the cross-system correlation lemma: for targets n and n − r/3, the roots agree mod 3^b and their next digits are related by an explicit affine map. This would let the ε = 0, 1, 2 systems at one scale be combined; the Monte Carlo suggests that combination is what makes it work.
