# Joint covering with proven-regular ternary forms (7 tetrahedral numbers)

Scripts: `/tmp/claude-0/cover/` (listed in §8). Q(x) = (x³−x)/6, T(x) = x(x+1)/2, S(x) = x², r = 3^b.
Every claim marked **verified** was checked with exact integer arithmetic. Floating point is used only to
choose sampling points and to print summaries; it never decides whether something is represented.

## 0. Verdict

1. **The ε-correlation is real, but it does not rescue the worst case.** I verified the identities
   exactly and rebuilt the joint model in a cleaner coordinate system (§1). In that model, the options
   of all three ε classes at a root are exactly the lifts of one residue class mod r. So they are all
   controlled by that root's local data (U_j, ρ_j mod p^k). That data is free for each root, up to one
   linear relation per prime.
2. **The 295 regular forms with {2,3}-smooth coefficients (γ ≤ 2·10⁴) fail.** This set contains the 223
   forms of idea_B, plus forms with coefficient 1 such as TTT and S+T+T. There are explicit n with **no
   usable option at any scale**, even with the *exact* local criteria rather than finite-depth
   certificates. Examples, verified independently in C and in Python:
   - n = 6507013425711408673 (240 window options, 0 locally represented);
   - n = 81409632969026107814713053 (264 window options, 0);
   - n = 81409633938011627886109831 (256 window options, 0).

   Each failure is a shallow p-adic class (v_p = 0, 1 or 2), so it persists on a whole neighbourhood of
   states. The density of such n is stable at about 1e-5 (exact criteria) for n from 1e18 to 1e30. With
   the depth-(2⁷, 3⁶) certificates it is about 6–10e-5. **So no finite covering certificate exists with
   this form family.**
3. **All 578 Kim-scaled forms with γ ≤ 2·10⁴** (other primes in d allowed, exact local criteria at
   every prime). I found **no** n without an option:
   - 0 n with 0 options and 0 n with exactly 1 option in 300,000 samples around 10²⁴ (λ = n/27¹⁷ uniform on [1,27]);
   - beam and annealing adversarial searches also found none.

   But this is **not** a covering certificate:
   - Single-scale bad states exist for λ = 206 … 2460 (§4).
   - A near-counterexample exists: **n = 269191161749922969879737 has exactly one usable option over
     all scales** (scale 13, form 16S+16S+24S, lift y ≈ 70).

   **No single-scale certificate is possible for any fundamental window [λ0, 27λ0].** Every such
   window contains a verified single-scale bad state (§4.3). A multi-scale worst-case proof for this
   family is still formally undecided: I found no n that is bad at all scales, only the near-miss
   above.
4. **There is no structural mechanism for a deterministic cover.** Each root can be "killed"
   separately (§3), and the cross-root couplings are only ΣU = −σ (3-adic) and Σρ = σr at each other
   prime. So coverage is statistical: it is a product of nearly independent per-option failure
   probabilities. Adding forms lowers the bad density a great deal (from ~1e-5 to below 3e-6 measured;
   heuristically much lower), but I see no reason for it to become exactly zero. **I believe a finite
   worst-case covering with proven-regular diagonal ternaries is not achievable.** I have not proved
   that for the larger family. For the {2,3}-smooth family it is demonstrated by explicit n.

**No N0 is claimed.**

## 1. The exact joint model (all verified in `identities.py`)

- **(1) ε-shift identity.** For r = 3^b with b ≥ 1: Q(w + d·r) − Q(w) ≡ d·r/3 (mod r).
  Checked on 20,000 random cases.
  - Proof: Q(w+dr) − Q(w) = (r/3)·d·X/2 with X = 3w² + 3wdr + d²r² − 1 ≡ −1 (mod 3).
- **(2) Constant term.** C_F ≡ (r/3)·ε_F (mod r), with ε_F = Σk − Σj (mod 3). Checked on 20,000 random forms.
- **New coordinates.** Let ω_j be the three 3-adic roots of Q(ω) = n, with ω_j ≡ j (mod 3). Write
  **ω_j = ρ_j + r·U_j**, where ρ_j ∈ [0, r) and U_j ∈ Z₃. The position is a_j = ρ_j / r ∈ [0,1).
  - Then Σρ_j = σr with σ ∈ {1,2}, and ΣU_j = −σ exactly (verified).
  - Every free term usable at scale b is w = ρ_j + t·r with t ≥ 0. The position is y = a_j + t.
  - The option (F, j, t) is valid **iff ε_F ≡ U_j − t (mod 3)** (verified). So the three ε systems are
    the lifts t ≡ U_j, U_j−1, U_j−2 (mod 3) of the same three residue classes mod r. This is the
    "same roots shifted by 0, r, 2r" statement in a coordinate-free form.
- **K formula.** Let c_j = (3ω_j² − 1)/2, a 3-adic unit ≡ 1 (mod 3); c_0 ≡ 13 (mod 27) and c_1, c_2 ≡ 1 (mod 9). Then, exactly in Q₃:

  K = (U_j − t)·c_j/3 + E_F/24 − ω_j·r·d²/2 + r²d³/6 − r²·γ'_F,  with d = U_j − t and E_F = Σk + 8Σj.

  So **K ≡ (U_j − t)·c_j/3 + E_F/24 (mod 3^b)**. This was verified on 21,024 options mod 3⁶. Consequences:
  - Mod 3^e, the "next digits" of an ε-shifted system are those of the unshifted one, shifted by the explicit constants tc_j/3 and E_F/24.
  - c_j depends only on the low digits ω_j mod 3^{e+1}.
- **Lifts.** K_{t+3} = K_t − (3w² + 9wr + 9r² − 1)/2 exactly, for w = ρ_j + t·r. 3-adically this means K_{t+3} ≡ K_t − c_j.
  - 2-adically, and at every other prime p: K = (n − C_F(r) − Q(ρ_j + tr))·r⁻¹. This depends on n, on r = 3^b, and on ρ_j mod p^k.
- **Adjacent scales are carry-free in these coordinates** (verified). Let q = U_j mod 3. Then
  - a' = (a + q)/3, U' = (U − q)/3, ρ' = ρ + q·r, r' = 3r, and λ' = λ/27;
  - option (F, t') at scale b+1 is literally option (3F, q + 3t') at scale b (same w, K ↦ 3K).

  So the multi-scale model is one scale with the form family closed under multiplication by 3.
  Coarser scales see frac(3^k a_j); finer scales see (a_j + (U_j mod 3^k))/3^k.
- **Full state.** λ; σ; positions (a_0, a_1), with a_2 = σ − a_0 − a_1; U_0, U_1 (U_2 determined);
  the low digits ω_0 mod 3^{e+1}, which fix c_0, c_1, c_2; and for each prime p ≠ 3, the values
  (n, r, ρ_0, ρ_1) mod p^k, with ρ_2 ≡ σr − ρ_0 − ρ_1.
  - I treated the remaining dependence of the positions and the ρ_j mod p on ω_0 as free. That is
    conservative for the adversary. All failures reported below are for actual n, so this
    over-approximation never affects them.

## 2. Forms and local criteria

- **Source.** Kim, arXiv 2204.08018, Table 1 lists 103 lattices. Kim states the six daggered ones
  (35, 59, 63, 65, 87, 98) are irregular, which leaves 97 regular lattices. Regularity is credited to
  Jones (1928) and Jones–Pall (1940), who found exactly 102 regular diagonal ternaries. I did not use
  the 5 forms missing from Table 1.
- **Construction.** I take every scaling d·⟨a,b,c⟩:
  - mixed forms: an odd coefficient becomes a T-piece with k ≥ 1 (k = 1 is now allowed), a coefficient 8j becomes an S-piece, and the T-parity must be forced mod 8;
  - all-S forms, with the j's equal to the scaled coefficients.
- **Regular forms have no exceptions:** a K ≥ 0 that is locally represented is represented. The window
  is 0 ≤ K ≤ cap(F, r), so K0 = 0.
- **Sets used:**
  - `F23_2e4.txt`: 295 forms, {2,3}-smooth, γ ≤ 2e4;
  - `Fall_2e4.txt`: 578 forms, any primes, γ ≤ 2e4;
  - `Fall_2e5.txt`: 1312 forms (not fully tested);
  - `F23_2e5.txt`: 490 forms.
- **Local criteria.**
  - Depth certificates (`forms.py`) work mod 2⁷ on K (N mod 2¹⁰) and mod 3⁶, via Hensel.
  - The **exact** local test (`locrep.py`, and `locrep` in `mcx.c`) uses the recursion "some unit
    coefficient has a unit variable (decided mod p, or mod 8, then Hensel), else divide by p".
  - Checks: it agrees with brute-force global representation for K ≤ 4000 on 120 forms (0 mismatches),
    which also tests regularity numerically. The C and Python versions agree on 20,000 random cases.
    The certificates never certify a K that is not locally represented.

## 3. Why the correlation does not give a deterministic cover

- **Each root is killable on its own.** At a fixed root, every option (all ε, all lifts) is a function
  of the root's own data: U_j for the 3-adic part, and ρ_j mod p^k for each other prime. ρ_j makes
  Z_t = (n − Q(ρ_j + tr))/r free for each root.
- **Single-root test.** `rootsafe.py` asks whether a single root is safe for *all* of its local data
  (forms of {2,3} type, residues mod 3⁵ and 2⁵). The answer was no at every one of the 48 tested
  (λ, a, class) points, for λ ∈ [1.5, 1000] and 1–68 options.
- **The only option that cannot be killed is a universal form with matching ε** (TTT, S+T+T, S+S+T, …).
  These have κ = 1/8, so their λ-bands are too thin to make three consecutive lifts cover all three
  residues of U_j mod 3.
- **Coupling between roots** is only ΣU_j = −σ and, at each prime, Σρ_j = σr. The adversary
  therefore picks per-root killing data from sets of positive density, and these constraints do not
  prevent a joint kill. This is what happens in the examples of §0.

## 4. Quantitative results

### 4.1 {2,3}-smooth family (295 forms)

| sampler | n range | samples | 0 options | 1 option |
|---|---|---|---|---|
| certificates mod 2⁷·3⁶ (`mcc`) | 1e12–2.7e13 | 200k | 12 | 18 |
| certificates | 1e18 | 200k | 18 | 30 |
| certificates | 1e24 | 200k | 21 | 30 |
| certificates | 1e30 | 200k | 12 | 25 |
| exact local (`mcx`) | 1e18 | 140k | 2 | 5 |
| exact local, λ log-uniform, k=17 | ~1e24 | 60k | 0 | 2 |

- Bad n cluster in λ-classes (n/27^k mod ×27) of about [1.28, 1.61], [2.5, 3.6], [4.7, 6.3], [8.7, 9.3], [11.1, 12.2] and [13.9, 17.7].
- Failure reasons for these bad n (`analyze.py`) are shallow, for example 16S+16S+16S with K odd, or 3-adic unit ≡ 1 (mod 3).
- The beam search (`dfs.c`) constructs bad n on demand at λ = 1.4 near 8e25 (4 of 6 seeds).

### 4.2 All-primes family (578 forms)

- **Monte Carlo:** 300k samples at k = 17 with λ ∈ [1,27] (100k each on [1,3], [3,9], [9,27]) gave
  **0** n with no option and **0** with one option. 90k samples aimed at the bad windows of §4.1 also gave 0.
- **Beam search** (population 3·10⁵) died at the scale with λ_b ≈ 10³ for all λ tried (1.4, 2.5). It
  was stopped before finishing at 5.2 and 11.7.
- **Annealing** at a single scale reached a minimum of 5 options.
- **Near miss:** n = 269191161749922969879737 has exactly 1 option over all scales (`mcx`).

### 4.3 Single-scale coverage (b = 14), all-primes family (`dfs.c single` / `prof`)

- **Probability that a scale is bad,** from 2000 samples per λ (`prof_Fall.log`):
  - about 0.2–0.6 for λ < 1.5;
  - about 0.03–0.13 for λ ∈ [2, 10];
  - about 1e-3 for λ ∈ [10, 60];
  - 0 observed for λ ∈ [75, 9e4];
  - ≥ 5e-4 again above 9.6e4.
- **Targeted sampling of 3.2M + 7.2M states found single-scale bad states** at λ = 206.5, 233.8,
  237.5, 239.3, 239.4, 240.1, 246.7, 253.8, 268.5, 297.5, 311.9, 312.3, 328.4, 328.7, 335.4, 336.3,
  386.8, 830.6, 910.8, 1871.9 and 2460.2. Each was re-verified in Python.
  - The bad states at 910.8, 1871.9 and 2460.2 are bad at both scales 14 and 15. One option at
    scale 13 rescues each of them.
- **A further 6M samples on λ ∈ [2461, 66447]** (`single3_Fall_*.log`) found 27 bad states, at
  λ = 42437, 48339, 48423, 48993, 52395, 53400, 54273, 55859, 56192, 57505, 58901, 59019, 59419, 60592,
  60858, 61190, 61196, 61370, 62540, 62883, 63629, 64268, 64731, 64911, 65269, 65758 and 65846.
- **Conclusion: every fundamental window [λ0, 27λ0] contains a single-scale bad state.** Taken
  together with the profile (bad probability ≥ 5e-4 above 9.6e4, and large for λ < 10), this rules out
  a single-scale certificate for every λ0 with this family.
  - The largest gap between known bad λ is (2460.2, 42437.3), a ratio of 17.25, which is less than 27.
  - λ > 2.5e5 was profiled only coarsely.

  So any certificate would have to be genuinely multi-scale, combining scales b−1, b, b+1 through the
  carry-free relation of §1. I did not attempt that exact computation.

## 5. Larger lifts and more forms

- **Lifts:** every lift is already used. The evaluator scans all w ≡ ρ_j (mod r) in the window.
- **More forms help a lot:**
  - going from the 295 {2,3}-smooth forms to all 578 cut the zero-option density from about 1e-5 to below 3e-6 measured;
  - d·(T+T+T) and d·(S+S+S) with d coprime to 6 are among the forms that help, since their local
    conditions are "p | K", independent of the 2- and 3-adic data;
  - the effect at γ ≤ 2·10⁵ (1312 forms) was not measured.
- **But no form makes a root unkillable.** Only universal forms do that, and their windows are too
  thin. So more forms only lower the measure of the bad set.

## 6. Forms whose criteria follow elementarily from Legendre (`elem.py`)

**Test.** Find c and orthogonal u_i ∈ Z³ with |u_i|² = c·a_i, so that c·L ⊂ Z³ with index m. Check
over (Z/m)³ that every v with |v|² ≡ cN has a signed permutation landing in c·L. If so, N is
represented by L whenever cN ≠ 4^a(8b+7) and N lies in a good class mod m. The check itself is a
finite exact computation, so this direction is a rigorous elementary proof.

**Forms that pass.** For these 15 Kim forms, the resulting criterion coincided with the exact local
representation set for every N ≤ 3000:

| Form | c | m |
|---|---|---|
| ⟨1,1,1⟩ | 1 | 1 |
| ⟨1,1,2⟩ | 2 | 4 |
| ⟨1,1,5⟩ | 5 | 25 |
| ⟨1,2,2⟩ | 1 | 2 |
| ⟨1,2,3⟩ | 6 | 36 |
| ⟨1,2,4⟩ | 2 | 8 |
| ⟨1,2,6⟩ | 3 | 18 |
| ⟨1,3,6⟩ | 2 | 12 |
| ⟨1,4,4⟩ | 1 | 4 |
| ⟨1,4,8⟩ | 2 | 16 |
| ⟨1,5,5⟩ | 1 | 5 |
| ⟨1,8,8⟩ | 1 | 8 |
| ⟨1,8,16⟩ | 2 | 32 |
| ⟨2,3,6⟩ | 1 | 6 |
| ⟨3,8,24⟩ | 1 | 24 |

Their scalings d·L are elementary as well. In T/S language this includes TTT, T+T+S (⟨1,1,8⟩ is only
partial, see below), S+S+S, S+S+2S, S+2S+2S, 5T+5T+5T and others.

**Partial results** (this embedding covers only part of the represented set):
- ⟨1,1,4⟩, ⟨1,1,8⟩, ⟨1,1,9⟩, ⟨1,2,8⟩, ⟨1,2,16⟩, ⟨1,4,16⟩, ⟨1,8,32⟩ and others;
- ⟨1,1,16⟩ is not covered at all.

**No embedding found** (c ≤ 16, m ≤ 64) for the other 67 Kim forms. Most of them have 3 | disc with
odd exponent, for example ⟨1,1,3⟩, ⟨2,3,3⟩ and ⟨3,3,4⟩.

## 7. End-to-end sanity check (task 5)

`e2e2.py` takes 300 random n ∈ [1e12, 1e25]. For each it:
- uses only certified options (depth certificates, 295 forms);
- picks the option with the smallest K among those with a repeated coefficient;
- finds the ternary representation by factoring and a two-squares construction;
- rebuilds 7 arguments ≥ −1 and checks Σ Q(arg) = n exactly.

**Result: 300/300 verified.** `e2e_test.py` did the same for 200 n < 1e16. This only confirms that
the construction is correct where an option exists. It says nothing about the worst case.

## 8. Scripts (`/tmp/claude-0/cover/`)

- `identities.py`: the identities of §1.
- Forms and local criteria:
  - `forms.py` builds the forms and depth certificates, writing `forms.json`;
  - `mkforms.py` writes the form lists `*.txt`;
  - `locrep.py` is the exact local test.
- Python evaluation:
  - `evaln.py` is the exact option evaluator;
  - `exactcheck.py` and `analyze.py` diagnose bad n.
- C programs:
  - `mcc.c`: certificate Monte Carlo;
  - `mcx.c`: exact Monte Carlo;
  - `dfs.c`: adversarial beam/DFS search, annealing, single-scale sampling and profiles.
- `rootsafe.py`: single-root worst case.
- `elem.py`: the Legendre-reducibility test.
- `e2e2.py`: the end-to-end test.
- Logs: `mcc_*.log`, `mcx_*.log`, `u_*.log`, `tg_*.log`, `single*_Fall_*.log`, `prof_*.log`, `beam_*.log`, `elem.log`.
