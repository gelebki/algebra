# An interior miss above the endpoint, certified as a reachable family

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[paper]**: published, not re-checked here.
- **[cert]**: exact certificate. It combines exact rational interval bounds with the exact integer identity below.
  It is reproduced by `verify.py`.
- **[exact miss]**: one integer, every menu shot evaluated exactly.
- **[sampled]**: random subclasses, each decided exactly; a sample, not a certificate.

Brady stays parked. The REPORT17 repair (REPORT18/19/22/23) is untouched. Its certificate is re-audited in §1 and
remains valid.

## 0. Outcome

- **No tail theorem: benchmark #5 is not done.** The miss you supplied is not an accident of one integer.
- **It extends to a certified family `F` [cert]:**
  - positive density;
  - reachable at every scale `k ≡ 6 (mod 18)`, `k ≥ 60`;
  - every member is above the paper-level endpoint `4962545917459763548345479408217967022324565755` (smallest
    member about `2.07·10⁵⁴`).
- **On `F` the menu has no working shot.** The menu is: the frozen dyadic shots, the REPORT18 reflection, the
  REPORT19 mixed scales `d = 3, 9`, and dyadic depth up to 12 (also checked at 16 and 20 on smaller boxes).
- **Why it fails.** The frozen dyadic menu has exactly **one** genuine in-window shot on `F`: (3,4,4) at `h/4`. It
  dies because `M ≡ 1 (mod 4)`. The other 12 in-window dyadic shots are `2ˢ`-scaled rows whose base-scale singleton
  is not integral, so they are redundant.
- **Odd prime scales `p ≥ 5` have a structural obstruction [Lean].**
  - If `p ∣ g` and `n mod p ∉ Q(𝔽_p)`, no template at scale `g` is integral, whatever the rows, box or singleton.
  - `Q` is never onto `𝔽_p`.
  - So every finite set of prime scales leaves a positive-density subfamily of `F`. The exact escape fractions `e_p`
    equal the structural fraction for 8 of the 10 primes up to 37.
- **3-power scales are the only scale direction with no structural bar.**
  - `d ∈ {27, 81}` leave exactly `8/27` of `F`'s 3-adic subclasses [cert].
  - `d ≤ 243` leaves about 6% [sampled].
- **First remaining quantified lemma:** §5.

## 1. Global odd-root geometry: `E ∈ {1, 2, 3}` [proof + cert] (`../oddlift/audit_E.py`)

With `r₀ ∈ [0, 2h)`, `r± ∈ [0, h)` and Vieta (`odd_roots_vieta` [Lean]), we get `r₋ = E·h − r₀ − r₊` with
`E = ⌊2t + τ₊⌋ + 1 ∈ {1, 2, 3}`.

- `fullband.py` (REPORT23) tried only `E = 1, 2`. On cells with `2t + τ₊ > 2` both intervals were empty, and the
  `−` side was wrongly treated as covered.
- **Fix:** `minus_intervals` keeps every `E ∈ {1, 2, 3}` compatible with the cell, clipped to `[0, 1]`. The
  boundaries `2t + τ₊ ∈ {1, 2}` are not reachable: they would force `r₋ = h`, which is even.
- **Regression:** `h = 16384`, `r₀ = 16632`, `n = 4398046521900` gives `r₊ = 16205`, `r₋ = 16315`, `E = 3`. The old
  code finds no candidate; the fixed code contains `τ₋` at cell sizes `1/4`, `1/16`, `1/64`.
- **Audit:**
  - 20,000 random targets with `4 ∣ n`, `k ∈ [14, 80]`;
  - `E` counts `{1: 5010, 2: 9995, 3: 4995}`;
  - 80,000 (cell, target) checks, including the left neighbour cell when `t` is a grid point: **0 misses**.
- **REPORT23 erratum:**
  - The first coarse configuration saves 4,360 residue pairs, not 17,571.
  - The uncovered share is 57.15%, against 57.36% even only. REPORT23 said 56.5%.
- **The REPORT23 certificate is unaffected.** Its frozen interval gives `2t + τ₊ ≤ 1.0156 < 2`, and `cover3.py`
  already split cells at `τ₊ = 1 − 2t`.

## 2. The `h = 2⁶⁰` miss [exact miss] (`tailmiss.py`, `tailmiss.txt`)

`n = 2069062014389201055262519777682414630002857223679751566`,
`r₀ = 1488277600439486316`, `R₀ = 1318083594854942206765778343768321936`.

`n = Q(r₀) + 2⁶⁰R₀`, `ν = 1.350126`, `t = 0.645438`, `n ≡ 2 (mod 4)`.
- With `4 ∤ n` there is no odd singleton.
- Since `2^{k−i} ∣ C`, every integral singleton at a scale `d·2^{k−i}` is `r = r₀ + 2^{k−i+1}s`, `s ∈ ℤ`.

| family | shots in window | working |
| --- | --- | --- |
| frozen dyadic menu (`i ≤ 8`, rows `2ˢ·`base with `s ≤ 3`, plus (3,4,4)) | by scale `[0,1,3,6,2,1,0,0,0]`: **13** in total | 0 |
| REPORT18 reflection (`(1,2,2)`-type, `m³g² < M ≤ 1.5m³g²`, `M′ ≡ 2 (mod 4)`, `M′ ≢ 1 (mod 3)`), `i ≤ 12` | 1 (`i = 4`, `(8,16,16)`, `M ≡ 3 (mod 4)`) | 0 |
| REPORT19 mixed scale `d = 3`, `i ≤ 12`, exact integrality `Q(r) ≡ n − C (mod g)` | 8 | 0 |
| REPORT19 mixed scale `d = 9`, `i ≤ 12` (9 standard box, 5 extended) | 14 | 0 |
| dyadic `i = 9, …, 30` | 0 | — |

Your per-scale counts reproduce exactly, but they sum to **13**, not 23.

## 3. The certified family `F` [cert] (`neighborhood.py`, `reach.py`, `classify.py`)

**Menu `𝓜`:**
- scale factors `d ∈ {1, 3, 9}`, depth `i ≤ 12`;
- the 20 rows of `rows.py` plus unscaled (3,4,4);
- every singleton `s ∈ ℤ` with `r ≥ 0`;
- the standard box `0 ≤ M ≤ m³g²` (`M > 0` for (3,4,4)), plus the REPORT18 extension.

**Family.** Write `ν* = n*/2¹⁸⁰` and `t* = r₀*/2⁶¹` for the miss, and `W = 27·4¹²·16 = 7247757312`. Then

  `F = { n = Q(r₀) + 2ᵏR₀ : k ≡ 6 (mod 18), k ≥ 44, r₀ ≡ r₀*, R₀ ≡ R₀* (mod W), |n/8ᵏ − ν*| ≤ 10⁻⁵, |r₀/2^{k+1} − t*| ≤ 10⁻⁵ }`.

**Claim [cert].** For every `n ∈ F`, every shot of `𝓜` is in one of three cases:
- **(i) non-integral;**
- **(ii) outside its window** (or `r < 0`);
- **(iii) in its window with a quotient residue on which the criterion is false.** For standard-box shots, the
  criterion's failure means `M` is **not represented at all**. The necessity directions are elementary: Legendre's
  `4ᵃ(8b + 7)`, the `rep112`/`rep122` substitutions, parity for (1,1,4)/(1,4,4), and `3x² ≡ 0, 3 (mod 4)` for
  (3,4,4). For REPORT18-extension shots it means only that the lemma does not apply.

Count: 3,572 geometric-out, 141 non-integral, 36 residue-dead, **0 ambiguous, 0 alive**.

**Proof structure.**
- **Geometry.** `M/g² = 8ⁱν/d³ − A/3 + B/(3g²) − ρ³/6 + ρ/(6g²)` with `ρ = (2^{i+1}t + 2s)/d`. This is increasing
  in `ν` and decreasing in `ρ ≥ 0`, so exact rational endpoints of the box bound it. The `O(g⁻²)` terms are bounded
  using `k ≥ 44`.
- **Residues.** The exact identity [sympy-checked]
  `3d·4ⁱ·M = 3·8ⁱR₀ − d³Ah² + d·4ⁱB − 3·4ⁱs·r₀² − 3·2^{i+1}r₀h·s² − 4h²s³ + 4ⁱs`
  is an integer polynomial in `(R₀, r₀, h)`. So integrality and `M mod 16` are fixed by `(R₀, r₀, h) mod W`, and
  `h = 2ᵏ mod W` depends only on `k mod 18` once `k ≥ 28`.
- `B₃ = 0` suffices: every 3-adic failure is also a 2-adic one, and the class needs no 3-adic refinement beyond `W`.

**Robustness and depth.**
- The same family is certified for `ν, t ± 10⁻⁷` and ±10⁻⁵ at every precision tried (`N ≤ 6`, `B₃ ≤ 4`).
- At `I = 16` (±10⁻⁷) and `I = 20` (±10⁻⁹) it is still certified. Scales 13–20 add **no** in-window shot.
- On a fixed box, deeper scales only become ambiguous (`I = 16` at ±10⁻⁵: 22 ambiguous, 0 alive).
- **What deeper dyadic scales add.** A `2ˢ`-scaled row at `g` is the base row at `2ˢg`, integral there iff
  `2ˢ ∣ M`. So the dyadic menu is the five base rows plus (3,4,4) at scales `h·2^{−i}`. Depth `i` adds windows of
  width `≤ 27` spaced about `4ⁱ` apart in `M/g²`. That is a fresh lottery on finer bits of `t`, with chance
  `O(4^{−i})` per scale. It shrinks the neighbourhood that can be certified, but adds no new congruence freedom.
- **Mechanisms (`classify.txt`):**
  - Frozen menu: 12 of the 13 in-window shots are scaled rows that are not integral at their base scale (redundant).
    The only genuine shot is (3,4,4) at `h/4` with `M ≡ 1 (mod 4)`.
  - `d = 3, 9`: 15 redundant shots; two (3,4,4) shots with `M ≡ 1 (mod 4)`; five extension shots whose REPORT18
    hypotheses fail.

**Reachability [cert + exact miss] (`reach.txt`).**
- At scale `k` the family contains at least `(⌊4h·10⁻⁵/W⌋ − 1)·(⌊2h²·10⁻⁵/W⌋ − 1)` targets:
  - `k = 60`: `≥ 6361 × 3.7·10²¹`;
  - this grows like `h³`, a positive proportion of each band.
- For every `k ≡ 6 (mod 18)` from 60 to 258, three explicit members were each checked **directly** (exact quotient
  of every shot). Each has 36 in-window shots and 0 working. All exceed the endpoint.
- **Endpoint overlap:** `min F ≈ 2.07·10⁵⁴ > 4.96·10⁴⁵` (paper) and `≫ 2.75·10¹⁹` (Lean). So `F` sits entirely in
  the range a tail theorem must handle.

## 4. Which constraint a new scale changes

**Odd primes `p ≥ 5`: a structural obstruction [Lean] (`lean/Proofs/ScaleObstruction.lean`).**
- `template_not_integral`: if `p` is coprime to 6, `p ∣ g` and `p ∤ Q(r) − n`, then
  `g ∤ n − (2Q(ag) + 2Q(bg) + 2Q(cg)) − Q(r)`. This holds because `p ∣ x ⇒ p ∣ Q(x)` (`p_dvd_Q_of_dvd`), so `p ∣ C`.
- `Q_mod_not_surjective`: `x ↦ (x³ − x)/6` is never onto `ZMod p`, since `0` and `1` have the same image.
- `exists_nonvalue`: for every prime `p ≥ 5` there is a residue class of `n` on which no `r` has
  `p ∣ Q(r) − n`.

So a scale factor `d` with a prime factor `p ≥ 5` reads exactly `n mod p`. It is **blind** on the fraction
`(p − |Q(𝔽_p)|)/p` of every family. By CRT these subfamilies of `F` are reachable and independent.

**Exact `e_p`** (`eprime.py`): the fraction of `F`'s `(R₀, r₀, k)`-subclasses mod `p` that escape menu
`𝓜 ∪ {p, 3p, 9p}`.

| p | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `|Q(𝔽_p)|` | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 19 | 21 | 25 |
| structural fraction | 2/5 | 2/7 | 4/11 | 4/13 | 6/17 | 6/19 | 8/23 | 10/29 | 10/31 | 12/37 |
| exact `e_p` | 20/50 | 18/49 | 220/605 | 104/338 | 408/1156 | 114/361 | 2034/5819 | 4060/11774 | 1550/4805 | 888/2738 |

- For 8 of the 10 primes, `e_p` equals the structural fraction: these scales repair everything they can reach.
- At `p = 7` and `p = 23` a small geometric or 2-adic remainder is added.
- **Product rule [cert].** With `d ≤ 7` the family keeps exactly `616/2450 = (28/50)·(22/49)` (`dsplit.py`).
- **Consequence:** every finite set of prime scales leaves a positive-density, reachable subfamily of `F`.
- **The constraint `d` changes** is threefold:
  - the window heights `8ⁱν/d³` (geometry);
  - the coefficient of `R₀` in `M mod 2ᴺ` (via `d⁻¹`);
  - a new integrality condition, `n mod p ∈ Q(𝔽_p)`.

  The third is the binding one.

**3-power scales: no structural bar, slow decay.**
- `Q` is onto `ℤ/3ʲ`. Over all 729 3-adic subclasses of `F` (`R₀`, `r₀` mod `9W`, `k mod 162`), adding
  `d ∈ {27, 81}` repairs 513 and leaves **216 = 8/27**, with 0 ambiguous [cert] (`e3.py`).
  - The first repairs include `d = 27`, `i = 5`, (1,1,1) and `d = 81`, `i = 7`, (1,1,1) with `M = 8·(8b + 7)`.
  - These pass because `v₂(M)` is odd.
- Adding `d = 243`: 14 of 240 random subclasses remain holes (≈ 6%) [sampled] (`e3b.py`).

**One exact integer for the enlarged menu [exact miss]** (`bigmiss.py`, `bigmiss.txt`).
- At `k = 276` there is a member of `F`, in a 3-adic hole subclass for `d ∣ 243`, with
  `n mod (5, 7, 11, 13) = (3, 2, 6, 8)`, all non-values of `Q`.
- It escapes all 30 scale factors `3ᵃ·{1, 5, 7, 11, 13}`, `a ≤ 5`, up to `d = 3159`. That is: 121,280 non-integral
  candidates, 63 integral in-window shots, **0 working**.

## 5. Decision, and the first remaining quantified lemma

- The frozen menu, the REPORT18 reflection and REPORT19's mixed scales **cannot give a tail**: `F` is a certified,
  reachable, positive-density exception above the endpoint.
- Adding odd prime scales cannot close `F` either: by `template_not_integral`, every finite prime set leaves the
  structural subfamily.
- The only template direction not ruled out is the **3-adic tower**:

> **Lemma T (open).** There is `A` such that for every `k ≡ 6 (mod 18)`, `k ≥ 60`, and every `n ∈ F`, some template
> shot at `g = 3ᵃ·2^{k−i}` works. Here `a ≤ A`, `i ≤ 12`, the rows are those of `𝓜`, the box is standard (plus the REPORT18 extension), and the
> singleton is integral.

**Status of Lemma T:**
- false for `A ≤ 2` (`F` itself) [cert];
- fails on exactly `8/27` of the 3-adic subclasses for `A = 4` [cert];
- fails on about `6%` for `A = 5` [sampled].

The decay (`1 → 0.30 → 0.06`) looks geometric rather than terminating, but this is not proved. Each level reads
fresh 3-adic digits of `(R₀, r₀)`.

**What follows.**
- If Lemma T fails for every fixed `A`, a template proof must choose the scale per target with unbounded `a`. That
  needs a quantified descent statement: for each `n` some `a ≤ c·k` works, uniformly over the 3-adic digits.
- Otherwise one must leave common-scale templates. Pair centres that do not share a scale give non-regular forms,
  which is Brady's route, parked here.
- **The next run should decide Lemma T for `A = 5, 6` exhaustively** (6,561 and 59,049 subclasses). It should
  either find a finite `A`, or certify a 3-adic subclass that is closed under the next level, which would make the
  tower infinite.

## 6. Status ledger

| kind | statement |
| --- | --- |
| **Lean** | `odd_lift`, `odd_lift_unique`, `odd_root_quadratic`, `odd_roots_vieta` (REPORT23); `p_dvd_Q_of_dvd`, `template_not_integral`, `Q_mod_not_surjective`, `Q_cast`, `exists_nonvalue` (new). The modules build alone; the root `Proofs` target is killed for memory in this container, unrelated to these files. |
| **paper** | Legendre's three-square theorem (sufficiency); (3,4,4) criterion sufficiency, by Dickson–Jones regularity (Doyle et al., Table 1, row 89; not re-read, host unreachable; exact check to `10⁸`, REPORT22). Neither is used for any failure in §3: necessity directions are elementary. |
| **paper-level certificates** | REPORT17 hole closure (REPORT18/19/22/23), re-audited in §1. |
| **cert** | `F` is a menu hole (§3); `e_p` table; `616/2450`; `216/729`. |
| **exact misses** | the `h = 2⁶⁰` integer; three members per `k ≡ 6 (mod 18)`, `60 ≤ k ≤ 258`; the `k = 276` integer for the 30-factor menu. |
| **uncertified** | the coarse band (REPORT23 §6, with the erratum); Lemma T for `A ≥ 5`; non-template representations of `F` (every member is presumably a sum of seven tetrahedral numbers; only the method fails). |

**Benchmark #5 is not done.** There is no `k₀`, so no overlap with `4962545917459763548345479408217967022324565755`
and no Lean overlap.

## Files

- `lean/Proofs/ScaleObstruction.lean` (imported in `lean/Proofs.lean`).
- `research/sevens/table/tail/`:
  - **`verify.py`**: the deterministic verifier (`--full` adds `e_p` and the 729-subclass study);
  - `shots.py`, `tailmiss.py`, `neighborhood.py`, `classify.py`, `reach.py`, `structural.py`, `dsplit.py`,
    `eprime.py`, `e3.py`, `e3b.py`, `bigmiss.py`, `explore_d.py`;
  - `.txt`: outputs.
- `research/sevens/table/oddlift/`: `audit_E.py` (`audit_E.txt`), the fixed `fullband.py`, and the REPORT23 erratum.
