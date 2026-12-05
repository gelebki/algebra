# Exact-mode repair, the (4,5,5) and (2,2,5) rules, and a decisive obstruction for the μ ≤ 32 menu — PARTIAL

`∀ n : ℕ, Simplex.SumOfAtMost 3 7 n` is **not proved**. The strongest theorem with that conclusion is still the
conditional `seven_of_sixScales`.

## Headline

1. **The μ ≤ 32 menu is decisively incomplete.** A directed search produced actual n > B that no candidate
   certifies:
   - with every raw frame, exact mode, exact windows, every physical scale `H = μ·2^j` (`μ ≤ 32`,
     `j` from `I−12` to `I+5`);
   - examples: `n₁ = 180775007426748561734653856542788397407` and `n₂ = 281796335106402180168438741161621357857`
     (`g = 2^40`).
2. **The arithmetic structure that must change: the scale set.**
   - *Proved obstruction.* On a CRT progression every scale whose odd part has a prime factor ≥ 5 is useless
     (`prog_scale_obstruction`). Only 3-smooth scales `H = 2^a·3^b` can be relied on uniformly.
   - *Repair.* With 3-smooth scales of larger 3-power (odd parts 81, 729, 2187, 6561, …) both misses are
     certified (e.g. `n₁` at `2^34·81`, frame `(1,1,5)→(1,4,5)`).
   - *Remaining menu.* Against `H = 2^a·3^b`, `b ≤ 10`, a 27-minute directed search found **no miss**; its best
     adversarial n still has 5 certifying scales. This is not a proof; no uniform interval theorem is proved.

## 1. Kernel-checked this round

Files: `lean/Proofs/Uniform/Centres.lean`, `lean/Proofs/Uniform/Smooth.lean`, both imported by `Proofs.lean`.
All declarations depend only on [propext, Classical.choice, Quot.sound] (verbatim output in §5).

| Declaration | Statement |
|---|---|
| `six_of_centres` | `3r = Σ((cᵢH)³ − cᵢH) + 3H(c₁X₁²+c₂X₂²+c₃X₃²)`, `\|Xᵢ\| ≤ cᵢH` ⇒ `SumOfAtMost 3 6 r` (general centres) |
| `rep_455` | `4 ∣ m`, `m mod 5 ∈ {0,1,4}`, `m ≠ 4^e(8l+7)` ⇒ `m = 4X²+5Y²+5Z²` |
| `six_rule_455` | `3r + 14H = 314H³ + 3Hm`, `m ≤ 64H²`, plus the hypotheses of `rep_455` ⇒ six |
| `six_rule_455_mod16` | the same with `m ≡ 8 (mod 16)` replacing the exception test |
| `rep_225` | `m ≡ 7 (mod 8)` ⇒ `m = 2X²+2Y²+5Z²` (via `G_rep`; `x, y` odd, half-sum and half-difference) |
| `six_rule_225` | `3r + 9H = 141H³ + 3Hm`, `m ≤ 8H²`, `m ≡ 7 (mod 8)` ⇒ six |
| `seven_regression_455` | `SumOfAtMost 3 7 297205938224003816392771380627984632941902574991180367222906711216886803317` |
| `seven_regression_225` | `SumOfAtMost 3 7 283360964966030604636901030857107625627` (the g/32 repair) |
| `centre_residual_dvd` | `p` coprime to 3, `p ∣ H` ⇒ `p ∣ r` for every three-centre residual |
| `tet_ne_mod` | `x³ − x ≠ 6c` for all `x ∈ ZMod p` ⇒ `tet k ≢ c (mod p)` |
| `prog_scale_obstruction` | `n ≡ 30185141352 (mod 33426748355)`, `p ∈ {5,7,…,31}`, `p ∣ H`, three-centre `r` ⇒ `n ≠ tet k + r` |

**Proof of `rep_455`.**
- Legendre gives three squares.
- `4 ∣ m` makes all three coordinates even (decided in `ZMod 4`).
- `m mod 5 ∈ {0,1,4}` gives a pair with `A ≡ ±2B (mod 5)` (decided in `ZMod 5`); then
  `(2A+B)/5` and `(A−2B)/5` represent `(A²+B²)/5` as a sum of two squares.
- The remaining even coordinate is halved.

## 2. Repaired engine (`rules2.py`)

- **Exact mode.** Keeps every raw frame with a forced class: G and I themselves plus all 45 frames, with no
  `mcert` filtering. It tests the actual Legendre target.
- **Class mode.** Uses the forced test modulo `K_r` and the Legendre class modulo `lcm(K_r, 2^P)`.
- **Scales.** Physical scale `H` with the exact constant `R₀ = Σ(cᵢ³H³ − cᵢH)/3`, also when `3 ∣ H`.
- **Windows.** Exact integer windows, no floating prefilter. Candidates are the 2-adic roots `Q(k) ≡ n − R₀`
  (mod `2^{v₂H}`), followed by exact divisibility by `H`.
- **Regression 1** (`python3 rules2.py`). For the `(4,5,5)` example
  (`H = 27g/128`, `g = 2^80`, `m ≡ 24 (mod 40)`, `m ≡ 8 (mod 16)`, `v₂(m) = 3`): the old class table was empty,
  and both repaired modes now accept it.

## 3. The seven-scale miss reproduced (`miss7.py`)

- For `n = 283360964966030604636901030857107625627` at `g/16 … 4g` with every `μ ≤ 32` and every raw frame there
  are 224 `(μ, d)` pairs, 128 distinct physical `H`, and **0 witnesses**.
- Adding `g/32` gives 16 new `H` and exactly the stated repair: `H = 27·2^35`, `k = 11375238242934`,
  `(2,2,5)`, `m = 556138340673377076089303` (found under both `(2,2,5)` frames). It is replayed in Lean as
  `seven_regression_225`.

## 4. Worst cases (`adversarial.py`, `hillclimb.py`, `verify_miss.py`, `miss_analysis.py`, `nf_joint.py`, `smooth3.py`)

**The progression.** The residue lies outside the image of Q modulo 5, 7, 11, 13, 17, 19, 23, 29, 31 (checked in
Python and proved in Lean). On it, every certifying scale found has an odd part in {1, 3, 9, 27}.

**Random samples**, scales `g/32 … 4g`, `μ ≤ 32`: 0 misses in 360 progression and ordinary samples, with the
root position θ uniform, near 0 and near 1.

**Directed search** (score = number of certifying scales; state `(t, s₀)` kept on the progression):
- *Menu `{1,3,9,27}·2^d`, `d ∈ [−5,2]`.* It reached score 0 quickly at `p = 70, 136, 212`.
- *Exhaustive checks.* For `n₁` and `n₂`, every `d ∈ [−12, 5]` with all `μ ≤ 32` gives no witness. Windows exist
  only for `H ≍ n^{1/3}`, so these are misses of the whole `μ ≤ 32` menu. The third search point (`p ≈ 70`) is
  covered at `g/64`, `μ = 27`.

**First failing condition for every candidate** (`miss_analysis.py`, about 61 physical scales with a window):

| n | DIV (odd part of H) | LOCAL (genuine gap for those centres) | not forced but locally represented (missing theorem) |
|---|---|---|---|
| `n₁` | 2194 | 24 | 4 |
| `n₂` | 2277 | 18 | 11 |

- **Missing-theorem cases.** These involve the targets (4,5,9), (4,4,5), (5,8,8), (2,8,9), (4,5,5) and (1,4,4).
  Combining all frames per target (`nf_joint.py`, not one representative) forces **none** of them (0/25 and
  0/29). Proving them would need a new representation theorem for multi-class forms.
- **Dominant failure.** It is divisibility by the odd part of H. By `prog_scale_obstruction` this is structural
  for primes ≥ 5, so the fix is in the scales, not the frames.

**3-smooth menu** (`smooth3.py`, `H = 2^a·3^b`, `b ≤ 14`): both `n₁` and `n₂` are certified at several scales.
A directed search against `b ≤ 10` (42–43 scales per position) ran 27 minutes at `p = 70, 136, 212` and found
**no miss**; the minimum number of certifying scales was 5.

## 5. Status, build and audit

- **Uniform interval theorem: not reached.**
  - What would be needed: a worst-case argument over the state `(p, θ, 2-adic digits of t and s₀, n mod 3^B)`
    for the 3-smooth scale menu.
  - What makes it hard: the number of scales grows like `log n`, and residue data at different scales use
    nearly independent digits of n.
- **Exact remaining implication:** `SixScales`, or a selection theorem over 3-smooth physical scales.
- **Direct compilation:** `lake env lean Proofs.lean` exits 0; the new modules were compiled directly to
  `.olean`.
- **Clean Lake build:** still blocked by the stored-log duplication.

```
'Tetrahedral.six_of_centres' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.rep_455' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_455' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_455_mod16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.rep_225' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.six_rule_225' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.seven_regression_455' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.seven_regression_225' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.prog_scale_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetrahedral.seven_of_sixScales' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Reproduction (in `research/sevens/formg`):
```
python3 rules2.py
python3 miss7.py
python3 adversarial.py 40 60 -5,-4,-3,-2,-1,0,1,2
python3 hillclimb.py 40 -5,-4,-3,-2,-1,0,1,2 1,3,9,27 136 1 1500
python3 verify_miss.py 180775007426748561734653856542788397407
python3 miss_analysis.py 180775007426748561734653856542788397407 281796335106402180168438741161621357857
python3 nf_joint.py
python3 smooth3.py x 14 20 180775007426748561734653856542788397407 281796335106402180168438741161621357857
python3 hillclimb.py 40 10 0 136 2 1650
```
