# Overlapping bands of seven clustered tetrahedral numbers

Labels:
- **[Lean]**: kernel-checked; standard axioms only.
- **[comp]**: exact, exhaustive computation, not formalized.
- **[proof]**: a short argument given here.
- **[paper]**: a published result.

No all-n theorem is claimed.

**Setup.** Band `B_H = [7Q(H+1), 7Q(H+2) − 1]`. Centres `h` with seven offsets `|zᵢ| ≤ ⌈2√h⌉` and `j = Σzᵢ`.
The window is valid for `H ≥ 4`: indices are then at least `−1`, and `Q(−1) = 0`. For `H ≤ 3` it reaches
`Q(−2) = −1`, which is not a tetrahedral number.

## 1. Reproduction and stress tests [comp] (`band.c`)

- **Reproduced exactly at H = 8, 16, 24, 32, 48, 64, 96, 128:**
  - single centre `h = H`, `j = 0`: 12, 79, 76, 37, 114, 161, 47, 110 misses;
  - adding `h = H ± 1`: 0, 4, 3, 1, 4, 0, 1, 0;
  - adding `j = ±1` at `h = H`: 0 at every listed `H`.
- **Five-centre window** `{(H−1,0), (H,0), (H+1,0), (H,1), (H,−1)}`: **every band `4 ≤ H ≤ 600` is fully
  covered**, plus `H = 1009` (prime), `1024 = 2¹⁰` and `1440 = 20·72`.
- **Three-centre window** (`j = 0` only): 40 failing `H` up to 200, the last at `H = 100`
  (`w3_failures.txt`, 1 to 7 targets each). The residues `R mod H` show no pattern. `H = 1009, 1024, 1440`
  are fully covered by this window alone.
- **No persistent failure was found.** All of these bands lie far below `seven_upto_B`, so this is evidence
  only.

## 2. Witness families [comp + proof] (`families.py`)

| Family | Shape of `(S, T)` | Fraction of `B_H` covered at H = 16, 32, 64, 128, 256 |
| --- | --- | --- |
| `(a, −a, b, −b, u, v, −u−v)` | `S = a² + b² + u² + uv + v²`, `T = −uv(u+v)/2` | 0.49, 0.56, 0.43, 0.42, 0.38 |
| `(c ± d₁, c ± d₂, c ± d₃, −6c)` | `HS + T = (H + c)Σd² + 21Hc² − 35c³` | 0.13, 0.12, 0.06, 0.04, 0.03 |

**Obstruction.** Write the offsets as pairs `c_k ± d_k`, `k ≤ 3`, plus one balancing offset. Then
`S = Σd_k² + const` and `T = Σc_k d_k² + const`, so a target imposes two linear conditions on `(d₁², d₂², d₃²)`.
- **Equal `c_k = c`:** the target needs `(H + c) | R + 56c³` (since `H ≡ −c`) together with a three-square
  quotient. This is divisibility by a modulus in a window of width about `√H`, the barrier met in every
  earlier route.
- **Unequal `c_k`:** the target needs three squares on a fixed line in `D`-space. That is an intersection of
  two quadrics, a genus-one condition, so there is no uniform existence.
- **Pair + pair + triple:** the square part is a binary form, so only a density-zero set of targets is hit.

With `j = 0` and seven offsets there is room for at most three pairs. **A uniform covering must therefore use
genuinely unpaired (cubic) configurations.**

## 3. Exact local structure [comp] (`local_exact.c`) and structural form [proof]

- With `e₁ = Σz = 0`, Newton's identities give `S = −e₂` and `T = e₃/2`. A witness is an integer-split
  polynomial `x⁷ + e₂x⁵ − e₃x⁴ + …` with all roots in `[−r, r]`.
- **Exact local images** over complete residue systems:
  - 2-adic (`z mod 16`): 14 of 64 pairs `(S mod 8, T mod 8)` never occur. For example, `S ≡ 0 (mod 8)` forces
    `T` odd or `T ≡ 0 (mod 8)`, and `S ≡ 2 (mod 4)` forces `T` even.
  - 3-adic (`z mod 9`): 20 of 81 pairs never occur.
  - `S ≡ 1 (mod 6)` is unconstrained at both primes. Each target has about `18√H` admissible `S`, so these
    constraints never block a target; they thin the `(S, T)` cloud.
- **T-completeness** for fixed `S` (`tcomp.c`): it fails at every `S` in range for `H ≤ 512`, with missing
  fractions 0.64, 0.67, 0.63, 0.62, 0.58. This sufficient condition is too strong at these sizes. Coverage
  works only by combining many `S` per target.

## 4. Induction (Q3) [Lean] (`lean/Proofs/Bands.lean`)

- **`band_identity`:** `6ΣQ(h + zᵢ) = 42Q(h) + 3hΣzᵢ² + Σzᵢ³` (with `Σzᵢ = 0`).
- **`S_int`, `T_int`:** `S` and `T` are integers.
- **`band_transport`**, and **`band_drift`**: a witness's position in its band moves by `p′ = p + S − 7(H+1)`.
- **Consequence.** Witnesses drift by amounts ranging over about `[−3.5H, 7H]`, depending on `S`. No witness set
  is carried band to band, so a "keep `k` witnesses" invariant cannot be transported. A direct covering lemma
  per band is required.

## 5. Why a direct covering lemma is out of reach

- With `j = 0` and `S` free, a target `R` needs `Σ(zᵢ³ + 3Hzᵢ²) = 6R` with `Σzᵢ = 0`. That is one cubic equation
  in six free, localized variables.
- With `S` and `T` both fixed, it is the cubic Vinogradov (Hilbert–Kamke) system in `s = 7` variables.
- **[paper]** The asymptotic formula is known for `s ≥ 13` from Vinogradov's mean value theorem, and for
  `s = 12` at the convexity barrier (Wooley, *Subconvexity and the Hilbert–Kamke problem*, arXiv 2201.02699;
  cubic inhomogeneous case arXiv 2202.05804).
- `s = 7` is far below either. The numerics show growing multiplicity, which is the expected heuristic
  behaviour, but no method proves it pointwise.

## Files

- `band.c`: band checker. Usage: `band H h1 j1 h2 j2 …`.
- `scan.sh`, `w3_failures.txt`, `tcomp.c`, `local_exact.c`, `families.py`.
- `lean/Proofs/Bands.lean`.
