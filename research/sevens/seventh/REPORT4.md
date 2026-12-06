# Freedom in the seventh index

## Kernel-proved (axioms propext, Classical.choice, Quot.sound; `Proofs.lean` loads)
- `SevenCountDyadic.seven_count_dyadic` (`D = 2^i`, `i ≥ 3`):
  `(Σ_{u<D} |Jsel u D|)·(⌊(6D²−2)/6144⌋·2299) ≤ #{n ∈ [189D³, 207D³−5D] : n is a sum of seven}`.
  Parameters `(u, j, m)`, `k_j = 2(u+jD)`, `n = Q(k_j) + D(3m + 153D² − 5)`; `Jsel` keeps one `j` per residue
  of `Q(k_j) mod 3`; injective (dyadic selector + residue mod 3); acceptance `accC` (period 6144, 2299 residues):
  `m ≡ 2 (24)`, `m ≡ 3 (8)`, `m = 4^e m'` with `m' mod 8 ∈ {1,2,3,5,6}`, `e ≤ 4` (⊂ `six_class122` hypotheses).
- `seven_count_dyadic_explicit`: the sum over `u` is at least `⌊D/9⌋·21` (D mod 9 ∈ {1,2,7,8}, i ≡ 0,1,3,4 mod 6)
  or `⌊D/9⌋·15` (D mod 9 ∈ {4,5}); kernel `h`-table `Jsel_table` (h by u mod 3: perm of (2,2,3) resp. (2,2,1)).
  Limits: `(7/9)(2299/6144) ≈ 0.29103` and `(5/9)(2299/6144) ≈ 0.20788` of all n in the interval
  (targets 7/24, 5/24 corrected by the truncation at `4^4`).  Finite values: i=6: 21.49%, i=7: 26.86%,
  i=8: 20.14%, i=12: 29.09%; beats the old 1/8 selector from i = 6 (vacuous for i ≤ 5).
- `FSelect.exists_F_mod`: `F_b(t) = Q(6t+2b)` permutes residues mod `2^i3^j` (b = 0,1,2).

## Exact computations
- Stage 1 (sel3.py) reproduces 9177/1150/3206, 73649/9209/26456, 589665/73722/184468.
- Doubled residues (stage3.py): `Δ = (Q(k_j2)−Q(k_j1))/(3D)`; union acceptance on doubled progressions 61–68%,
  so no "first fails ⇒ second succeeds" implication; realized: n = 49545221 (D = 64), k = 74, 202: m ≡ 10 and
  m ≡ 23 (exceptional) mod 24.
- Three-polynomial selector (gen3.py), share of n in [189D³, 207D³−5D] (old k = 6t: 0.125):
  D = 72: 0.3423, 81: 0.3315, 96: 0.3433, 108: 0.3391.  Not formalized.
- Missed n (D = 64: 65.3%, D = 128: 64.0%); largest family (22%): all three indices have `s ≢ 1 (mod 3)`
  (first: n = 49545216, u = 0, residues (0,2,2)) — changing the dyadic seventh index does not help there.
- (2,5,8), even m: `m/2 = X² + (2Z)² + 10w²` is Ramanujan's form on odd numbers; its odd exceptions ≤ 2·10⁶ are
  exactly 3, 7, 21, 31, 33, 43, 67, 79, 87, 133, 217, 219, 223, 253, 307, 391, 679, 2719 (Ono–Soundararajan: complete
  under GRH; unconditional completeness open).  A universal lemma would need that and the bound `|X| ≤ 2D`.

## Status
(a) complete SixScale families: 0 of 5.  (b) SixScale residual share 1321/9000 (pointwise class lemmas formalized;
count not formalized).  (c) strongest finite bound on original n: `seven_count_dyadic_explicit` (limit 0.29103 /
0.20788 on [189D³, 207D³ − 5D], D = 2^i).  (d) first missed family: n ≡ Q(2u) (mod D) with h(u) = 2 and n in the
residue class mod 3 hit by no `Q(k_j) + D`, e.g. n = 49545216 at D = 64: needs a six-term class for
`s ≡ 0, 2 (mod 3)`, `s/D² ∈ [153, 207]`.
