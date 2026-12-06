# Second centres on the same original integer: the blind family

## Kernel-proved (axioms propext, Classical.choice, Quot.sound; `Proofs.lean` loads)
- `SevenCountDyadic.old_set`: the old image set with its residue description (`n mod D` fixes `u`,
  `n ≡ Q(k_j) + D (mod 3)` for a selected `j`).
- `BlindRecovery.seven_count_blind` (`D = 2^i`, `i ≥ 4`, `I = [189D³, 207D³ − 5D]`):
  `(Σ_u |Jsel u D|)·⌊(6D²−2)/6144⌋·2299 + (Σ_u |missedC u D|)·⌊(18D²−6)/120⌋·5 ≤ #{n ∈ I : seven}`.
  New part: `k = 2u`, `n = Q(2u) + D s₀`, `s₀` in a class `c mod 3` missed by all three old indices, `5 ∣ s₀`,
  `(s₀/5 + 1) mod 8 ∈ {1,2,3,5,6}`; equal centres `H = 5D`, `m = s₀/5 − 25D² + 1 ∈ [0, H²]`; exactly 5 per 120
  consecutive `s₀`; disjoint from the old image (same `u`, different class of `n mod 3`).
- `seven_count_blind_explicit`: kernel table `Σ_{a<9} |missedC a d| = 6` (d ∈ {1,2,7,8}), `12` (d ∈ {4,5}).
  Limits `(7/9)(2299/6144) + 1/36 ≈ 0.31881` and `(5/9)(2299/6144) + 1/18 ≈ 0.26344` (extra shares 1/36, 1/18
  verified).  Finite: i = 9: 31.27%, i = 10: 31.64%, i = 11: 26.27%, i = 12: 31.87%.

## Exact experiments
- Stage 1 (comp.py) reproduces (73649, 26456, 16876, 10886, 56706), (589665, 184468, 264114, 172082, 447818),
  (4718273, 1637562, 1056693, 676772, 3633479).  Union at D = 64: 77.0% of n; blind recovered 64.0%.
- Size window: for both `H = 5D` and `H = 81D/16`, every `n ∈ I` and even `k < 6D` give `0 ≤ m ≤ H²` when `H ∣ n − Q(k)`.
- `Q(k) mod 5 ∈ {0,1,4}`: `n ≡ 2,3 (mod 5)` defeats `5D` for every `k`.  Blind ∩ {n ≡ 2,3 mod 5} at D = 64: 422677;
  `81D/16` rescues 40.86%; failures: divisibility 212980, exceptional 37001.
- Divisibility at `H = 81E` (`E = D/16`): `81 ∣ S − B_j`, `B_j = j(12v² + 12vjE + 4j²E² − 1)/3`, `j < 48`; the
  `B_j mod 81` cover on average 40 of 81 residues, so `S mod 81` outside that set fails for every `k`.
- Third-scale ranking on the D = 64 survivors (`H = cE`, `c ∈ [68,94]`): best `c = 76` (39.6%), 79 (39.3%),
  82 (38.8%): every single scale is a partial residue cover of the same kind.
- Surviving family at increasing exponents (blind, `n ≡ 2,3 mod 5`, 81D/16 fails): i = 8: 3209782758;
  i = 10: 218188836558; i = 12: 13865864127523; i = 16: 56483119095205962; i = 20: 233405463502471701453.

## Status
- Strongest finite Lean bound on original n: `seven_count_blind_explicit`.
- Uniform recovery of the old blind family: 1/8 of it (`1/36` resp. `1/18` of all n), kernel-proved.
- Exact finite coverage with all three tests (D = 64): 77.0% of the interval; 64.0% of the blind family.
- Complete SixScale families: 0 of 5.
- Blocking statement: for every `i`, every `n ∈ [189·8^i, 207·8^i − 5·2^i]` with `n ≡ 2,3 (mod 5)`, blind for the old
  selector and with `(n − Q(2v))/E mod 81 ∉ {B_j(v) mod 81 : j < 48}` (`E = 2^(i−4)`) must still be shown seven-term;
  no tested centre/scale covers it, and each additional equal-centre scale `cE` covers only the residues
  `{B_j mod c}` (≈ half), so a closure needs a construction not governed by a single divisibility modulus.
