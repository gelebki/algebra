# Overnight checkpoint (seven tetrahedral for all n)
Baseline commit a0e58a0. Branch claude/beautiful-davinci-6n21ip.
Goal: Lean theorem `∀ n, Simplex.SumOfAtMost 3 7 n` (standard axioms). Finite part: `Tetrahedral.seven_upto_B` (n ≤ B = 600034713267865034226469569).

## Status log
- [x] 1. sq_status bug: `cover/classify.py` (sound def/bad/poss classifier, exhaustive cross-check s ≤ 12, both regressions → 'poss').
      `cover/intervals2.py`: period L = lcm(3·2^8·h) over the actual menu, asserted; forms (1,1,1),(1,2,2),(1,1,2),(2,3,6); L112.
      Regression classes (run_i2.py, H=2^30): all three classes gap-free at depth 2 with L112+(2,3,6) (old menu needed depth 3 / had gaps).
- [x] 2. (2,3,6): `lean/Proofs/Form236.lean` rep236, seven_of_236, seven_of_236_mod8 [Lean, std axioms].
      cmp2.py failure rates (a=30, by n mod 4) depth 0/1/2 with D+L112+236: [0,.080,.104,.089] / [0,.050,.038,.046] / [0,.021,.026,.029].
- [x] **Legendre three-square theorem in Lean**: `lean/Proofs/ThreeSquares/Legendre.lean`, `ThreeSquares.legendre`
      (n ≠ 4^e(8l+7) ⇒ sum of three squares), Ankeny's proof extended to squarefree m ≡ 1,2 (mod 4) with coefficient a = q.
      Std axioms; 29 s, 4.2 GB. ⇒ every "paper Legendre" dependency (6/5 lemma, L122, L112, (2,3,6)) can be made unconditional.
- [ ] 3. uniform cover attempt (all four classes mod 4)
- [ ] backups A–E as evidence dictates
