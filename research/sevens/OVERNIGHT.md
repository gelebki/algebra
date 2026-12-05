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
- [x] `lean/Proofs/Unconditional.lean`: seven_A (m≤h²), seven_B (6/5), seven_236, seven_112 (L112), seven_122 (L122 branch m≡0,3 mod 4),
      all with hypotheses NotExc m (no three-square hypothesis), std axioms. L122 branch m≡1,2 (mod 4) still paper.
- Literature: Brady, arXiv:1509.04316, Thm 2 covers Q(t) (a=1,b=c=0,p=3): seven values for n > effective constant;
      constant for octahedral case is e^(10^7) — far beyond B ≈ 6·10^26; no feasible finite bridge from that route.
- [ ] 3. uniform cover attempt (all four classes mod 4)
- [ ] backups A–E as evidence dictates

## Round 2 (interval theorem, 4 | n, τ near 936)
- [x] Small-size adapters `seven_112_small`, `seven_122_small` [Lean]; rule table `cover/rules.py` ↔ Lean theorem names
      (A111→seven_A, B111→seven_B, A122→seven_122_small, L122a→seven_122, A112→seven_112_small, L112→seven_112, F236→seven_236).
- [x] Lean infrastructure `lean/Proofs/Uniform/`: Roots (2-adic lifting), Residue (m mod 2^t generic in a),
      Classify (defS3/def112 → NotExc), Window (rational window inequalities, ε-margin for a ≥ 26).
- [x] State model (tree3/geo3/joint2): X_i = f_i + (Ω_i mod 32), ΣX = 32g; Z_i = Ω_i>>5, ΣZ = −g; ell = n mod 2^L;
      3-adic: ρ_i mod 27, n mod 9, a mod 18.  Validated exactly vs integer checker at a = 30, 31, 33.
- [x] Pure 2-power centres FAIL: n = 1157506780619235437905293507368 (τ ≈ 935.027, 4 | n), realised in a min-width
      failure box; rescued by centres 6H ((1,1,2) A112/L112, B111) and 9H.
- Joint tree (joint3: lookahead over discrete + geometry splits) on τ ∈ [935, 937]:
  - centres f ≤ 1: failures concentrated at a boundary crossing (e=3 even point vs 6H even point, τ* ≈ 936.761);
  - **depth-0 3-smooth menu has realizable gaps inside [935,937], 4 | n**:
    n = 91897758008814146030577021456759926905370629836495115985664 (a = 62 ≡ 8 mod 54, τ ≈ 936.9701): exact depth-0
    checker (all 3-smooth j ≤ 16, all formal rules) finds no certificate; depth 1 covers it: h = 9H/2, (1,2,2), A122/L122a,
    w = 62259519224899954945, m/h² = 0.1152.  (Also n at τ ≈ 939–940, a = 38: 2-power menu fails, 9H (1,1,1) A111 covers.)
  - model extended with centres 9H and H/2, 3H/2, 9H/2 (e = −1; one geometric bit β = [f ≥ 1/2]); validated exactly.
- [ ] Lean checker: stored split choices + leaf candidate index; soundness = Roots + Residue + Classify + Window.

### Round 2 status (resume here)
- Interval target: 4 | n, τ = n/8^a ∈ [935, 936.5] (avoids the crossing τ* ≈ 936.761 where depth-0 has realizable gaps).
- Certificate pickles in cover/: h_0.pkl, h_512.pkl, h_1024.pkl (cells 0–1535, base menu, 0 failures, replay OK:
  83064 leaves).  Cells 1536–2047: h_3.log run + uncapped one_1999/2000/2031 (largest cells, 10^6+ nodes).
- Replay: `python3 replay.py 935 1873/2 h_0.pkl h_512.pkl h_1024.pkl h_1536.pkl one_*.pkl` (needs all cells).
- Lean: Uniform/{Roots,ThreeRoots,Residue,Classify,Window,Apply,LeafCheck}.lean; kernel decide ≈ 1.4 ms/leaf (20k bench).
- Next: compress heavy cells (signature sharing / geometry-before-3-adic order), then reflective checker + soundness.

### Round 2, late status (supersedes the 'replay OK' line above — that certificate had a precision bug)
- BUG FIXED: even-root residue precision (U/2 known mod 2^(sh+nz), not 2^(1+sh+nz)); 48,688 leaves of the old
  certificate relied on it.  Tests: cover/validate_partial.py, cover/validate_partial_replay.py (0 unsound after fix).
- Regeneration (two-tier: base menu with geometry limit 2^-7, failures patched with extended menu at 2^-12):
  `cd research/sevens/cover; for c in 0 1 2 3; do python3 compact_cell2.py $((c*512)) $((c*512+512)) 13000 & done`
  (resumable; one pickle per cell in cert_cells2/).  Replay finished cells: `python3 replay_cells.py 560`
  (appends to replayed2.txt).  Status at writing: 1326/2048 cells done and replayed OK, 0 unresolved failures.
- NOTE: the container throttles background jobs while the session is idle; keep a foreground job running.
- Lean: complete leaf chain for (1,1,1)/A111 at centre 2^b (Uniform/Glue.lean, leaf_A111); remaining: other
  rule/form/f instances, 3-adic glue (tet_congr_three available), tree checker + exhaustiveness (root_cell available).
