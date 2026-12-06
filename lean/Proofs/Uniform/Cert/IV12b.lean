import Proofs.Uniform.MaskCheck12

namespace Tetrahedral
open Simplex

def iv12_c311L : List (List (ℕ × ℕ × ℕ)) :=
 [[(0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (0,4,14), (6,2,11), (6,2,12), (6,2,0), (6,2,1), (6,2,2), (6,2,3), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (6,2,10)],
  [(0,4,0), (0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (0,4,14), (6,2,11), (6,2,12), (6,2,0), (6,2,1), (6,2,2), (6,2,3), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (6,2,10)],
  [(0,4,0), (0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (0,4,14), (6,2,11), (6,2,12), (6,2,0), (6,2,1), (6,2,2), (6,2,3), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (6,2,10)],
  [(0,4,0), (0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (0,4,14), (6,2,11), (6,2,12), (6,2,0), (6,2,1), (6,2,2), (6,2,3), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (6,2,10)],
  [(0,4,0), (0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (0,4,14), (6,2,11), (6,2,12), (6,2,0), (6,2,1), (6,2,2), (6,2,3), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (6,2,10), (4,2,15)],
  [(8,3,15), (0,4,0), (0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (0,4,14), (6,2,11), (6,2,12), (6,2,0), (6,2,1), (6,2,2), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (6,2,10), (0,4,7), (6,2,3)],
  [(8,3,15), (0,4,0), (0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (0,4,14), (6,2,11), (6,2,12), (6,2,0), (6,2,1), (6,2,2), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (6,2,10), (0,4,7), (6,2,3)],
  [(8,3,15), (6,1,17), (0,4,0), (0,4,1), (0,4,2), (0,4,4), (0,4,5), (0,4,6), (0,4,8), (0,4,9), (0,4,10), (0,4,12), (0,4,13), (0,4,14), (6,2,11), (0,4,11), (6,2,12), (6,2,0), (6,2,1), (6,2,2), (6,2,4), (6,2,5), (6,2,6), (6,2,8), (6,2,9), (6,2,10), (0,4,3), (0,4,7), (6,2,3)],
  [(7,3,16), (8,3,15), (6,1,17), (0,4,1), (0,4,2), (0,4,4), (0,4,5), (0,4,6), (0,4,9), (0,4,10), (0,4,12), (0,4,13), (6,2,10), (6,2,11), (0,4,11), (0,4,0), (6,2,0), (6,2,1), (6,2,2), (6,2,5), (6,2,6), (6,2,8), (6,2,9), (0,4,3), (0,4,7), (6,2,3), (6,2,12)],
  [(7,3,16), (0,3,17), (8,3,15), (6,1,17), (0,4,2), (0,4,4), (0,4,5), (0,4,6), (0,4,10), (0,4,12), (0,4,13), (6,2,10), (6,2,11), (0,4,1), (0,4,11), (0,4,0), (6,2,0), (6,2,1), (6,2,2), (6,2,6), (6,2,8), (6,2,9), (0,4,3), (0,4,9), (0,4,7), (6,2,3), (6,2,12)],
  [(7,3,16), (0,3,17), (8,3,15), (6,1,17), (0,4,2), (0,4,4), (0,4,5), (0,4,6), (0,4,10), (0,4,12), (0,4,13), (6,2,10), (6,2,11), (0,4,1), (0,4,11), (0,4,0), (6,2,0), (6,2,1), (6,2,2), (6,2,6), (6,2,8), (6,2,9), (0,4,3), (0,4,9), (0,4,7), (6,2,3), (6,2,12)],
  [(7,3,16), (0,3,17), (8,3,15), (6,1,17), (0,4,2), (0,4,4), (0,4,5), (0,4,6), (0,4,10), (0,4,12), (0,4,13), (6,2,10), (6,2,11), (0,4,1), (0,4,11), (0,4,0), (6,2,0), (6,2,1), (6,2,2), (6,2,6), (6,2,8), (6,2,9), (0,4,3), (0,4,9), (0,4,7), (6,2,3), (6,2,12)],
  [(7,3,16), (0,3,17), (8,3,15), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (6,2,10), (6,2,11), (0,4,1), (0,4,0), (6,2,0), (6,2,1), (6,2,2), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (0,4,9), (0,4,7), (6,2,3)],
  [(7,3,16), (0,3,17), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,7), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (6,2,10), (6,2,11), (0,4,1), (0,4,0), (6,2,0), (6,2,1), (6,2,2), (6,2,3), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (3,2,15), (0,4,9)],
  [(0,4,0), (0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (6,2,10), (6,2,11), (6,2,0), (6,2,1), (6,2,2), (6,2,3), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9), (3,2,15)],
  [(0,4,0), (0,4,1), (0,4,2), (0,4,3), (0,4,4), (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,4,12), (0,4,13), (6,2,10), (6,2,11), (6,2,0), (6,2,1), (6,2,2), (6,2,3), (6,2,4), (6,2,5), (6,2,6), (6,2,7), (6,2,8), (6,2,9)]]

def iv12_c311L5 : List (List (ℕ × ℕ)) :=
 [[(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(17,1), (0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(17,1), (0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(17,1), (0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(17,1), (0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(17,1), (0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2), (12,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2)],
  [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2), (10,2), (11,2)]]

def iv12_c311Cs : List ℕ := [35598336, 35908608, 35908608, 35908608, 36105216, 36326400, 36326400, 36584448, 36363264, 36695040, 36695040, 36695040, 36384768, 36151296, 35524608, 35340288]

lemma iv12_c311_k0_0 : iv12_c311Cs.getD 0 0 ≤ cellCount12 (iv12_c311L.getD 0 []) (iv12_c311L5.getD 0 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k0_1 : iv12_c311Cs.getD 0 0 ≤ cellCount12 (iv12_c311L.getD 0 []) (iv12_c311L5.getD 0 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k0_2 : iv12_c311Cs.getD 0 0 ≤ cellCount12 (iv12_c311L.getD 0 []) (iv12_c311L5.getD 0 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k0_3 : iv12_c311Cs.getD 0 0 ≤ cellCount12 (iv12_c311L.getD 0 []) (iv12_c311L5.getD 0 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k0_4 : iv12_c311Cs.getD 0 0 ≤ cellCount12 (iv12_c311L.getD 0 []) (iv12_c311L5.getD 0 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k0_5 : iv12_c311Cs.getD 0 0 ≤ cellCount12 (iv12_c311L.getD 0 []) (iv12_c311L5.getD 0 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k1_0 : iv12_c311Cs.getD 1 0 ≤ cellCount12 (iv12_c311L.getD 1 []) (iv12_c311L5.getD 1 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k1_1 : iv12_c311Cs.getD 1 0 ≤ cellCount12 (iv12_c311L.getD 1 []) (iv12_c311L5.getD 1 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k1_2 : iv12_c311Cs.getD 1 0 ≤ cellCount12 (iv12_c311L.getD 1 []) (iv12_c311L5.getD 1 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k1_3 : iv12_c311Cs.getD 1 0 ≤ cellCount12 (iv12_c311L.getD 1 []) (iv12_c311L5.getD 1 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k1_4 : iv12_c311Cs.getD 1 0 ≤ cellCount12 (iv12_c311L.getD 1 []) (iv12_c311L5.getD 1 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k1_5 : iv12_c311Cs.getD 1 0 ≤ cellCount12 (iv12_c311L.getD 1 []) (iv12_c311L5.getD 1 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k2_0 : iv12_c311Cs.getD 2 0 ≤ cellCount12 (iv12_c311L.getD 2 []) (iv12_c311L5.getD 2 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k2_1 : iv12_c311Cs.getD 2 0 ≤ cellCount12 (iv12_c311L.getD 2 []) (iv12_c311L5.getD 2 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k2_2 : iv12_c311Cs.getD 2 0 ≤ cellCount12 (iv12_c311L.getD 2 []) (iv12_c311L5.getD 2 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k2_3 : iv12_c311Cs.getD 2 0 ≤ cellCount12 (iv12_c311L.getD 2 []) (iv12_c311L5.getD 2 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k2_4 : iv12_c311Cs.getD 2 0 ≤ cellCount12 (iv12_c311L.getD 2 []) (iv12_c311L5.getD 2 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k2_5 : iv12_c311Cs.getD 2 0 ≤ cellCount12 (iv12_c311L.getD 2 []) (iv12_c311L5.getD 2 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k3_0 : iv12_c311Cs.getD 3 0 ≤ cellCount12 (iv12_c311L.getD 3 []) (iv12_c311L5.getD 3 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k3_1 : iv12_c311Cs.getD 3 0 ≤ cellCount12 (iv12_c311L.getD 3 []) (iv12_c311L5.getD 3 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k3_2 : iv12_c311Cs.getD 3 0 ≤ cellCount12 (iv12_c311L.getD 3 []) (iv12_c311L5.getD 3 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k3_3 : iv12_c311Cs.getD 3 0 ≤ cellCount12 (iv12_c311L.getD 3 []) (iv12_c311L5.getD 3 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k3_4 : iv12_c311Cs.getD 3 0 ≤ cellCount12 (iv12_c311L.getD 3 []) (iv12_c311L5.getD 3 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k3_5 : iv12_c311Cs.getD 3 0 ≤ cellCount12 (iv12_c311L.getD 3 []) (iv12_c311L5.getD 3 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k4_0 : iv12_c311Cs.getD 4 0 ≤ cellCount12 (iv12_c311L.getD 4 []) (iv12_c311L5.getD 4 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k4_1 : iv12_c311Cs.getD 4 0 ≤ cellCount12 (iv12_c311L.getD 4 []) (iv12_c311L5.getD 4 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k4_2 : iv12_c311Cs.getD 4 0 ≤ cellCount12 (iv12_c311L.getD 4 []) (iv12_c311L5.getD 4 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k4_3 : iv12_c311Cs.getD 4 0 ≤ cellCount12 (iv12_c311L.getD 4 []) (iv12_c311L5.getD 4 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k4_4 : iv12_c311Cs.getD 4 0 ≤ cellCount12 (iv12_c311L.getD 4 []) (iv12_c311L5.getD 4 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k4_5 : iv12_c311Cs.getD 4 0 ≤ cellCount12 (iv12_c311L.getD 4 []) (iv12_c311L5.getD 4 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k5_0 : iv12_c311Cs.getD 5 0 ≤ cellCount12 (iv12_c311L.getD 5 []) (iv12_c311L5.getD 5 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k5_1 : iv12_c311Cs.getD 5 0 ≤ cellCount12 (iv12_c311L.getD 5 []) (iv12_c311L5.getD 5 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k5_2 : iv12_c311Cs.getD 5 0 ≤ cellCount12 (iv12_c311L.getD 5 []) (iv12_c311L5.getD 5 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k5_3 : iv12_c311Cs.getD 5 0 ≤ cellCount12 (iv12_c311L.getD 5 []) (iv12_c311L5.getD 5 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k5_4 : iv12_c311Cs.getD 5 0 ≤ cellCount12 (iv12_c311L.getD 5 []) (iv12_c311L5.getD 5 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k5_5 : iv12_c311Cs.getD 5 0 ≤ cellCount12 (iv12_c311L.getD 5 []) (iv12_c311L5.getD 5 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k6_0 : iv12_c311Cs.getD 6 0 ≤ cellCount12 (iv12_c311L.getD 6 []) (iv12_c311L5.getD 6 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k6_1 : iv12_c311Cs.getD 6 0 ≤ cellCount12 (iv12_c311L.getD 6 []) (iv12_c311L5.getD 6 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k6_2 : iv12_c311Cs.getD 6 0 ≤ cellCount12 (iv12_c311L.getD 6 []) (iv12_c311L5.getD 6 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k6_3 : iv12_c311Cs.getD 6 0 ≤ cellCount12 (iv12_c311L.getD 6 []) (iv12_c311L5.getD 6 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k6_4 : iv12_c311Cs.getD 6 0 ≤ cellCount12 (iv12_c311L.getD 6 []) (iv12_c311L5.getD 6 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k6_5 : iv12_c311Cs.getD 6 0 ≤ cellCount12 (iv12_c311L.getD 6 []) (iv12_c311L5.getD 6 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k7_0 : iv12_c311Cs.getD 7 0 ≤ cellCount12 (iv12_c311L.getD 7 []) (iv12_c311L5.getD 7 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k7_1 : iv12_c311Cs.getD 7 0 ≤ cellCount12 (iv12_c311L.getD 7 []) (iv12_c311L5.getD 7 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k7_2 : iv12_c311Cs.getD 7 0 ≤ cellCount12 (iv12_c311L.getD 7 []) (iv12_c311L5.getD 7 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k7_3 : iv12_c311Cs.getD 7 0 ≤ cellCount12 (iv12_c311L.getD 7 []) (iv12_c311L5.getD 7 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k7_4 : iv12_c311Cs.getD 7 0 ≤ cellCount12 (iv12_c311L.getD 7 []) (iv12_c311L5.getD 7 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k7_5 : iv12_c311Cs.getD 7 0 ≤ cellCount12 (iv12_c311L.getD 7 []) (iv12_c311L5.getD 7 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k8_0 : iv12_c311Cs.getD 8 0 ≤ cellCount12 (iv12_c311L.getD 8 []) (iv12_c311L5.getD 8 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k8_1 : iv12_c311Cs.getD 8 0 ≤ cellCount12 (iv12_c311L.getD 8 []) (iv12_c311L5.getD 8 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k8_2 : iv12_c311Cs.getD 8 0 ≤ cellCount12 (iv12_c311L.getD 8 []) (iv12_c311L5.getD 8 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k8_3 : iv12_c311Cs.getD 8 0 ≤ cellCount12 (iv12_c311L.getD 8 []) (iv12_c311L5.getD 8 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k8_4 : iv12_c311Cs.getD 8 0 ≤ cellCount12 (iv12_c311L.getD 8 []) (iv12_c311L5.getD 8 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k8_5 : iv12_c311Cs.getD 8 0 ≤ cellCount12 (iv12_c311L.getD 8 []) (iv12_c311L5.getD 8 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k9_0 : iv12_c311Cs.getD 9 0 ≤ cellCount12 (iv12_c311L.getD 9 []) (iv12_c311L5.getD 9 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k9_1 : iv12_c311Cs.getD 9 0 ≤ cellCount12 (iv12_c311L.getD 9 []) (iv12_c311L5.getD 9 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k9_2 : iv12_c311Cs.getD 9 0 ≤ cellCount12 (iv12_c311L.getD 9 []) (iv12_c311L5.getD 9 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k9_3 : iv12_c311Cs.getD 9 0 ≤ cellCount12 (iv12_c311L.getD 9 []) (iv12_c311L5.getD 9 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k9_4 : iv12_c311Cs.getD 9 0 ≤ cellCount12 (iv12_c311L.getD 9 []) (iv12_c311L5.getD 9 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k9_5 : iv12_c311Cs.getD 9 0 ≤ cellCount12 (iv12_c311L.getD 9 []) (iv12_c311L5.getD 9 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k10_0 : iv12_c311Cs.getD 10 0 ≤ cellCount12 (iv12_c311L.getD 10 []) (iv12_c311L5.getD 10 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k10_1 : iv12_c311Cs.getD 10 0 ≤ cellCount12 (iv12_c311L.getD 10 []) (iv12_c311L5.getD 10 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k10_2 : iv12_c311Cs.getD 10 0 ≤ cellCount12 (iv12_c311L.getD 10 []) (iv12_c311L5.getD 10 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k10_3 : iv12_c311Cs.getD 10 0 ≤ cellCount12 (iv12_c311L.getD 10 []) (iv12_c311L5.getD 10 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k10_4 : iv12_c311Cs.getD 10 0 ≤ cellCount12 (iv12_c311L.getD 10 []) (iv12_c311L5.getD 10 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k10_5 : iv12_c311Cs.getD 10 0 ≤ cellCount12 (iv12_c311L.getD 10 []) (iv12_c311L5.getD 10 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k11_0 : iv12_c311Cs.getD 11 0 ≤ cellCount12 (iv12_c311L.getD 11 []) (iv12_c311L5.getD 11 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k11_1 : iv12_c311Cs.getD 11 0 ≤ cellCount12 (iv12_c311L.getD 11 []) (iv12_c311L5.getD 11 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k11_2 : iv12_c311Cs.getD 11 0 ≤ cellCount12 (iv12_c311L.getD 11 []) (iv12_c311L5.getD 11 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k11_3 : iv12_c311Cs.getD 11 0 ≤ cellCount12 (iv12_c311L.getD 11 []) (iv12_c311L5.getD 11 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k11_4 : iv12_c311Cs.getD 11 0 ≤ cellCount12 (iv12_c311L.getD 11 []) (iv12_c311L5.getD 11 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k11_5 : iv12_c311Cs.getD 11 0 ≤ cellCount12 (iv12_c311L.getD 11 []) (iv12_c311L5.getD 11 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k12_0 : iv12_c311Cs.getD 12 0 ≤ cellCount12 (iv12_c311L.getD 12 []) (iv12_c311L5.getD 12 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k12_1 : iv12_c311Cs.getD 12 0 ≤ cellCount12 (iv12_c311L.getD 12 []) (iv12_c311L5.getD 12 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k12_2 : iv12_c311Cs.getD 12 0 ≤ cellCount12 (iv12_c311L.getD 12 []) (iv12_c311L5.getD 12 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k12_3 : iv12_c311Cs.getD 12 0 ≤ cellCount12 (iv12_c311L.getD 12 []) (iv12_c311L5.getD 12 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k12_4 : iv12_c311Cs.getD 12 0 ≤ cellCount12 (iv12_c311L.getD 12 []) (iv12_c311L5.getD 12 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k12_5 : iv12_c311Cs.getD 12 0 ≤ cellCount12 (iv12_c311L.getD 12 []) (iv12_c311L5.getD 12 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k13_0 : iv12_c311Cs.getD 13 0 ≤ cellCount12 (iv12_c311L.getD 13 []) (iv12_c311L5.getD 13 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k13_1 : iv12_c311Cs.getD 13 0 ≤ cellCount12 (iv12_c311L.getD 13 []) (iv12_c311L5.getD 13 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k13_2 : iv12_c311Cs.getD 13 0 ≤ cellCount12 (iv12_c311L.getD 13 []) (iv12_c311L5.getD 13 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k13_3 : iv12_c311Cs.getD 13 0 ≤ cellCount12 (iv12_c311L.getD 13 []) (iv12_c311L5.getD 13 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k13_4 : iv12_c311Cs.getD 13 0 ≤ cellCount12 (iv12_c311L.getD 13 []) (iv12_c311L5.getD 13 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k13_5 : iv12_c311Cs.getD 13 0 ≤ cellCount12 (iv12_c311L.getD 13 []) (iv12_c311L5.getD 13 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k14_0 : iv12_c311Cs.getD 14 0 ≤ cellCount12 (iv12_c311L.getD 14 []) (iv12_c311L5.getD 14 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k14_1 : iv12_c311Cs.getD 14 0 ≤ cellCount12 (iv12_c311L.getD 14 []) (iv12_c311L5.getD 14 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k14_2 : iv12_c311Cs.getD 14 0 ≤ cellCount12 (iv12_c311L.getD 14 []) (iv12_c311L5.getD 14 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k14_3 : iv12_c311Cs.getD 14 0 ≤ cellCount12 (iv12_c311L.getD 14 []) (iv12_c311L5.getD 14 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k14_4 : iv12_c311Cs.getD 14 0 ≤ cellCount12 (iv12_c311L.getD 14 []) (iv12_c311L5.getD 14 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k14_5 : iv12_c311Cs.getD 14 0 ≤ cellCount12 (iv12_c311L.getD 14 []) (iv12_c311L5.getD 14 []) (D9s.getD 5 0) := by
  decide +kernel

lemma iv12_c311_k15_0 : iv12_c311Cs.getD 15 0 ≤ cellCount12 (iv12_c311L.getD 15 []) (iv12_c311L5.getD 15 []) (D9s.getD 0 0) := by
  decide +kernel

lemma iv12_c311_k15_1 : iv12_c311Cs.getD 15 0 ≤ cellCount12 (iv12_c311L.getD 15 []) (iv12_c311L5.getD 15 []) (D9s.getD 1 0) := by
  decide +kernel

lemma iv12_c311_k15_2 : iv12_c311Cs.getD 15 0 ≤ cellCount12 (iv12_c311L.getD 15 []) (iv12_c311L5.getD 15 []) (D9s.getD 2 0) := by
  decide +kernel

lemma iv12_c311_k15_3 : iv12_c311Cs.getD 15 0 ≤ cellCount12 (iv12_c311L.getD 15 []) (iv12_c311L5.getD 15 []) (D9s.getD 3 0) := by
  decide +kernel

lemma iv12_c311_k15_4 : iv12_c311Cs.getD 15 0 ≤ cellCount12 (iv12_c311L.getD 15 []) (iv12_c311L5.getD 15 []) (D9s.getD 4 0) := by
  decide +kernel

lemma iv12_c311_k15_5 : iv12_c311Cs.getD 15 0 ≤ cellCount12 (iv12_c311L.getD 15 []) (iv12_c311L5.getD 15 []) (D9s.getD 5 0) := by
  decide +kernel

/-- Strip [311,312), class n ≡ 1 (mod 4), base rules + 445 mod 12: checked count 578515968 of 603979776. -/
theorem iv12_c311 (l : ℕ) (hl : 16 ≤ l) :
    ((312 - 311) * 16 * (2 ^ l) ^ 2 / 12288) * ((2 ^ l / 16) / 12288) * 578515968 ≤
      ((Finset.Ico ((200 + 311) * 16 * (2 ^ l) ^ 3) ((200 + 312) * 16 * (2 ^ l) ^ 3)).filter
        (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  have e : (∑ τ ∈ Finset.range 16, iv12_c311Cs.getD τ 0) = 578515968 := by decide +kernel
  have h := chunk_bound12' l 311 312 hl (by norm_num) iv12_c311L iv12_c311L5 iv12_c311Cs (by decide +kernel) (by decide +kernel)
    (by intro τ hτ i hi; interval_cases τ <;> interval_cases i
        exacts [iv12_c311_k0_0, iv12_c311_k0_1, iv12_c311_k0_2, iv12_c311_k0_3, iv12_c311_k0_4, iv12_c311_k0_5, iv12_c311_k1_0, iv12_c311_k1_1, iv12_c311_k1_2, iv12_c311_k1_3, iv12_c311_k1_4, iv12_c311_k1_5, iv12_c311_k2_0, iv12_c311_k2_1, iv12_c311_k2_2, iv12_c311_k2_3, iv12_c311_k2_4, iv12_c311_k2_5, iv12_c311_k3_0, iv12_c311_k3_1, iv12_c311_k3_2, iv12_c311_k3_3, iv12_c311_k3_4, iv12_c311_k3_5, iv12_c311_k4_0, iv12_c311_k4_1, iv12_c311_k4_2, iv12_c311_k4_3, iv12_c311_k4_4, iv12_c311_k4_5, iv12_c311_k5_0, iv12_c311_k5_1, iv12_c311_k5_2, iv12_c311_k5_3, iv12_c311_k5_4, iv12_c311_k5_5, iv12_c311_k6_0, iv12_c311_k6_1, iv12_c311_k6_2, iv12_c311_k6_3, iv12_c311_k6_4, iv12_c311_k6_5, iv12_c311_k7_0, iv12_c311_k7_1, iv12_c311_k7_2, iv12_c311_k7_3, iv12_c311_k7_4, iv12_c311_k7_5, iv12_c311_k8_0, iv12_c311_k8_1, iv12_c311_k8_2, iv12_c311_k8_3, iv12_c311_k8_4, iv12_c311_k8_5, iv12_c311_k9_0, iv12_c311_k9_1, iv12_c311_k9_2, iv12_c311_k9_3, iv12_c311_k9_4, iv12_c311_k9_5, iv12_c311_k10_0, iv12_c311_k10_1, iv12_c311_k10_2, iv12_c311_k10_3, iv12_c311_k10_4, iv12_c311_k10_5, iv12_c311_k11_0, iv12_c311_k11_1, iv12_c311_k11_2, iv12_c311_k11_3, iv12_c311_k11_4, iv12_c311_k11_5, iv12_c311_k12_0, iv12_c311_k12_1, iv12_c311_k12_2, iv12_c311_k12_3, iv12_c311_k12_4, iv12_c311_k12_5, iv12_c311_k13_0, iv12_c311_k13_1, iv12_c311_k13_2, iv12_c311_k13_3, iv12_c311_k13_4, iv12_c311_k13_5, iv12_c311_k14_0, iv12_c311_k14_1, iv12_c311_k14_2, iv12_c311_k14_3, iv12_c311_k14_4, iv12_c311_k14_5, iv12_c311_k15_0, iv12_c311_k15_1, iv12_c311_k15_2, iv12_c311_k15_3, iv12_c311_k15_4, iv12_c311_k15_5])
  rwa [e] at h

end Tetrahedral

#print axioms Tetrahedral.iv12_c311
