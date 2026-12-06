import Proofs.Uniform.MaskCheck5

namespace Tetrahedral
open Simplex

def iv5_c311L : List (List (ℕ × ℕ × ℕ)) :=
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

def iv5_c311L5 : List (List (ℕ × ℕ)) :=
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

def iv5_c311Cs : List ℕ := [97812480, 98846720, 98846720, 98846720, 99502080, 100198400, 100198400, 101042176, 100304896, 101410816, 101410816, 101410816, 100433920, 99696640, 97607680, 96993280]

lemma iv5_c311_k0_0 : iv5_c311Cs.getD 0 0 ≤ cellCount5 (iv5_c311L.getD 0 []) (iv5_c311L5.getD 0 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k0_1 : iv5_c311Cs.getD 0 0 ≤ cellCount5 (iv5_c311L.getD 0 []) (iv5_c311L5.getD 0 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k0_2 : iv5_c311Cs.getD 0 0 ≤ cellCount5 (iv5_c311L.getD 0 []) (iv5_c311L5.getD 0 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k0_3 : iv5_c311Cs.getD 0 0 ≤ cellCount5 (iv5_c311L.getD 0 []) (iv5_c311L5.getD 0 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k1_0 : iv5_c311Cs.getD 1 0 ≤ cellCount5 (iv5_c311L.getD 1 []) (iv5_c311L5.getD 1 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k1_1 : iv5_c311Cs.getD 1 0 ≤ cellCount5 (iv5_c311L.getD 1 []) (iv5_c311L5.getD 1 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k1_2 : iv5_c311Cs.getD 1 0 ≤ cellCount5 (iv5_c311L.getD 1 []) (iv5_c311L5.getD 1 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k1_3 : iv5_c311Cs.getD 1 0 ≤ cellCount5 (iv5_c311L.getD 1 []) (iv5_c311L5.getD 1 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k2_0 : iv5_c311Cs.getD 2 0 ≤ cellCount5 (iv5_c311L.getD 2 []) (iv5_c311L5.getD 2 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k2_1 : iv5_c311Cs.getD 2 0 ≤ cellCount5 (iv5_c311L.getD 2 []) (iv5_c311L5.getD 2 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k2_2 : iv5_c311Cs.getD 2 0 ≤ cellCount5 (iv5_c311L.getD 2 []) (iv5_c311L5.getD 2 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k2_3 : iv5_c311Cs.getD 2 0 ≤ cellCount5 (iv5_c311L.getD 2 []) (iv5_c311L5.getD 2 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k3_0 : iv5_c311Cs.getD 3 0 ≤ cellCount5 (iv5_c311L.getD 3 []) (iv5_c311L5.getD 3 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k3_1 : iv5_c311Cs.getD 3 0 ≤ cellCount5 (iv5_c311L.getD 3 []) (iv5_c311L5.getD 3 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k3_2 : iv5_c311Cs.getD 3 0 ≤ cellCount5 (iv5_c311L.getD 3 []) (iv5_c311L5.getD 3 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k3_3 : iv5_c311Cs.getD 3 0 ≤ cellCount5 (iv5_c311L.getD 3 []) (iv5_c311L5.getD 3 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k4_0 : iv5_c311Cs.getD 4 0 ≤ cellCount5 (iv5_c311L.getD 4 []) (iv5_c311L5.getD 4 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k4_1 : iv5_c311Cs.getD 4 0 ≤ cellCount5 (iv5_c311L.getD 4 []) (iv5_c311L5.getD 4 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k4_2 : iv5_c311Cs.getD 4 0 ≤ cellCount5 (iv5_c311L.getD 4 []) (iv5_c311L5.getD 4 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k4_3 : iv5_c311Cs.getD 4 0 ≤ cellCount5 (iv5_c311L.getD 4 []) (iv5_c311L5.getD 4 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k5_0 : iv5_c311Cs.getD 5 0 ≤ cellCount5 (iv5_c311L.getD 5 []) (iv5_c311L5.getD 5 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k5_1 : iv5_c311Cs.getD 5 0 ≤ cellCount5 (iv5_c311L.getD 5 []) (iv5_c311L5.getD 5 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k5_2 : iv5_c311Cs.getD 5 0 ≤ cellCount5 (iv5_c311L.getD 5 []) (iv5_c311L5.getD 5 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k5_3 : iv5_c311Cs.getD 5 0 ≤ cellCount5 (iv5_c311L.getD 5 []) (iv5_c311L5.getD 5 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k6_0 : iv5_c311Cs.getD 6 0 ≤ cellCount5 (iv5_c311L.getD 6 []) (iv5_c311L5.getD 6 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k6_1 : iv5_c311Cs.getD 6 0 ≤ cellCount5 (iv5_c311L.getD 6 []) (iv5_c311L5.getD 6 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k6_2 : iv5_c311Cs.getD 6 0 ≤ cellCount5 (iv5_c311L.getD 6 []) (iv5_c311L5.getD 6 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k6_3 : iv5_c311Cs.getD 6 0 ≤ cellCount5 (iv5_c311L.getD 6 []) (iv5_c311L5.getD 6 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k7_0 : iv5_c311Cs.getD 7 0 ≤ cellCount5 (iv5_c311L.getD 7 []) (iv5_c311L5.getD 7 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k7_1 : iv5_c311Cs.getD 7 0 ≤ cellCount5 (iv5_c311L.getD 7 []) (iv5_c311L5.getD 7 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k7_2 : iv5_c311Cs.getD 7 0 ≤ cellCount5 (iv5_c311L.getD 7 []) (iv5_c311L5.getD 7 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k7_3 : iv5_c311Cs.getD 7 0 ≤ cellCount5 (iv5_c311L.getD 7 []) (iv5_c311L5.getD 7 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k8_0 : iv5_c311Cs.getD 8 0 ≤ cellCount5 (iv5_c311L.getD 8 []) (iv5_c311L5.getD 8 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k8_1 : iv5_c311Cs.getD 8 0 ≤ cellCount5 (iv5_c311L.getD 8 []) (iv5_c311L5.getD 8 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k8_2 : iv5_c311Cs.getD 8 0 ≤ cellCount5 (iv5_c311L.getD 8 []) (iv5_c311L5.getD 8 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k8_3 : iv5_c311Cs.getD 8 0 ≤ cellCount5 (iv5_c311L.getD 8 []) (iv5_c311L5.getD 8 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k9_0 : iv5_c311Cs.getD 9 0 ≤ cellCount5 (iv5_c311L.getD 9 []) (iv5_c311L5.getD 9 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k9_1 : iv5_c311Cs.getD 9 0 ≤ cellCount5 (iv5_c311L.getD 9 []) (iv5_c311L5.getD 9 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k9_2 : iv5_c311Cs.getD 9 0 ≤ cellCount5 (iv5_c311L.getD 9 []) (iv5_c311L5.getD 9 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k9_3 : iv5_c311Cs.getD 9 0 ≤ cellCount5 (iv5_c311L.getD 9 []) (iv5_c311L5.getD 9 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k10_0 : iv5_c311Cs.getD 10 0 ≤ cellCount5 (iv5_c311L.getD 10 []) (iv5_c311L5.getD 10 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k10_1 : iv5_c311Cs.getD 10 0 ≤ cellCount5 (iv5_c311L.getD 10 []) (iv5_c311L5.getD 10 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k10_2 : iv5_c311Cs.getD 10 0 ≤ cellCount5 (iv5_c311L.getD 10 []) (iv5_c311L5.getD 10 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k10_3 : iv5_c311Cs.getD 10 0 ≤ cellCount5 (iv5_c311L.getD 10 []) (iv5_c311L5.getD 10 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k11_0 : iv5_c311Cs.getD 11 0 ≤ cellCount5 (iv5_c311L.getD 11 []) (iv5_c311L5.getD 11 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k11_1 : iv5_c311Cs.getD 11 0 ≤ cellCount5 (iv5_c311L.getD 11 []) (iv5_c311L5.getD 11 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k11_2 : iv5_c311Cs.getD 11 0 ≤ cellCount5 (iv5_c311L.getD 11 []) (iv5_c311L5.getD 11 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k11_3 : iv5_c311Cs.getD 11 0 ≤ cellCount5 (iv5_c311L.getD 11 []) (iv5_c311L5.getD 11 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k12_0 : iv5_c311Cs.getD 12 0 ≤ cellCount5 (iv5_c311L.getD 12 []) (iv5_c311L5.getD 12 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k12_1 : iv5_c311Cs.getD 12 0 ≤ cellCount5 (iv5_c311L.getD 12 []) (iv5_c311L5.getD 12 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k12_2 : iv5_c311Cs.getD 12 0 ≤ cellCount5 (iv5_c311L.getD 12 []) (iv5_c311L5.getD 12 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k12_3 : iv5_c311Cs.getD 12 0 ≤ cellCount5 (iv5_c311L.getD 12 []) (iv5_c311L5.getD 12 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k13_0 : iv5_c311Cs.getD 13 0 ≤ cellCount5 (iv5_c311L.getD 13 []) (iv5_c311L5.getD 13 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k13_1 : iv5_c311Cs.getD 13 0 ≤ cellCount5 (iv5_c311L.getD 13 []) (iv5_c311L5.getD 13 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k13_2 : iv5_c311Cs.getD 13 0 ≤ cellCount5 (iv5_c311L.getD 13 []) (iv5_c311L5.getD 13 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k13_3 : iv5_c311Cs.getD 13 0 ≤ cellCount5 (iv5_c311L.getD 13 []) (iv5_c311L5.getD 13 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k14_0 : iv5_c311Cs.getD 14 0 ≤ cellCount5 (iv5_c311L.getD 14 []) (iv5_c311L5.getD 14 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k14_1 : iv5_c311Cs.getD 14 0 ≤ cellCount5 (iv5_c311L.getD 14 []) (iv5_c311L5.getD 14 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k14_2 : iv5_c311Cs.getD 14 0 ≤ cellCount5 (iv5_c311L.getD 14 []) (iv5_c311L5.getD 14 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k14_3 : iv5_c311Cs.getD 14 0 ≤ cellCount5 (iv5_c311L.getD 14 []) (iv5_c311L5.getD 14 []) (3 + 1) := by
  decide +kernel

lemma iv5_c311_k15_0 : iv5_c311Cs.getD 15 0 ≤ cellCount5 (iv5_c311L.getD 15 []) (iv5_c311L5.getD 15 []) (0 + 1) := by
  decide +kernel

lemma iv5_c311_k15_1 : iv5_c311Cs.getD 15 0 ≤ cellCount5 (iv5_c311L.getD 15 []) (iv5_c311L5.getD 15 []) (1 + 1) := by
  decide +kernel

lemma iv5_c311_k15_2 : iv5_c311Cs.getD 15 0 ≤ cellCount5 (iv5_c311L.getD 15 []) (iv5_c311L5.getD 15 []) (2 + 1) := by
  decide +kernel

lemma iv5_c311_k15_3 : iv5_c311Cs.getD 15 0 ≤ cellCount5 (iv5_c311L.getD 15 []) (iv5_c311L5.getD 15 []) (3 + 1) := by
  decide +kernel

/-- Strip [311,312), class n ≡ 1 (mod 4), base rules + 445_five: checked count 1594562560 of 1677721600. -/
theorem iv5_c311 (l : ℕ) (hl : 16 ≤ l) :
    ((312 - 311) * 16 * (2 ^ l) ^ 2 / 20480) * ((2 ^ l / 16) / 20480) * 1594562560 ≤
      ((Finset.Ico ((200 + 311) * 16 * (2 ^ l) ^ 3) ((200 + 312) * 16 * (2 ^ l) ^ 3)).filter
        (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  have e : (∑ τ ∈ Finset.range 16, iv5_c311Cs.getD τ 0) = 1594562560 := by decide +kernel
  have h := chunk_bound5' l 311 312 hl (by norm_num) iv5_c311L iv5_c311L5 iv5_c311Cs (by decide +kernel) (by decide +kernel)
    (by intro τ hτ i hi; interval_cases τ <;> interval_cases i
        exacts [iv5_c311_k0_0, iv5_c311_k0_1, iv5_c311_k0_2, iv5_c311_k0_3, iv5_c311_k1_0, iv5_c311_k1_1, iv5_c311_k1_2, iv5_c311_k1_3, iv5_c311_k2_0, iv5_c311_k2_1, iv5_c311_k2_2, iv5_c311_k2_3, iv5_c311_k3_0, iv5_c311_k3_1, iv5_c311_k3_2, iv5_c311_k3_3, iv5_c311_k4_0, iv5_c311_k4_1, iv5_c311_k4_2, iv5_c311_k4_3, iv5_c311_k5_0, iv5_c311_k5_1, iv5_c311_k5_2, iv5_c311_k5_3, iv5_c311_k6_0, iv5_c311_k6_1, iv5_c311_k6_2, iv5_c311_k6_3, iv5_c311_k7_0, iv5_c311_k7_1, iv5_c311_k7_2, iv5_c311_k7_3, iv5_c311_k8_0, iv5_c311_k8_1, iv5_c311_k8_2, iv5_c311_k8_3, iv5_c311_k9_0, iv5_c311_k9_1, iv5_c311_k9_2, iv5_c311_k9_3, iv5_c311_k10_0, iv5_c311_k10_1, iv5_c311_k10_2, iv5_c311_k10_3, iv5_c311_k11_0, iv5_c311_k11_1, iv5_c311_k11_2, iv5_c311_k11_3, iv5_c311_k12_0, iv5_c311_k12_1, iv5_c311_k12_2, iv5_c311_k12_3, iv5_c311_k13_0, iv5_c311_k13_1, iv5_c311_k13_2, iv5_c311_k13_3, iv5_c311_k14_0, iv5_c311_k14_1, iv5_c311_k14_2, iv5_c311_k14_3, iv5_c311_k15_0, iv5_c311_k15_1, iv5_c311_k15_2, iv5_c311_k15_3])
  rwa [e] at h

end Tetrahedral

#print axioms Tetrahedral.iv5_c311
