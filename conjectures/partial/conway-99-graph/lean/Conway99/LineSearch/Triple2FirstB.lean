module

public import Conway99.LineSearch.Triple2None

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2First

open GramSearch

theorem c_0_2_16_10x0 :
    (((expand (specL 2 1) 4 (nodeAt (specL 2 1) [0, 2, 16, 10])).drop 0).take 14).any (dfsOpt (specL 2 1) 5 5) = false := by
  decide +kernel

theorem c_0_2_16_10x1 :
    ((expand (specL 2 1) 4 (nodeAt (specL 2 1) [0, 2, 16, 10])).drop 14).any (dfsOpt (specL 2 1) 5 5) = false := by
  decide +kernel

theorem n_0_2_16_10 :
    dfsOpt (specL 2 1) 6 4 (nodeAt (specL 2 1) [0, 2, 16, 10]) = false :=
  node_of_kids (specL 2 1) [0, 2, 16, 10] 5
    (any_drop_split _ _ 0 14 c_0_2_16_10x0
      (c_0_2_16_10x1))

theorem c_0_0_15x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 15])).drop 0).take 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_15x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 15])).drop 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_15 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 15]) = false :=
  node_of_kids (specL 2 1) [0, 0, 15] 6
    (any_drop_split _ _ 0 26 c_0_0_15x0
      (c_0_0_15x1))

theorem c_0_0_18x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 18])).drop 0).take 9).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_18x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 18])).drop 9).take 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_18x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 18])).drop 24).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_18 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 18]) = false :=
  node_of_kids (specL 2 1) [0, 0, 18] 6
    (any_drop_split _ _ 0 9 c_0_0_18x0
      (any_drop_split _ _ 9 15 c_0_0_18x1
      (c_0_0_18x2)))

theorem c_0_0_3x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 3])).drop 0).take 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 3])).drop 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 3]) = false :=
  node_of_kids (specL 2 1) [0, 0, 3] 6
    (any_drop_split _ _ 0 26 c_0_0_3x0
      (c_0_0_3x1))

theorem c_0_0_5x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 5])).drop 0).take 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 5])).drop 22).take 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 5])).drop 44).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 5]) = false :=
  node_of_kids (specL 2 1) [0, 0, 5] 6
    (any_drop_split _ _ 0 22 c_0_0_5x0
      (any_drop_split _ _ 22 22 c_0_0_5x1
      (c_0_0_5x2)))

theorem c_0_0_8x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 8])).drop 0).take 19).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 8])).drop 19).take 13).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 8])).drop 32).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 8]) = false :=
  node_of_kids (specL 2 1) [0, 0, 8] 6
    (any_drop_split _ _ 0 19 c_0_0_8x0
      (any_drop_split _ _ 19 13 c_0_0_8x1
      (c_0_0_8x2)))

theorem c_0_1_1x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 1])).drop 0).take 23).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 1])).drop 23).take 19).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 1])).drop 42).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 1]) = false :=
  node_of_kids (specL 2 1) [0, 1, 1] 6
    (any_drop_split _ _ 0 23 c_0_1_1x0
      (any_drop_split _ _ 23 19 c_0_1_1x1
      (c_0_1_1x2)))

theorem c_0_1_15x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 15])).drop 0).take 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_15x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 15])).drop 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_15 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 15]) = false :=
  node_of_kids (specL 2 1) [0, 1, 15] 6
    (any_drop_split _ _ 0 26 c_0_1_15x0
      (c_0_1_15x1))

theorem c_0_1_17x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 17])).drop 0).take 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_17x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 17])).drop 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_17 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 17]) = false :=
  node_of_kids (specL 2 1) [0, 1, 17] 6
    (any_drop_split _ _ 0 15 c_0_1_17x0
      (c_0_1_17x1))

theorem c_0_1_2x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 2])).drop 0).take 17).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 2])).drop 17).take 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 2])).drop 32).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 2]) = false :=
  node_of_kids (specL 2 1) [0, 1, 2] 6
    (any_drop_split _ _ 0 17 c_0_1_2x0
      (any_drop_split _ _ 17 15 c_0_1_2x1
      (c_0_1_2x2)))

theorem c_0_1_20x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 20])).drop 0).take 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_20x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 20])).drop 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_20 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 20]) = false :=
  node_of_kids (specL 2 1) [0, 1, 20] 6
    (any_drop_split _ _ 0 15 c_0_1_20x0
      (c_0_1_20x1))

theorem c_0_1_8x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 8])).drop 0).take 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 8])).drop 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 8]) = false :=
  node_of_kids (specL 2 1) [0, 1, 8] 6
    (any_drop_split _ _ 0 22 c_0_1_8x0
      (c_0_1_8x1))

theorem c_0_2_14x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 14])).drop 0).take 17).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_14x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 14])).drop 17).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_14 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 14]) = false :=
  node_of_kids (specL 2 1) [0, 2, 14] 6
    (any_drop_split _ _ 0 17 c_0_2_14x0
      (c_0_2_14x1))

theorem c_0_2_16x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 16])).drop 0).take 9).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_16x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 16])).drop 9).take 1).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_16x3 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 16])).drop 11).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_16 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 16]) = false :=
  node_of_kids (specL 2 1) [0, 2, 16] 6
    (any_drop_split _ _ 0 9 c_0_2_16x0
      (any_drop_split _ _ 9 1 c_0_2_16x1
      (any_drop_split _ _ 10 1 (heavy_step (specL 2 1) [0, 2, 16] 10 6 n_0_2_16_10)
      (c_0_2_16x3))))

theorem c_0_2_2x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 2])).drop 0).take 25).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 2])).drop 25).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 2]) = false :=
  node_of_kids (specL 2 1) [0, 2, 2] 6
    (any_drop_split _ _ 0 25 c_0_2_2x0
      (c_0_2_2x1))

theorem c_0_2_3x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 3])).drop 0).take 21).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 3])).drop 21).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 3]) = false :=
  node_of_kids (specL 2 1) [0, 2, 3] 6
    (any_drop_split _ _ 0 21 c_0_2_3x0
      (c_0_2_3x1))

theorem c_0_3_11x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 11])).drop 0).take 17).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_11x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 11])).drop 17).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_11 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 11]) = false :=
  node_of_kids (specL 2 1) [0, 3, 11] 6
    (any_drop_split _ _ 0 17 c_0_3_11x0
      (c_0_3_11x1))

theorem c_0_3_2x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 2])).drop 0).take 16).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 2])).drop 16).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 2]) = false :=
  node_of_kids (specL 2 1) [0, 3, 2] 6
    (any_drop_split _ _ 0 16 c_0_3_2x0
      (c_0_3_2x1))

end Triple2First

end LineGram

end Conway99
