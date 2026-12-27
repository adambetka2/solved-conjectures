module

public import Conway99.LineSearch.Triple2First

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2Second

open GramSearch

theorem c_0_3_0_33x0 :
    (((expand (specL 2 2) 4 (nodeAt (specL 2 2) [0, 3, 0, 33])).drop 0).take 13).any (dfsOpt (specL 2 2) 5 5) = false := by
  decide +kernel

theorem c_0_3_0_33x1 :
    ((expand (specL 2 2) 4 (nodeAt (specL 2 2) [0, 3, 0, 33])).drop 13).any (dfsOpt (specL 2 2) 5 5) = false := by
  decide +kernel

theorem n_0_3_0_33 :
    dfsOpt (specL 2 2) 6 4 (nodeAt (specL 2 2) [0, 3, 0, 33]) = false :=
  node_of_kids (specL 2 2) [0, 3, 0, 33] 5
    (any_drop_split _ _ 0 13 c_0_3_0_33x0
      (c_0_3_0_33x1))

theorem c_0_0_1x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 1])).drop 0).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 1])).drop 23).take 22).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 1])).drop 45).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 1])).drop 68).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 1]) = false :=
  node_of_kids (specL 2 2) [0, 0, 1] 6
    (any_drop_split _ _ 0 23 c_0_0_1x0
      (any_drop_split _ _ 23 22 c_0_0_1x1
      (any_drop_split _ _ 45 23 c_0_0_1x2
      (c_0_0_1x3))))

theorem c_0_0_10x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 10])).drop 0).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 10])).drop 23).take 18).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 10])).drop 41).take 15).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 10])).drop 56).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 10]) = false :=
  node_of_kids (specL 2 2) [0, 0, 10] 6
    (any_drop_split _ _ 0 23 c_0_0_10x0
      (any_drop_split _ _ 23 18 c_0_0_10x1
      (any_drop_split _ _ 41 15 c_0_0_10x2
      (c_0_0_10x3))))

theorem c_0_0_11x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 11])).drop 0).take 20).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 11])).drop 20).take 22).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 11])).drop 42).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 11]) = false :=
  node_of_kids (specL 2 2) [0, 0, 11] 6
    (any_drop_split _ _ 0 20 c_0_0_11x0
      (any_drop_split _ _ 20 22 c_0_0_11x1
      (c_0_0_11x2)))

theorem c_0_0_15x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 15])).drop 0).take 7).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_15x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 15])).drop 7).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_15 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 15]) = false :=
  node_of_kids (specL 2 2) [0, 0, 15] 6
    (any_drop_split _ _ 0 7 c_0_0_15x0
      (c_0_0_15x1))

theorem c_0_1_16x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 16])).drop 0).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_16x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 16])).drop 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_16 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 16]) = false :=
  node_of_kids (specL 2 2) [0, 1, 16] 6
    (any_drop_split _ _ 0 16 c_0_1_16x0
      (c_0_1_16x1))

theorem c_0_1_2x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 2])).drop 0).take 20).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 2])).drop 20).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 2])).drop 36).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 2])).drop 55).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 2]) = false :=
  node_of_kids (specL 2 2) [0, 1, 2] 6
    (any_drop_split _ _ 0 20 c_0_1_2x0
      (any_drop_split _ _ 20 16 c_0_1_2x1
      (any_drop_split _ _ 36 19 c_0_1_2x2
      (c_0_1_2x3))))

theorem c_0_1_8x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 8])).drop 0).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 8])).drop 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 8]) = false :=
  node_of_kids (specL 2 2) [0, 1, 8] 6
    (any_drop_split _ _ 0 16 c_0_1_8x0
      (c_0_1_8x1))

theorem c_0_2_11x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 11])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 11])).drop 19).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 11])).drop 35).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 11]) = false :=
  node_of_kids (specL 2 2) [0, 2, 11] 6
    (any_drop_split _ _ 0 19 c_0_2_11x0
      (any_drop_split _ _ 19 16 c_0_2_11x1
      (c_0_2_11x2)))

theorem c_0_3_0x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 0])).drop 0).take 14).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 0])).drop 14).take 12).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 0])).drop 26).take 7).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x4 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 0])).drop 34).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 3, 0]) = false :=
  node_of_kids (specL 2 2) [0, 3, 0] 6
    (any_drop_split _ _ 0 14 c_0_3_0x0
      (any_drop_split _ _ 14 12 c_0_3_0x1
      (any_drop_split _ _ 26 7 c_0_3_0x2
      (any_drop_split _ _ 33 1 (heavy_step (specL 2 2) [0, 3, 0] 33 6 n_0_3_0_33)
      (c_0_3_0x4)))))

theorem c_0_3_4x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 4])).drop 0).take 18).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 4])).drop 18).take 13).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 4])).drop 31).take 11).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 4])).drop 42).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 3, 4]) = false :=
  node_of_kids (specL 2 2) [0, 3, 4] 6
    (any_drop_split _ _ 0 18 c_0_3_4x0
      (any_drop_split _ _ 18 13 c_0_3_4x1
      (any_drop_split _ _ 31 11 c_0_3_4x2
      (c_0_3_4x3))))

theorem c_0_3_8x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 8])).drop 0).take 20).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_8x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 8])).drop 20).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_8 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 3, 8]) = false :=
  node_of_kids (specL 2 2) [0, 3, 8] 6
    (any_drop_split _ _ 0 20 c_0_3_8x0
      (c_0_3_8x1))

end Triple2Second

end LineGram

end Conway99
