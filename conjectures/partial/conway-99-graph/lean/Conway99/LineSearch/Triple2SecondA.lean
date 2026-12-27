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

theorem c_0_4_0_1x0 :
    (((expand (specL 2 2) 4 (nodeAt (specL 2 2) [0, 4, 0, 1])).drop 0).take 11).any (dfsOpt (specL 2 2) 5 5) = false := by
  decide +kernel

theorem c_0_4_0_1x1 :
    ((expand (specL 2 2) 4 (nodeAt (specL 2 2) [0, 4, 0, 1])).drop 11).any (dfsOpt (specL 2 2) 5 5) = false := by
  decide +kernel

theorem n_0_4_0_1 :
    dfsOpt (specL 2 2) 6 4 (nodeAt (specL 2 2) [0, 4, 0, 1]) = false :=
  node_of_kids (specL 2 2) [0, 4, 0, 1] 5
    (any_drop_split _ _ 0 11 c_0_4_0_1x0
      (c_0_4_0_1x1))

theorem c_0_0_5x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 5])).drop 0).take 24).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 5])).drop 24).take 24).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 5])).drop 48).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 5])).drop 69).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 5]) = false :=
  node_of_kids (specL 2 2) [0, 0, 5] 6
    (any_drop_split _ _ 0 24 c_0_0_5x0
      (any_drop_split _ _ 24 24 c_0_0_5x1
      (any_drop_split _ _ 48 21 c_0_0_5x2
      (c_0_0_5x3))))

theorem c_0_0_8x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 8])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 8])).drop 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 8]) = false :=
  node_of_kids (specL 2 2) [0, 0, 8] 6
    (any_drop_split _ _ 0 19 c_0_0_8x0
      (c_0_0_8x1))

theorem c_0_1_0x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 0])).drop 0).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 0])).drop 21).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 0])).drop 44).take 22).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 0])).drop 66).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 0]) = false :=
  node_of_kids (specL 2 2) [0, 1, 0] 6
    (any_drop_split _ _ 0 21 c_0_1_0x0
      (any_drop_split _ _ 21 23 c_0_1_0x1
      (any_drop_split _ _ 44 22 c_0_1_0x2
      (c_0_1_0x3))))

theorem c_0_1_10x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 10])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 10])).drop 19).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 10])).drop 38).take 15).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 10])).drop 53).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 10]) = false :=
  node_of_kids (specL 2 2) [0, 1, 10] 6
    (any_drop_split _ _ 0 19 c_0_1_10x0
      (any_drop_split _ _ 19 19 c_0_1_10x1
      (any_drop_split _ _ 38 15 c_0_1_10x2
      (c_0_1_10x3))))

theorem c_0_1_11x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 11])).drop 0).take 24).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 11])).drop 24).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 11])).drop 47).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 11]) = false :=
  node_of_kids (specL 2 2) [0, 1, 11] 6
    (any_drop_split _ _ 0 24 c_0_1_11x0
      (any_drop_split _ _ 24 23 c_0_1_11x1
      (c_0_1_11x2)))

theorem c_0_2_0x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 0])).drop 0).take 8).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 0])).drop 8).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 0])).drop 24).take 12).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x3 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 0])).drop 36).take 14).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x4 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 0])).drop 50).take 15).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x5 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 0])).drop 65).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 0]) = false :=
  node_of_kids (specL 2 2) [0, 2, 0] 6
    (any_drop_split _ _ 0 8 c_0_2_0x0
      (any_drop_split _ _ 8 16 c_0_2_0x1
      (any_drop_split _ _ 24 12 c_0_2_0x2
      (any_drop_split _ _ 36 14 c_0_2_0x3
      (any_drop_split _ _ 50 15 c_0_2_0x4
      (c_0_2_0x5))))))

theorem c_0_2_12x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 12])).drop 0).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 12])).drop 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 12]) = false :=
  node_of_kids (specL 2 2) [0, 2, 12] 6
    (any_drop_split _ _ 0 23 c_0_2_12x0
      (c_0_2_12x1))

theorem c_0_2_14x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 14])).drop 0).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_14x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 14])).drop 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_14 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 14]) = false :=
  node_of_kids (specL 2 2) [0, 2, 14] 6
    (any_drop_split _ _ 0 16 c_0_2_14x0
      (c_0_2_14x1))

theorem c_0_2_2x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 2])).drop 0).take 24).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 2])).drop 24).take 18).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 2])).drop 42).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 2]) = false :=
  node_of_kids (specL 2 2) [0, 2, 2] 6
    (any_drop_split _ _ 0 24 c_0_2_2x0
      (any_drop_split _ _ 24 18 c_0_2_2x1
      (c_0_2_2x2)))

theorem c_0_2_3x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 3])).drop 0).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 3])).drop 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 3]) = false :=
  node_of_kids (specL 2 2) [0, 2, 3] 6
    (any_drop_split _ _ 0 16 c_0_2_3x0
      (c_0_2_3x1))

theorem c_0_2_7x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 7])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 7])).drop 19).take 18).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 7])).drop 37).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 7]) = false :=
  node_of_kids (specL 2 2) [0, 2, 7] 6
    (any_drop_split _ _ 0 19 c_0_2_7x0
      (any_drop_split _ _ 19 18 c_0_2_7x1
      (c_0_2_7x2)))

theorem c_0_4_0x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 4, 0])).drop 0).take 1).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_4_0x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 4, 0])).drop 2).take 1).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_4_0x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 4, 0])).drop 3).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_4_0 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 4, 0]) = false :=
  node_of_kids (specL 2 2) [0, 4, 0] 6
    (any_drop_split _ _ 0 1 c_0_4_0x0
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 2) [0, 4, 0] 1 6 n_0_4_0_1)
      (any_drop_split _ _ 2 1 c_0_4_0x2
      (c_0_4_0x3))))

end Triple2Second

end LineGram

end Conway99
