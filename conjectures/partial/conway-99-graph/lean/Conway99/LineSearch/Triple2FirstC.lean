module

public import Conway99.LineSearch.Triple2FirstA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2First

open GramSearch

theorem c_0_1_18_0x0 :
    (((expand (specL 2 1) 4 (nodeAt (specL 2 1) [0, 1, 18, 0])).drop 0).take 19).any (dfsOpt (specL 2 1) 5 5) = false := by
  decide +kernel

theorem c_0_1_18_0x1 :
    ((expand (specL 2 1) 4 (nodeAt (specL 2 1) [0, 1, 18, 0])).drop 19).any (dfsOpt (specL 2 1) 5 5) = false := by
  decide +kernel

theorem n_0_1_18_0 :
    dfsOpt (specL 2 1) 6 4 (nodeAt (specL 2 1) [0, 1, 18, 0]) = false :=
  node_of_kids (specL 2 1) [0, 1, 18, 0] 5
    (any_drop_split _ _ 0 19 c_0_1_18_0x0
      (c_0_1_18_0x1))

theorem c_0_0_17x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 17])).drop 0).take 27).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_17x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 17])).drop 27).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_17 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 17]) = false :=
  node_of_kids (specL 2 1) [0, 0, 17] 6
    (any_drop_split _ _ 0 27 c_0_0_17x0
      (c_0_0_17x1))

theorem c_0_0_4x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 4])).drop 0).take 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 4])).drop 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 4]) = false :=
  node_of_kids (specL 2 1) [0, 0, 4] 6
    (any_drop_split _ _ 0 15 c_0_0_4x0
      (c_0_0_4x1))

theorem c_0_0_6x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 6])).drop 0).take 23).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 6])).drop 23).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 6]) = false :=
  node_of_kids (specL 2 1) [0, 0, 6] 6
    (any_drop_split _ _ 0 23 c_0_0_6x0
      (c_0_0_6x1))

theorem c_0_0_7x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 7])).drop 0).take 27).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 7])).drop 27).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 7]) = false :=
  node_of_kids (specL 2 1) [0, 0, 7] 6
    (any_drop_split _ _ 0 27 c_0_0_7x0
      (c_0_0_7x1))

theorem c_0_1_12x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 12])).drop 0).take 18).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 12])).drop 18).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 12]) = false :=
  node_of_kids (specL 2 1) [0, 1, 12] 6
    (any_drop_split _ _ 0 18 c_0_1_12x0
      (c_0_1_12x1))

theorem c_0_1_18x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 18])).drop 1).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_18 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 18]) = false :=
  node_of_kids (specL 2 1) [0, 1, 18] 6
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 1) [0, 1, 18] 0 6 n_0_1_18_0)
      (c_0_1_18x1))

theorem c_0_1_5x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 5])).drop 0).take 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 5])).drop 22).take 20).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 5])).drop 42).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 5]) = false :=
  node_of_kids (specL 2 1) [0, 1, 5] 6
    (any_drop_split _ _ 0 22 c_0_1_5x0
      (any_drop_split _ _ 22 20 c_0_1_5x1
      (c_0_1_5x2)))

theorem c_0_1_7x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 7])).drop 0).take 24).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 7])).drop 24).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 7]) = false :=
  node_of_kids (specL 2 1) [0, 1, 7] 6
    (any_drop_split _ _ 0 24 c_0_1_7x0
      (c_0_1_7x1))

theorem c_0_2_1x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 1])).drop 0).take 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 1])).drop 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 1]) = false :=
  node_of_kids (specL 2 1) [0, 2, 1] 6
    (any_drop_split _ _ 0 22 c_0_2_1x0
      (c_0_2_1x1))

theorem c_0_2_10x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 10])).drop 0).take 24).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 10])).drop 24).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 10]) = false :=
  node_of_kids (specL 2 1) [0, 2, 10] 6
    (any_drop_split _ _ 0 24 c_0_2_10x0
      (c_0_2_10x1))

theorem c_0_2_11x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 11])).drop 0).take 23).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 11])).drop 23).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 11]) = false :=
  node_of_kids (specL 2 1) [0, 2, 11] 6
    (any_drop_split _ _ 0 23 c_0_2_11x0
      (c_0_2_11x1))

theorem c_0_2_12x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 12])).drop 0).take 12).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 12])).drop 12).take 16).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 12])).drop 28).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 12]) = false :=
  node_of_kids (specL 2 1) [0, 2, 12] 6
    (any_drop_split _ _ 0 12 c_0_2_12x0
      (any_drop_split _ _ 12 16 c_0_2_12x1
      (c_0_2_12x2)))

theorem c_0_2_6x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 6])).drop 0).take 11).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 6])).drop 11).take 18).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 6])).drop 29).take 11).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 6])).drop 40).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 6]) = false :=
  node_of_kids (specL 2 1) [0, 2, 6] 6
    (any_drop_split _ _ 0 11 c_0_2_6x0
      (any_drop_split _ _ 11 18 c_0_2_6x1
      (any_drop_split _ _ 29 11 c_0_2_6x2
      (c_0_2_6x3))))

theorem c_0_2_8x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 8])).drop 0).take 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 8])).drop 15).take 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 8])).drop 30).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 8]) = false :=
  node_of_kids (specL 2 1) [0, 2, 8] 6
    (any_drop_split _ _ 0 15 c_0_2_8x0
      (any_drop_split _ _ 15 15 c_0_2_8x1
      (c_0_2_8x2)))

theorem c_0_3_10x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 10])).drop 0).take 12).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_10x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 10])).drop 12).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_10 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 10]) = false :=
  node_of_kids (specL 2 1) [0, 3, 10] 6
    (any_drop_split _ _ 0 12 c_0_3_10x0
      (c_0_3_10x1))

theorem c_0_3_4x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 4])).drop 0).take 12).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 4])).drop 12).take 10).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 4])).drop 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 4]) = false :=
  node_of_kids (specL 2 1) [0, 3, 4] 6
    (any_drop_split _ _ 0 12 c_0_3_4x0
      (any_drop_split _ _ 12 10 c_0_3_4x1
      (c_0_3_4x2)))

theorem c_0_3_8x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 8])).drop 0).take 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_8x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 8])).drop 15).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_8 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 8]) = false :=
  node_of_kids (specL 2 1) [0, 3, 8] 6
    (any_drop_split _ _ 0 15 c_0_3_8x0
      (c_0_3_8x1))

end Triple2First

end LineGram

end Conway99
