module

public import Conway99.LineSearch.Triple1None

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1First

open GramSearch

theorem c_0_0_11x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 11])).drop 0).take 10).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 11])).drop 10).take 13).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 11])).drop 23).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 11]) = false :=
  node_of_kids (specL 1 1) [0, 0, 11] 6
    (any_drop_split _ _ 0 10 c_0_0_11x0
      (any_drop_split _ _ 10 13 c_0_0_11x1
      (c_0_0_11x2)))

theorem c_0_0_5x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 5])).drop 0).take 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 5])).drop 15).take 7).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 5])).drop 22).take 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 5])).drop 37).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 5]) = false :=
  node_of_kids (specL 1 1) [0, 0, 5] 6
    (any_drop_split _ _ 0 15 c_0_0_5x0
      (any_drop_split _ _ 15 7 c_0_0_5x1
      (any_drop_split _ _ 22 15 c_0_0_5x2
      (c_0_0_5x3))))

theorem c_0_0_8x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 8])).drop 0).take 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 8])).drop 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 8]) = false :=
  node_of_kids (specL 1 1) [0, 0, 8] 6
    (any_drop_split _ _ 0 29 c_0_0_8x0
      (c_0_0_8x1))

theorem c_0_1_1x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 1])).drop 0).take 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 1])).drop 15).take 7).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 1])).drop 22).take 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 1])).drop 37).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 1]) = false :=
  node_of_kids (specL 1 1) [0, 1, 1] 6
    (any_drop_split _ _ 0 15 c_0_1_1x0
      (any_drop_split _ _ 15 7 c_0_1_1x1
      (any_drop_split _ _ 22 15 c_0_1_1x2
      (c_0_1_1x3))))

theorem c_0_1_2x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 2])).drop 0).take 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 2])).drop 18).take 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 2])).drop 36).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 2]) = false :=
  node_of_kids (specL 1 1) [0, 1, 2] 6
    (any_drop_split _ _ 0 18 c_0_1_2x0
      (any_drop_split _ _ 18 18 c_0_1_2x1
      (c_0_1_2x2)))

theorem c_0_1_3x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 3])).drop 0).take 24).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 3])).drop 24).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 3]) = false :=
  node_of_kids (specL 1 1) [0, 1, 3] 6
    (any_drop_split _ _ 0 24 c_0_1_3x0
      (c_0_1_3x1))

theorem c_0_1_5x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 0).take 7).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 7).take 2).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 9).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 13).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 17).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x5 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 18).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x6 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 21).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x7 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 26).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x8 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 27).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x9 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 28).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x10 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 32).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x11 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 38).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x12 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 44).take 2).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x13 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 46).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x14 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 47).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x15 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 5])).drop 50).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 5]) = false :=
  node_of_kids (specL 1 1) [0, 1, 5] 6
    (any_drop_split _ _ 0 7 c_0_1_5x0
      (any_drop_split _ _ 7 2 c_0_1_5x1
      (any_drop_split _ _ 9 4 c_0_1_5x2
      (any_drop_split _ _ 13 4 c_0_1_5x3
      (any_drop_split _ _ 17 1 c_0_1_5x4
      (any_drop_split _ _ 18 3 c_0_1_5x5
      (any_drop_split _ _ 21 5 c_0_1_5x6
      (any_drop_split _ _ 26 1 c_0_1_5x7
      (any_drop_split _ _ 27 1 c_0_1_5x8
      (any_drop_split _ _ 28 4 c_0_1_5x9
      (any_drop_split _ _ 32 6 c_0_1_5x10
      (any_drop_split _ _ 38 6 c_0_1_5x11
      (any_drop_split _ _ 44 2 c_0_1_5x12
      (any_drop_split _ _ 46 1 c_0_1_5x13
      (any_drop_split _ _ 47 3 c_0_1_5x14
      (c_0_1_5x15))))))))))))))))

theorem c_0_1_6x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 6])).drop 0).take 28).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 6])).drop 28).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 6]) = false :=
  node_of_kids (specL 1 1) [0, 1, 6] 6
    (any_drop_split _ _ 0 28 c_0_1_6x0
      (c_0_1_6x1))

theorem c_0_2_12x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 12])).drop 0).take 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 12])).drop 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 12]) = false :=
  node_of_kids (specL 1 1) [0, 2, 12] 6
    (any_drop_split _ _ 0 18 c_0_2_12x0
      (c_0_2_12x1))

theorem c_0_2_8x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 8])).drop 0).take 27).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 8])).drop 27).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 8]) = false :=
  node_of_kids (specL 1 1) [0, 2, 8] 6
    (any_drop_split _ _ 0 27 c_0_2_8x0
      (c_0_2_8x1))

theorem c_0_3_0x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 0])).drop 0).take 13).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 0])).drop 13).take 2).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 0])).drop 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 3, 0]) = false :=
  node_of_kids (specL 1 1) [0, 3, 0] 6
    (any_drop_split _ _ 0 13 c_0_3_0x0
      (any_drop_split _ _ 13 2 c_0_3_0x1
      (c_0_3_0x2)))

theorem c_0_3_2x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 2])).drop 0).take 7).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 2])).drop 7).take 10).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 2])).drop 17).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 3, 2]) = false :=
  node_of_kids (specL 1 1) [0, 3, 2] 6
    (any_drop_split _ _ 0 7 c_0_3_2x0
      (any_drop_split _ _ 7 10 c_0_3_2x1
      (c_0_3_2x2)))

theorem c_0_3_4x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 4])).drop 0).take 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 4])).drop 15).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 4])).drop 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 3, 4]) = false :=
  node_of_kids (specL 1 1) [0, 3, 4] 6
    (any_drop_split _ _ 0 15 c_0_3_4x0
      (any_drop_split _ _ 15 3 c_0_3_4x1
      (c_0_3_4x2)))

end Triple1First

end LineGram

end Conway99
