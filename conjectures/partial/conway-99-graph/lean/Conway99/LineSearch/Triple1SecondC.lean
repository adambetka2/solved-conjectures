module

public import Conway99.LineSearch.Triple1SecondA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1Second

open GramSearch

theorem c_0_0_4_34x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 4, 34])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_0_4_34x1 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 4, 34])).drop 2).take 1).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_0_4_34x2 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 4, 34])).drop 3).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_0_4_34 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 0, 4, 34]) = false :=
  node_of_kids (specL 1 2) [0, 0, 4, 34] 5
    (any_drop_split _ _ 0 2 c_0_0_4_34x0
      (any_drop_split _ _ 2 1 c_0_0_4_34x1
      (c_0_0_4_34x2)))

theorem c_0_0_4_73x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 4, 73])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_0_4_73x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 4, 73])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_0_4_73 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 0, 4, 73]) = false :=
  node_of_kids (specL 1 2) [0, 0, 4, 73] 5
    (any_drop_split _ _ 0 2 c_0_0_4_73x0
      (c_0_0_4_73x1))

theorem c_0_0_10x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 10])).drop 0).take 38).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 10])).drop 38).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 10]) = false :=
  node_of_kids (specL 1 2) [0, 0, 10] 6
    (any_drop_split _ _ 0 38 c_0_0_10x0
      (c_0_0_10x1))

theorem c_0_0_11x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 11])).drop 0).take 18).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 11])).drop 18).take 7).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 11])).drop 25).take 16).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 11])).drop 41).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 11]) = false :=
  node_of_kids (specL 1 2) [0, 0, 11] 6
    (any_drop_split _ _ 0 18 c_0_0_11x0
      (any_drop_split _ _ 18 7 c_0_0_11x1
      (any_drop_split _ _ 25 16 c_0_0_11x2
      (c_0_0_11x3))))

theorem c_0_0_4x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 0).take 19).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 19).take 15).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 35).take 4).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x4 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 39).take 9).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x5 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 48).take 10).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x6 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 58).take 5).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x7 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 63).take 8).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x8 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 71).take 2).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x10 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 74).take 9).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x11 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 83).take 4).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x12 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 4])).drop 87).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 4]) = false :=
  node_of_kids (specL 1 2) [0, 0, 4] 6
    (any_drop_split _ _ 0 19 c_0_0_4x0
      (any_drop_split _ _ 19 15 c_0_0_4x1
      (any_drop_split _ _ 34 1 (heavy_step (specL 1 2) [0, 0, 4] 34 6 n_0_0_4_34)
      (any_drop_split _ _ 35 4 c_0_0_4x3
      (any_drop_split _ _ 39 9 c_0_0_4x4
      (any_drop_split _ _ 48 10 c_0_0_4x5
      (any_drop_split _ _ 58 5 c_0_0_4x6
      (any_drop_split _ _ 63 8 c_0_0_4x7
      (any_drop_split _ _ 71 2 c_0_0_4x8
      (any_drop_split _ _ 73 1 (heavy_step (specL 1 2) [0, 0, 4] 73 6 n_0_0_4_73)
      (any_drop_split _ _ 74 9 c_0_0_4x10
      (any_drop_split _ _ 83 4 c_0_0_4x11
      (c_0_0_4x12)))))))))))))

theorem c_0_0_6x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 6])).drop 0).take 28).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 6])).drop 28).take 26).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 6])).drop 54).take 16).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 6])).drop 70).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 6]) = false :=
  node_of_kids (specL 1 2) [0, 0, 6] 6
    (any_drop_split _ _ 0 28 c_0_0_6x0
      (any_drop_split _ _ 28 26 c_0_0_6x1
      (any_drop_split _ _ 54 16 c_0_0_6x2
      (c_0_0_6x3))))

theorem c_0_0_7x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 7])).drop 0).take 31).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 7])).drop 31).take 20).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 7])).drop 51).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 7]) = false :=
  node_of_kids (specL 1 2) [0, 0, 7] 6
    (any_drop_split _ _ 0 31 c_0_0_7x0
      (any_drop_split _ _ 31 20 c_0_0_7x1
      (c_0_0_7x2)))

theorem c_0_1_14x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 14])).drop 0).take 28).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 14])).drop 28).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_14 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 14]) = false :=
  node_of_kids (specL 1 2) [0, 1, 14] 6
    (any_drop_split _ _ 0 28 c_0_1_14x0
      (c_0_1_14x1))

theorem c_0_1_6x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 6])).drop 0).take 43).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 6])).drop 43).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 6]) = false :=
  node_of_kids (specL 1 2) [0, 1, 6] 6
    (any_drop_split _ _ 0 43 c_0_1_6x0
      (c_0_1_6x1))

theorem c_0_1_8x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 8])).drop 0).take 29).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 8])).drop 29).take 23).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 8])).drop 52).take 20).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 8])).drop 72).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 8]) = false :=
  node_of_kids (specL 1 2) [0, 1, 8] 6
    (any_drop_split _ _ 0 29 c_0_1_8x0
      (any_drop_split _ _ 29 23 c_0_1_8x1
      (any_drop_split _ _ 52 20 c_0_1_8x2
      (c_0_1_8x3))))

theorem c_0_2_6x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 0).take 13).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 13).take 4).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 17).take 9).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 26).take 7).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x4 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 33).take 13).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x5 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 46).take 2).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x6 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 48).take 5).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x7 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 53).take 2).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x8 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 6])).drop 55).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 6]) = false :=
  node_of_kids (specL 1 2) [0, 2, 6] 6
    (any_drop_split _ _ 0 13 c_0_2_6x0
      (any_drop_split _ _ 13 4 c_0_2_6x1
      (any_drop_split _ _ 17 9 c_0_2_6x2
      (any_drop_split _ _ 26 7 c_0_2_6x3
      (any_drop_split _ _ 33 13 c_0_2_6x4
      (any_drop_split _ _ 46 2 c_0_2_6x5
      (any_drop_split _ _ 48 5 c_0_2_6x6
      (any_drop_split _ _ 53 2 c_0_2_6x7
      (c_0_2_6x8)))))))))

theorem c_0_3_0x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 0])).drop 0).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 0])).drop 17).take 29).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 0])).drop 46).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 3, 0]) = false :=
  node_of_kids (specL 1 2) [0, 3, 0] 6
    (any_drop_split _ _ 0 17 c_0_3_0x0
      (any_drop_split _ _ 17 29 c_0_3_0x1
      (c_0_3_0x2)))

theorem c_0_3_1x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 1])).drop 0).take 25).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 1])).drop 25).take 22).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 1])).drop 47).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 3, 1]) = false :=
  node_of_kids (specL 1 2) [0, 3, 1] 6
    (any_drop_split _ _ 0 25 c_0_3_1x0
      (any_drop_split _ _ 25 22 c_0_3_1x1
      (c_0_3_1x2)))

theorem c_0_3_2x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 2])).drop 0).take 19).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 2])).drop 19).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 2])).drop 36).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 3, 2]) = false :=
  node_of_kids (specL 1 2) [0, 3, 2] 6
    (any_drop_split _ _ 0 19 c_0_3_2x0
      (any_drop_split _ _ 19 17 c_0_3_2x1
      (c_0_3_2x2)))

theorem c_0_3_5x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 5])).drop 0).take 27).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 5])).drop 27).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 3, 5]) = false :=
  node_of_kids (specL 1 2) [0, 3, 5] 6
    (any_drop_split _ _ 0 27 c_0_3_5x0
      (c_0_3_5x1))

end Triple1Second

end LineGram

end Conway99
