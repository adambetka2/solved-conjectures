module

public import Conway99.LineSearch.Triple1FirstA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1First

open GramSearch

theorem c_0_0_10x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 10])).drop 0).take 25).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 10])).drop 25).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 10]) = false :=
  node_of_kids (specL 1 1) [0, 0, 10] 6
    (any_drop_split _ _ 0 25 c_0_0_10x0
      (c_0_0_10x1))

theorem c_0_0_14x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 14])).drop 0).take 7).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 14])).drop 7).take 9).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 14])).drop 16).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_14 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 14]) = false :=
  node_of_kids (specL 1 1) [0, 0, 14] 6
    (any_drop_split _ _ 0 7 c_0_0_14x0
      (any_drop_split _ _ 7 9 c_0_0_14x1
      (c_0_0_14x2)))

theorem c_0_0_2x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 2])).drop 0).take 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 2])).drop 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 2]) = false :=
  node_of_kids (specL 1 1) [0, 0, 2] 6
    (any_drop_split _ _ 0 29 c_0_0_2x0
      (c_0_0_2x1))

theorem c_0_0_4x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 0).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 3).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 7).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x3 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 13).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x4 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 17).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x5 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 20).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x6 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 25).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x7 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 28).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x8 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 32).take 7).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x9 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 39).take 2).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x10 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 41).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x11 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 44).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x12 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 49).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x13 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 4])).drop 50).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 4]) = false :=
  node_of_kids (specL 1 1) [0, 0, 4] 6
    (any_drop_split _ _ 0 3 c_0_0_4x0
      (any_drop_split _ _ 3 4 c_0_0_4x1
      (any_drop_split _ _ 7 6 c_0_0_4x2
      (any_drop_split _ _ 13 4 c_0_0_4x3
      (any_drop_split _ _ 17 3 c_0_0_4x4
      (any_drop_split _ _ 20 5 c_0_0_4x5
      (any_drop_split _ _ 25 3 c_0_0_4x6
      (any_drop_split _ _ 28 4 c_0_0_4x7
      (any_drop_split _ _ 32 7 c_0_0_4x8
      (any_drop_split _ _ 39 2 c_0_0_4x9
      (any_drop_split _ _ 41 3 c_0_0_4x10
      (any_drop_split _ _ 44 5 c_0_0_4x11
      (any_drop_split _ _ 49 1 c_0_0_4x12
      (c_0_0_4x13))))))))))))))

theorem c_0_0_6x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 6])).drop 0).take 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 6])).drop 18).take 13).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 6])).drop 31).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 6]) = false :=
  node_of_kids (specL 1 1) [0, 0, 6] 6
    (any_drop_split _ _ 0 18 c_0_0_6x0
      (any_drop_split _ _ 18 13 c_0_0_6x1
      (c_0_0_6x2)))

theorem c_0_1_14x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 14])).drop 0).take 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 14])).drop 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_14 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 14]) = false :=
  node_of_kids (specL 1 1) [0, 1, 14] 6
    (any_drop_split _ _ 0 19 c_0_1_14x0
      (c_0_1_14x1))

theorem c_0_1_7x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 7])).drop 0).take 13).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 7])).drop 13).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 7])).drop 16).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 7]) = false :=
  node_of_kids (specL 1 1) [0, 1, 7] 6
    (any_drop_split _ _ 0 13 c_0_1_7x0
      (any_drop_split _ _ 13 3 c_0_1_7x1
      (c_0_1_7x2)))

theorem c_0_1_8x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 8])).drop 0).take 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 8])).drop 19).take 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 8])).drop 34).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 8]) = false :=
  node_of_kids (specL 1 1) [0, 1, 8] 6
    (any_drop_split _ _ 0 19 c_0_1_8x0
      (any_drop_split _ _ 19 15 c_0_1_8x1
      (c_0_1_8x2)))

theorem c_0_2_10x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 10])).drop 0).take 16).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 10])).drop 16).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 10]) = false :=
  node_of_kids (specL 1 1) [0, 2, 10] 6
    (any_drop_split _ _ 0 16 c_0_2_10x0
      (c_0_2_10x1))

theorem c_0_2_6x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 6])).drop 0).take 8).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 6])).drop 8).take 9).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 6])).drop 17).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 6])).drop 20).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x4 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 6])).drop 26).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x5 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 6])).drop 29).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x6 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 6])).drop 33).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x7 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 6])).drop 37).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 6]) = false :=
  node_of_kids (specL 1 1) [0, 2, 6] 6
    (any_drop_split _ _ 0 8 c_0_2_6x0
      (any_drop_split _ _ 8 9 c_0_2_6x1
      (any_drop_split _ _ 17 3 c_0_2_6x2
      (any_drop_split _ _ 20 6 c_0_2_6x3
      (any_drop_split _ _ 26 3 c_0_2_6x4
      (any_drop_split _ _ 29 4 c_0_2_6x5
      (any_drop_split _ _ 33 4 c_0_2_6x6
      (c_0_2_6x7))))))))

theorem c_0_3_3x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 3])).drop 0).take 24).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 3])).drop 24).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_3 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 3, 3]) = false :=
  node_of_kids (specL 1 1) [0, 3, 3] 6
    (any_drop_split _ _ 0 24 c_0_3_3x0
      (c_0_3_3x1))

theorem c_0_3_6x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 6])).drop 0).take 12).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 6])).drop 12).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 6])).drop 17).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 3, 6]) = false :=
  node_of_kids (specL 1 1) [0, 3, 6] 6
    (any_drop_split _ _ 0 12 c_0_3_6x0
      (any_drop_split _ _ 12 5 c_0_3_6x1
      (c_0_3_6x2)))

theorem c_0_3_7x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 7])).drop 0).take 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 7])).drop 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_7 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 3, 7]) = false :=
  node_of_kids (specL 1 1) [0, 3, 7] 6
    (any_drop_split _ _ 0 18 c_0_3_7x0
      (c_0_3_7x1))

end Triple1First

end LineGram

end Conway99
