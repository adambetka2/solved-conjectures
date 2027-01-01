module

public import Conway99.LineSearch.Triple2AllA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2All

open GramSearch

theorem c_0_0_3_7x0 :
    (((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 0, 3, 7])).drop 0).take 23).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem c_0_0_3_7x1 :
    ((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 0, 3, 7])).drop 23).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem n_0_0_3_7 :
    dfsOpt (specL 2 7) 6 4 (nodeAt (specL 2 7) [0, 0, 3, 7]) = false :=
  node_of_kids (specL 2 7) [0, 0, 3, 7] 5
    (any_drop_split _ _ 0 23 c_0_0_3_7x0
      (c_0_0_3_7x1))

theorem c_0_3_0_33x0 :
    (((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 3, 0, 33])).drop 0).take 11).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem c_0_3_0_33x1 :
    ((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 3, 0, 33])).drop 11).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem n_0_3_0_33 :
    dfsOpt (specL 2 7) 6 4 (nodeAt (specL 2 7) [0, 3, 0, 33]) = false :=
  node_of_kids (specL 2 7) [0, 3, 0, 33] 5
    (any_drop_split _ _ 0 11 c_0_3_0_33x0
      (c_0_3_0_33x1))

theorem c_0_4_0_0x0 :
    (((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 4, 0, 0])).drop 0).take 12).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem c_0_4_0_0x1 :
    ((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 4, 0, 0])).drop 12).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem n_0_4_0_0 :
    dfsOpt (specL 2 7) 6 4 (nodeAt (specL 2 7) [0, 4, 0, 0]) = false :=
  node_of_kids (specL 2 7) [0, 4, 0, 0] 5
    (any_drop_split _ _ 0 12 c_0_4_0_0x0
      (c_0_4_0_0x1))

theorem c_0_4_0_1x0 :
    (((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 4, 0, 1])).drop 0).take 10).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem c_0_4_0_1x1 :
    ((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 4, 0, 1])).drop 10).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem n_0_4_0_1 :
    dfsOpt (specL 2 7) 6 4 (nodeAt (specL 2 7) [0, 4, 0, 1]) = false :=
  node_of_kids (specL 2 7) [0, 4, 0, 1] 5
    (any_drop_split _ _ 0 10 c_0_4_0_1x0
      (c_0_4_0_1x1))

theorem c_0_4_0_2x0 :
    (((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 4, 0, 2])).drop 0).take 11).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem c_0_4_0_2x1 :
    ((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 4, 0, 2])).drop 11).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem n_0_4_0_2 :
    dfsOpt (specL 2 7) 6 4 (nodeAt (specL 2 7) [0, 4, 0, 2]) = false :=
  node_of_kids (specL 2 7) [0, 4, 0, 2] 5
    (any_drop_split _ _ 0 11 c_0_4_0_2x0
      (c_0_4_0_2x1))

theorem c_0_0_3x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 3])).drop 0).take 7).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 3])).drop 8).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 3]) = false :=
  node_of_kids (specL 2 7) [0, 0, 3] 6
    (any_drop_split _ _ 0 7 c_0_0_3x0
      (any_drop_split _ _ 7 1 (heavy_step (specL 2 7) [0, 0, 3] 7 6 n_0_0_3_7)
      (c_0_0_3x2)))

theorem c_0_0_6x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 6])).drop 0).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 6])).drop 22).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 6])).drop 42).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 6])).drop 61).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 6]) = false :=
  node_of_kids (specL 2 7) [0, 0, 6] 6
    (any_drop_split _ _ 0 22 c_0_0_6x0
      (any_drop_split _ _ 22 20 c_0_0_6x1
      (any_drop_split _ _ 42 19 c_0_0_6x2
      (c_0_0_6x3))))

theorem c_0_0_7x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 7])).drop 0).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 7])).drop 19).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 7])).drop 39).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 7]) = false :=
  node_of_kids (specL 2 7) [0, 0, 7] 6
    (any_drop_split _ _ 0 19 c_0_0_7x0
      (any_drop_split _ _ 19 20 c_0_0_7x1
      (c_0_0_7x2)))

theorem c_0_1_1x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 1])).drop 0).take 23).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 1])).drop 23).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 1])).drop 43).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 1])).drop 64).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 1]) = false :=
  node_of_kids (specL 2 7) [0, 1, 1] 6
    (any_drop_split _ _ 0 23 c_0_1_1x0
      (any_drop_split _ _ 23 20 c_0_1_1x1
      (any_drop_split _ _ 43 21 c_0_1_1x2
      (c_0_1_1x3))))

theorem c_0_1_3x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 3])).drop 0).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 3])).drop 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 3]) = false :=
  node_of_kids (specL 2 7) [0, 1, 3] 6
    (any_drop_split _ _ 0 21 c_0_1_3x0
      (c_0_1_3x1))

theorem c_0_1_6x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 6])).drop 0).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 6])).drop 20).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 6])).drop 40).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 6])).drop 60).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 6]) = false :=
  node_of_kids (specL 2 7) [0, 1, 6] 6
    (any_drop_split _ _ 0 20 c_0_1_6x0
      (any_drop_split _ _ 20 20 c_0_1_6x1
      (any_drop_split _ _ 40 20 c_0_1_6x2
      (c_0_1_6x3))))

theorem c_0_2_14x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 14])).drop 0).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_14x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 14])).drop 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_14 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 14]) = false :=
  node_of_kids (specL 2 7) [0, 2, 14] 6
    (any_drop_split _ _ 0 19 c_0_2_14x0
      (c_0_2_14x1))

theorem c_0_2_2x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 2])).drop 0).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 2])).drop 22).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 2])).drop 41).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 2]) = false :=
  node_of_kids (specL 2 7) [0, 2, 2] 6
    (any_drop_split _ _ 0 22 c_0_2_2x0
      (any_drop_split _ _ 22 19 c_0_2_2x1
      (c_0_2_2x2)))

theorem c_0_3_0x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 0])).drop 0).take 14).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 0])).drop 14).take 7).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 0])).drop 21).take 8).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 0])).drop 29).take 4).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x5 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 0])).drop 34).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 3, 0]) = false :=
  node_of_kids (specL 2 7) [0, 3, 0] 6
    (any_drop_split _ _ 0 14 c_0_3_0x0
      (any_drop_split _ _ 14 7 c_0_3_0x1
      (any_drop_split _ _ 21 8 c_0_3_0x2
      (any_drop_split _ _ 29 4 c_0_3_0x3
      (any_drop_split _ _ 33 1 (heavy_step (specL 2 7) [0, 3, 0] 33 6 n_0_3_0_33)
      (c_0_3_0x5))))))

theorem c_0_3_8x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 8])).drop 0).take 13).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_8x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 8])).drop 13).take 17).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_8x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 8])).drop 30).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_8 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 3, 8]) = false :=
  node_of_kids (specL 2 7) [0, 3, 8] 6
    (any_drop_split _ _ 0 13 c_0_3_8x0
      (any_drop_split _ _ 13 17 c_0_3_8x1
      (c_0_3_8x2)))

theorem c_0_4_0x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 4, 0])).drop 3).take 1).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_4_0x4 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 4, 0])).drop 4).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_4_0 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 4, 0]) = false :=
  node_of_kids (specL 2 7) [0, 4, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 7) [0, 4, 0] 0 6 n_0_4_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 7) [0, 4, 0] 1 6 n_0_4_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 7) [0, 4, 0] 2 6 n_0_4_0_2)
      (any_drop_split _ _ 3 1 c_0_4_0x3
      (c_0_4_0x4)))))

end Triple2All

end LineGram

end Conway99
