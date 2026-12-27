module

public import Conway99.LineSearch.Triple1All

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2Third

open GramSearch

theorem c_0_0_12x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 12])).drop 0).take 12).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 12])).drop 12).take 15).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 12])).drop 27).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 0, 12]) = false :=
  node_of_kids (specL 2 4) [0, 0, 12] 6
    (any_drop_split _ _ 0 12 c_0_0_12x0
      (any_drop_split _ _ 12 15 c_0_0_12x1
      (c_0_0_12x2)))

theorem c_0_1_0x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 0])).drop 0).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 0])).drop 19).take 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 0])).drop 40).take 20).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 0])).drop 60).take 16).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 0])).drop 76).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 0]) = false :=
  node_of_kids (specL 2 4) [0, 1, 0] 6
    (any_drop_split _ _ 0 19 c_0_1_0x0
      (any_drop_split _ _ 19 21 c_0_1_0x1
      (any_drop_split _ _ 40 20 c_0_1_0x2
      (any_drop_split _ _ 60 16 c_0_1_0x3
      (c_0_1_0x4)))))

theorem c_0_1_1x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 1])).drop 0).take 23).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 1])).drop 23).take 20).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 1])).drop 43).take 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 1])).drop 64).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 1]) = false :=
  node_of_kids (specL 2 4) [0, 1, 1] 6
    (any_drop_split _ _ 0 23 c_0_1_1x0
      (any_drop_split _ _ 23 20 c_0_1_1x1
      (any_drop_split _ _ 43 21 c_0_1_1x2
      (c_0_1_1x3))))

theorem c_0_1_11x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 11])).drop 0).take 23).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 11])).drop 23).take 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 11])).drop 44).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 11]) = false :=
  node_of_kids (specL 2 4) [0, 1, 11] 6
    (any_drop_split _ _ 0 23 c_0_1_11x0
      (any_drop_split _ _ 23 21 c_0_1_11x1
      (c_0_1_11x2)))

theorem c_0_1_2x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 2])).drop 0).take 17).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 2])).drop 17).take 13).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 2])).drop 30).take 16).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 2])).drop 46).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 2]) = false :=
  node_of_kids (specL 2 4) [0, 1, 2] 6
    (any_drop_split _ _ 0 17 c_0_1_2x0
      (any_drop_split _ _ 17 13 c_0_1_2x1
      (any_drop_split _ _ 30 16 c_0_1_2x2
      (c_0_1_2x3))))

theorem c_0_1_3x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 3])).drop 0).take 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 3])).drop 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 3]) = false :=
  node_of_kids (specL 2 4) [0, 1, 3] 6
    (any_drop_split _ _ 0 21 c_0_1_3x0
      (c_0_1_3x1))

theorem c_0_1_6x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 6])).drop 0).take 20).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 6])).drop 20).take 20).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 6])).drop 40).take 20).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 6])).drop 60).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 6]) = false :=
  node_of_kids (specL 2 4) [0, 1, 6] 6
    (any_drop_split _ _ 0 20 c_0_1_6x0
      (any_drop_split _ _ 20 20 c_0_1_6x1
      (any_drop_split _ _ 40 20 c_0_1_6x2
      (c_0_1_6x3))))

theorem c_0_2_0x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 0])).drop 0).take 14).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 0])).drop 14).take 16).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 0])).drop 30).take 10).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x3 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 0])).drop 40).take 10).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x4 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 0])).drop 50).take 8).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x5 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 0])).drop 58).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 0]) = false :=
  node_of_kids (specL 2 4) [0, 2, 0] 6
    (any_drop_split _ _ 0 14 c_0_2_0x0
      (any_drop_split _ _ 14 16 c_0_2_0x1
      (any_drop_split _ _ 30 10 c_0_2_0x2
      (any_drop_split _ _ 40 10 c_0_2_0x3
      (any_drop_split _ _ 50 8 c_0_2_0x4
      (c_0_2_0x5))))))

theorem c_0_2_11x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 11])).drop 0).take 12).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 11])).drop 12).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 11])).drop 31).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 11]) = false :=
  node_of_kids (specL 2 4) [0, 2, 11] 6
    (any_drop_split _ _ 0 12 c_0_2_11x0
      (any_drop_split _ _ 12 19 c_0_2_11x1
      (c_0_2_11x2)))

theorem c_0_2_14x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 14])).drop 0).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_14x1 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 14])).drop 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_14 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 14]) = false :=
  node_of_kids (specL 2 4) [0, 2, 14] 6
    (any_drop_split _ _ 0 19 c_0_2_14x0
      (c_0_2_14x1))

theorem c_0_3_8x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 8])).drop 0).take 15).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_8x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 8])).drop 15).take 17).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_8x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 8])).drop 32).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_8 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 3, 8]) = false :=
  node_of_kids (specL 2 4) [0, 3, 8] 6
    (any_drop_split _ _ 0 15 c_0_3_8x0
      (any_drop_split _ _ 15 17 c_0_3_8x1
      (c_0_3_8x2)))

end Triple2Third

end LineGram

end Conway99
