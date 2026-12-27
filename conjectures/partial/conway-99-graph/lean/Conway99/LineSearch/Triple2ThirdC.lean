module

public import Conway99.LineSearch.Triple2ThirdA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2Third

open GramSearch

theorem c_0_0_1x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 1])).drop 0).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 1])).drop 19).take 22).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 1])).drop 41).take 22).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 1])).drop 63).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 0, 1]) = false :=
  node_of_kids (specL 2 4) [0, 0, 1] 6
    (any_drop_split _ _ 0 19 c_0_0_1x0
      (any_drop_split _ _ 19 22 c_0_0_1x1
      (any_drop_split _ _ 41 22 c_0_0_1x2
      (c_0_0_1x3))))

theorem c_0_0_16x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 16])).drop 0).take 15).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_16x1 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 16])).drop 15).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_16 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 0, 16]) = false :=
  node_of_kids (specL 2 4) [0, 0, 16] 6
    (any_drop_split _ _ 0 15 c_0_0_16x0
      (c_0_0_16x1))

theorem c_0_0_2x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 2])).drop 0).take 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 2])).drop 21).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 2])).drop 40).take 16).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x3 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 2])).drop 56).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 0, 2]) = false :=
  node_of_kids (specL 2 4) [0, 0, 2] 6
    (any_drop_split _ _ 0 21 c_0_0_2x0
      (any_drop_split _ _ 21 19 c_0_0_2x1
      (any_drop_split _ _ 40 16 c_0_0_2x2
      (c_0_0_2x3))))

theorem c_0_1_10x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 10])).drop 0).take 16).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 10])).drop 16).take 14).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 10])).drop 30).take 16).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x3 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 10])).drop 46).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 10]) = false :=
  node_of_kids (specL 2 4) [0, 1, 10] 6
    (any_drop_split _ _ 0 16 c_0_1_10x0
      (any_drop_split _ _ 16 14 c_0_1_10x1
      (any_drop_split _ _ 30 16 c_0_1_10x2
      (c_0_1_10x3))))

theorem c_0_1_7x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 7])).drop 0).take 22).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 7])).drop 22).take 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 7])).drop 43).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 7]) = false :=
  node_of_kids (specL 2 4) [0, 1, 7] 6
    (any_drop_split _ _ 0 22 c_0_1_7x0
      (any_drop_split _ _ 22 21 c_0_1_7x1
      (c_0_1_7x2)))

theorem c_0_1_8x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 8])).drop 0).take 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 8])).drop 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 8]) = false :=
  node_of_kids (specL 2 4) [0, 1, 8] 6
    (any_drop_split _ _ 0 18 c_0_1_8x0
      (c_0_1_8x1))

theorem c_0_2_5x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 5])).drop 0).take 7).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 5])).drop 7).take 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 5])).drop 28).take 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 5])).drop 46).take 15).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x4 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 5])).drop 61).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 5]) = false :=
  node_of_kids (specL 2 4) [0, 2, 5] 6
    (any_drop_split _ _ 0 7 c_0_2_5x0
      (any_drop_split _ _ 7 21 c_0_2_5x1
      (any_drop_split _ _ 28 18 c_0_2_5x2
      (any_drop_split _ _ 46 15 c_0_2_5x3
      (c_0_2_5x4)))))

theorem c_0_2_7x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 7])).drop 0).take 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 7])).drop 18).take 10).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 7])).drop 28).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 7]) = false :=
  node_of_kids (specL 2 4) [0, 2, 7] 6
    (any_drop_split _ _ 0 18 c_0_2_7x0
      (any_drop_split _ _ 18 10 c_0_2_7x1
      (c_0_2_7x2)))

theorem c_0_3_2x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 2])).drop 0).take 16).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 2])).drop 16).take 15).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 2])).drop 31).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 3, 2]) = false :=
  node_of_kids (specL 2 4) [0, 3, 2] 6
    (any_drop_split _ _ 0 16 c_0_3_2x0
      (any_drop_split _ _ 16 15 c_0_3_2x1
      (c_0_3_2x2)))

theorem c_0_3_4x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 4])).drop 0).take 12).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 4])).drop 12).take 10).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 4])).drop 22).take 6).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x3 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 4])).drop 28).take 9).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x4 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 4])).drop 37).take 9).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x5 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 4])).drop 46).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 3, 4]) = false :=
  node_of_kids (specL 2 4) [0, 3, 4] 6
    (any_drop_split _ _ 0 12 c_0_3_4x0
      (any_drop_split _ _ 12 10 c_0_3_4x1
      (any_drop_split _ _ 22 6 c_0_3_4x2
      (any_drop_split _ _ 28 9 c_0_3_4x3
      (any_drop_split _ _ 37 9 c_0_3_4x4
      (c_0_3_4x5))))))

theorem c_0_3_5x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 5])).drop 0).take 17).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 5])).drop 17).take 15).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 5])).drop 32).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 3, 5]) = false :=
  node_of_kids (specL 2 4) [0, 3, 5] 6
    (any_drop_split _ _ 0 17 c_0_3_5x0
      (any_drop_split _ _ 17 15 c_0_3_5x1
      (c_0_3_5x2)))

end Triple2Third

end LineGram

end Conway99
