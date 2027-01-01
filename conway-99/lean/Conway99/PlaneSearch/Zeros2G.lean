module

public import Conway99.PlaneSearch.Zeros2E

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros2

open GramSearch

theorem c_0_0_0_0_11_84x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 11, 84])).drop 0).take 20).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_11_84x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 11, 84])).drop 20).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_11_84 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 11, 84]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 11, 84] 4
    (any_drop_split _ _ 0 20 c_0_0_0_0_11_84x0
      (c_0_0_0_0_11_84x1))

theorem c_0_0_0_1_15_65x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 15, 65])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_15_65x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 15, 65])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_15_65 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 15, 65]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 15, 65] 4
    (any_drop_split _ _ 0 21 c_0_0_0_1_15_65x0
      (c_0_0_0_1_15_65x1))

theorem c_0_0_0_1_17_58x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 17, 58])).drop 0).take 19).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_17_58x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 17, 58])).drop 19).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_17_58x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 17, 58])).drop 36).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_17_58 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 17, 58]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 17, 58] 4
    (any_drop_split _ _ 0 19 c_0_0_0_1_17_58x0
      (any_drop_split _ _ 19 17 c_0_0_0_1_17_58x1
      (c_0_0_0_1_17_58x2)))

theorem c_0_0_0_1_19_11x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 19, 11])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_19_11x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 19, 11])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_19_11 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 19, 11]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 19, 11] 4
    (any_drop_split _ _ 0 12 c_0_0_0_1_19_11x0
      (c_0_0_0_1_19_11x1))

theorem c_0_0_0_2_21_2x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 21, 2])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_21_2x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 21, 2])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_21_2 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 21, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 21, 2] 4
    (any_drop_split _ _ 0 21 c_0_0_0_2_21_2x0
      (c_0_0_0_2_21_2x1))

theorem c_0_0_0_2_2_10x0 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 2, 10])).drop 0).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_2_10 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 2, 10]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 2, 10] 4
    (c_0_0_0_2_2_10x0)

theorem c_0_0_0_2_9_40x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 9, 40])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_9_40x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 9, 40])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_9_40 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 9, 40]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 9, 40] 4
    (any_drop_split _ _ 0 12 c_0_0_0_2_9_40x0
      (c_0_0_0_2_9_40x1))

theorem c_0_0_0_3_13_31x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 13, 31])).drop 0).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_13_31x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 13, 31])).drop 17).take 10).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_13_31x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 13, 31])).drop 27).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_13_31 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 13, 31]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 13, 31] 4
    (any_drop_split _ _ 0 17 c_0_0_0_3_13_31x0
      (any_drop_split _ _ 17 10 c_0_0_0_3_13_31x1
      (c_0_0_0_3_13_31x2)))

theorem c_0_0_0_3_15_1x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 1])).drop 0).take 26).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_15_1x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 1])).drop 26).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_15_1 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 1]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 15, 1] 4
    (any_drop_split _ _ 0 26 c_0_0_0_3_15_1x0
      (c_0_0_0_3_15_1x1))

theorem c_0_0_0_3_15_2x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 2])).drop 0).take 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_15_2x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 2])).drop 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_15_2 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 15, 2] 4
    (any_drop_split _ _ 0 24 c_0_0_0_3_15_2x0
      (c_0_0_0_3_15_2x1))

theorem c_0_0_0_3_15_4x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 4])).drop 0).take 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_15_4x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 4])).drop 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_15_4 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 15, 4] 4
    (any_drop_split _ _ 0 23 c_0_0_0_3_15_4x0
      (c_0_0_0_3_15_4x1))

theorem c_0_0_0_3_15_5x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 5])).drop 0).take 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_15_5x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 5])).drop 24).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_15_5x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 5])).drop 41).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_15_5 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 5]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 15, 5] 4
    (any_drop_split _ _ 0 24 c_0_0_0_3_15_5x0
      (any_drop_split _ _ 24 17 c_0_0_0_3_15_5x1
      (c_0_0_0_3_15_5x2)))

theorem c_0_0_0_3_15_6x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 6])).drop 0).take 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_15_6x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 6])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_15_6 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 6]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 15, 6] 4
    (any_drop_split _ _ 0 18 c_0_0_0_3_15_6x0
      (c_0_0_0_3_15_6x1))

theorem c_0_0_0_3_15_7x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 7])).drop 0).take 19).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_15_7x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 7])).drop 19).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_15_7 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 7]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 15, 7] 4
    (any_drop_split _ _ 0 19 c_0_0_0_3_15_7x0
      (c_0_0_0_3_15_7x1))

theorem c_0_0_0_3_15_8x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 8])).drop 0).take 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_15_8x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 8])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_15_8 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 15, 8]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 15, 8] 4
    (any_drop_split _ _ 0 18 c_0_0_0_3_15_8x0
      (c_0_0_0_3_15_8x1))

theorem c_0_0_0_0_1x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 4).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 10).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 14).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 17).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 21).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 24).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 26).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 30).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 36).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 41).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 45).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 48).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 54).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 57).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 63).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 68).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 74).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 82).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 83).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x20 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1])).drop 87).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_1 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 1]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_1x0
      (any_drop_split _ _ 4 6 c_0_0_0_0_1x1
      (any_drop_split _ _ 10 4 c_0_0_0_0_1x2
      (any_drop_split _ _ 14 3 c_0_0_0_0_1x3
      (any_drop_split _ _ 17 4 c_0_0_0_0_1x4
      (any_drop_split _ _ 21 3 c_0_0_0_0_1x5
      (any_drop_split _ _ 24 2 c_0_0_0_0_1x6
      (any_drop_split _ _ 26 4 c_0_0_0_0_1x7
      (any_drop_split _ _ 30 6 c_0_0_0_0_1x8
      (any_drop_split _ _ 36 5 c_0_0_0_0_1x9
      (any_drop_split _ _ 41 4 c_0_0_0_0_1x10
      (any_drop_split _ _ 45 3 c_0_0_0_0_1x11
      (any_drop_split _ _ 48 6 c_0_0_0_0_1x12
      (any_drop_split _ _ 54 3 c_0_0_0_0_1x13
      (any_drop_split _ _ 57 6 c_0_0_0_0_1x14
      (any_drop_split _ _ 63 5 c_0_0_0_0_1x15
      (any_drop_split _ _ 68 6 c_0_0_0_0_1x16
      (any_drop_split _ _ 74 8 c_0_0_0_0_1x17
      (any_drop_split _ _ 82 1 c_0_0_0_0_1x18
      (any_drop_split _ _ 83 4 c_0_0_0_0_1x19
      (c_0_0_0_0_1x20)))))))))))))))))))))

theorem c_0_0_0_0_11x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 0).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 3).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 8).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 13).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 18).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 21).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 27).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 34).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 36).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 39).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 43).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 44).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 48).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 52).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 56).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 59).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 65).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 70).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 76).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 85).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x21 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11])).drop 90).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_11 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 11]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 11] 5
    (any_drop_split _ _ 0 3 c_0_0_0_0_11x0
      (any_drop_split _ _ 3 5 c_0_0_0_0_11x1
      (any_drop_split _ _ 8 5 c_0_0_0_0_11x2
      (any_drop_split _ _ 13 5 c_0_0_0_0_11x3
      (any_drop_split _ _ 18 3 c_0_0_0_0_11x4
      (any_drop_split _ _ 21 6 c_0_0_0_0_11x5
      (any_drop_split _ _ 27 7 c_0_0_0_0_11x6
      (any_drop_split _ _ 34 2 c_0_0_0_0_11x7
      (any_drop_split _ _ 36 3 c_0_0_0_0_11x8
      (any_drop_split _ _ 39 4 c_0_0_0_0_11x9
      (any_drop_split _ _ 43 1 c_0_0_0_0_11x10
      (any_drop_split _ _ 44 4 c_0_0_0_0_11x11
      (any_drop_split _ _ 48 4 c_0_0_0_0_11x12
      (any_drop_split _ _ 52 4 c_0_0_0_0_11x13
      (any_drop_split _ _ 56 3 c_0_0_0_0_11x14
      (any_drop_split _ _ 59 6 c_0_0_0_0_11x15
      (any_drop_split _ _ 65 5 c_0_0_0_0_11x16
      (any_drop_split _ _ 70 6 c_0_0_0_0_11x17
      (any_drop_split _ _ 76 8 c_0_0_0_0_11x18
      (any_drop_split _ _ 84 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 11] 84 5 n_0_0_0_0_11_84)
      (any_drop_split _ _ 85 5 c_0_0_0_0_11x20
      (c_0_0_0_0_11x21))))))))))))))))))))))

theorem c_0_0_0_1_15x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 0).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 9).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 16).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 22).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 29).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 33).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 37).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 44).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 53).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 60).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_15x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15])).drop 66).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_15 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 15]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 15] 5
    (any_drop_split _ _ 0 9 c_0_0_0_1_15x0
      (any_drop_split _ _ 9 7 c_0_0_0_1_15x1
      (any_drop_split _ _ 16 6 c_0_0_0_1_15x2
      (any_drop_split _ _ 22 7 c_0_0_0_1_15x3
      (any_drop_split _ _ 29 4 c_0_0_0_1_15x4
      (any_drop_split _ _ 33 4 c_0_0_0_1_15x5
      (any_drop_split _ _ 37 7 c_0_0_0_1_15x6
      (any_drop_split _ _ 44 9 c_0_0_0_1_15x7
      (any_drop_split _ _ 53 7 c_0_0_0_1_15x8
      (any_drop_split _ _ 60 5 c_0_0_0_1_15x9
      (any_drop_split _ _ 65 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 15] 65 5 n_0_0_0_1_15_65)
      (c_0_0_0_1_15x11))))))))))))

theorem c_0_0_0_1_17x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 0).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 9).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 17).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 24).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 31).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 35).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 41).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 48).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 54).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 59).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_17x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17])).drop 64).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_17 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 17]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 17] 5
    (any_drop_split _ _ 0 9 c_0_0_0_1_17x0
      (any_drop_split _ _ 9 8 c_0_0_0_1_17x1
      (any_drop_split _ _ 17 7 c_0_0_0_1_17x2
      (any_drop_split _ _ 24 7 c_0_0_0_1_17x3
      (any_drop_split _ _ 31 4 c_0_0_0_1_17x4
      (any_drop_split _ _ 35 6 c_0_0_0_1_17x5
      (any_drop_split _ _ 41 7 c_0_0_0_1_17x6
      (any_drop_split _ _ 48 6 c_0_0_0_1_17x7
      (any_drop_split _ _ 54 4 c_0_0_0_1_17x8
      (any_drop_split _ _ 58 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 17] 58 5 n_0_0_0_1_17_58)
      (any_drop_split _ _ 59 5 c_0_0_0_1_17x10
      (c_0_0_0_1_17x11))))))))))))

theorem c_0_0_0_1_19x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 2).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 5).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 8).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 12).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 17).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 22).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 29).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 31).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 34).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_19x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19])).drop 37).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_19 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 19]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 19] 5
    (any_drop_split _ _ 0 2 c_0_0_0_1_19x0
      (any_drop_split _ _ 2 3 c_0_0_0_1_19x1
      (any_drop_split _ _ 5 3 c_0_0_0_1_19x2
      (any_drop_split _ _ 8 3 c_0_0_0_1_19x3
      (any_drop_split _ _ 11 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 19] 11 5 n_0_0_0_1_19_11)
      (any_drop_split _ _ 12 5 c_0_0_0_1_19x5
      (any_drop_split _ _ 17 5 c_0_0_0_1_19x6
      (any_drop_split _ _ 22 7 c_0_0_0_1_19x7
      (any_drop_split _ _ 29 2 c_0_0_0_1_19x8
      (any_drop_split _ _ 31 3 c_0_0_0_1_19x9
      (any_drop_split _ _ 34 3 c_0_0_0_1_19x10
      (c_0_0_0_1_19x11))))))))))))

theorem c_0_0_0_2_2x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 7).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 11).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 14).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 18).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 22).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 25).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 32).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 36).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 42).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 46).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 47).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 51).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 55).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 58).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 61).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 64).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 67).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 73).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 77).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x22 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 83).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x23 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 88).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x24 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2])).drop 90).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_2 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_2x0
      (any_drop_split _ _ 4 3 c_0_0_0_2_2x1
      (any_drop_split _ _ 7 3 c_0_0_0_2_2x2
      (any_drop_split _ _ 10 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 2] 10 5 n_0_0_0_2_2_10)
      (any_drop_split _ _ 11 3 c_0_0_0_2_2x4
      (any_drop_split _ _ 14 4 c_0_0_0_2_2x5
      (any_drop_split _ _ 18 4 c_0_0_0_2_2x6
      (any_drop_split _ _ 22 3 c_0_0_0_2_2x7
      (any_drop_split _ _ 25 7 c_0_0_0_2_2x8
      (any_drop_split _ _ 32 4 c_0_0_0_2_2x9
      (any_drop_split _ _ 36 6 c_0_0_0_2_2x10
      (any_drop_split _ _ 42 4 c_0_0_0_2_2x11
      (any_drop_split _ _ 46 1 c_0_0_0_2_2x12
      (any_drop_split _ _ 47 4 c_0_0_0_2_2x13
      (any_drop_split _ _ 51 4 c_0_0_0_2_2x14
      (any_drop_split _ _ 55 3 c_0_0_0_2_2x15
      (any_drop_split _ _ 58 3 c_0_0_0_2_2x16
      (any_drop_split _ _ 61 3 c_0_0_0_2_2x17
      (any_drop_split _ _ 64 3 c_0_0_0_2_2x18
      (any_drop_split _ _ 67 6 c_0_0_0_2_2x19
      (any_drop_split _ _ 73 4 c_0_0_0_2_2x20
      (any_drop_split _ _ 77 6 c_0_0_0_2_2x21
      (any_drop_split _ _ 83 5 c_0_0_0_2_2x22
      (any_drop_split _ _ 88 2 c_0_0_0_2_2x23
      (c_0_0_0_2_2x24)))))))))))))))))))))))))

theorem c_0_0_0_2_21x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 0).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 1).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 3).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 6).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 10).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 13).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 15).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 19).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 21).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 24).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 27).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 30).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 31).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x14 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21])).drop 33).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_21 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 21]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 21] 5
    (any_drop_split _ _ 0 1 c_0_0_0_2_21x0
      (any_drop_split _ _ 1 1 c_0_0_0_2_21x1
      (any_drop_split _ _ 2 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 21] 2 5 n_0_0_0_2_21_2)
      (any_drop_split _ _ 3 3 c_0_0_0_2_21x3
      (any_drop_split _ _ 6 4 c_0_0_0_2_21x4
      (any_drop_split _ _ 10 3 c_0_0_0_2_21x5
      (any_drop_split _ _ 13 2 c_0_0_0_2_21x6
      (any_drop_split _ _ 15 4 c_0_0_0_2_21x7
      (any_drop_split _ _ 19 2 c_0_0_0_2_21x8
      (any_drop_split _ _ 21 3 c_0_0_0_2_21x9
      (any_drop_split _ _ 24 3 c_0_0_0_2_21x10
      (any_drop_split _ _ 27 3 c_0_0_0_2_21x11
      (any_drop_split _ _ 30 1 c_0_0_0_2_21x12
      (any_drop_split _ _ 31 2 c_0_0_0_2_21x13
      (c_0_0_0_2_21x14)))))))))))))))

theorem c_0_0_0_2_9x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 2).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 5).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 7).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 10).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 14).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 18).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 21).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 24).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 26).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 29).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 34).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_9x13 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9])).drop 41).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_9 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 9]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 9] 5
    (any_drop_split _ _ 0 2 c_0_0_0_2_9x0
      (any_drop_split _ _ 2 3 c_0_0_0_2_9x1
      (any_drop_split _ _ 5 2 c_0_0_0_2_9x2
      (any_drop_split _ _ 7 3 c_0_0_0_2_9x3
      (any_drop_split _ _ 10 4 c_0_0_0_2_9x4
      (any_drop_split _ _ 14 4 c_0_0_0_2_9x5
      (any_drop_split _ _ 18 3 c_0_0_0_2_9x6
      (any_drop_split _ _ 21 3 c_0_0_0_2_9x7
      (any_drop_split _ _ 24 2 c_0_0_0_2_9x8
      (any_drop_split _ _ 26 3 c_0_0_0_2_9x9
      (any_drop_split _ _ 29 5 c_0_0_0_2_9x10
      (any_drop_split _ _ 34 6 c_0_0_0_2_9x11
      (any_drop_split _ _ 40 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 9] 40 5 n_0_0_0_2_9_40)
      (c_0_0_0_2_9x13))))))))))))))

theorem c_0_0_0_3_11x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 11])).drop 0).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_11x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 11])).drop 5).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_11x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 11])).drop 11).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_11x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 11])).drop 19).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_11x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 11])).drop 24).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_11x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 11])).drop 32).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_11x6 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 11])).drop 38).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_11 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 11]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 11] 5
    (any_drop_split _ _ 0 5 c_0_0_0_3_11x0
      (any_drop_split _ _ 5 6 c_0_0_0_3_11x1
      (any_drop_split _ _ 11 8 c_0_0_0_3_11x2
      (any_drop_split _ _ 19 5 c_0_0_0_3_11x3
      (any_drop_split _ _ 24 8 c_0_0_0_3_11x4
      (any_drop_split _ _ 32 6 c_0_0_0_3_11x5
      (c_0_0_0_3_11x6)))))))

theorem c_0_0_0_3_13x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 0).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_13x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 6).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_13x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 14).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_13x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 21).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_13x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 22).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_13x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 29).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_13x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 32).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_13x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 40).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_13x9 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13])).drop 46).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_13 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 13]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 13] 5
    (any_drop_split _ _ 0 6 c_0_0_0_3_13x0
      (any_drop_split _ _ 6 8 c_0_0_0_3_13x1
      (any_drop_split _ _ 14 7 c_0_0_0_3_13x2
      (any_drop_split _ _ 21 1 c_0_0_0_3_13x3
      (any_drop_split _ _ 22 7 c_0_0_0_3_13x4
      (any_drop_split _ _ 29 2 c_0_0_0_3_13x5
      (any_drop_split _ _ 31 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 13] 31 5 n_0_0_0_3_13_31)
      (any_drop_split _ _ 32 8 c_0_0_0_3_13x7
      (any_drop_split _ _ 40 6 c_0_0_0_3_13x8
      (c_0_0_0_3_13x9))))))))))

theorem c_0_0_0_3_15x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 15])).drop 0).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_15x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 15])).drop 3).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_15x9 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 15])).drop 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_15 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 15]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 15] 5
    (any_drop_split _ _ 0 1 c_0_0_0_3_15x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 15] 1 5 n_0_0_0_3_15_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 15] 2 5 n_0_0_0_3_15_2)
      (any_drop_split _ _ 3 1 c_0_0_0_3_15x3
      (any_drop_split _ _ 4 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 15] 4 5 n_0_0_0_3_15_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 15] 5 5 n_0_0_0_3_15_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 15] 6 5 n_0_0_0_3_15_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 15] 7 5 n_0_0_0_3_15_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 15] 8 5 n_0_0_0_3_15_8)
      (c_0_0_0_3_15x9))))))))))

end Zeros2

end PlaneGram

end Conway99
