module

public import Conway99.NineSearch.CyclicE

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem c_0_0_13_0_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 13, 0, 4])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_13_0_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 13, 0, 4])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_13_0_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 13, 0, 4]) = false :=
  node_of_kids (spec9) [0, 0, 13, 0, 4] 5
    (any_drop_split _ _ 0 3 c_0_0_13_0_4x0
      (c_0_0_13_0_4x1))

theorem c_0_0_2_15_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 15, 2])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_15_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 15, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_15_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 2, 15, 2]) = false :=
  node_of_kids (spec9) [0, 0, 2, 15, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_2_15_2x0
      (c_0_0_2_15_2x1))

theorem c_0_0_2_1_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 1, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_1_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 1, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_1_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 2, 1, 4]) = false :=
  node_of_kids (spec9) [0, 0, 2, 1, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_2_1_4x0
      (c_0_0_2_1_4x1))

theorem c_0_0_2_21_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 21, 2])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_21_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 21, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_21_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 2, 21, 2]) = false :=
  node_of_kids (spec9) [0, 0, 2, 21, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_2_21_2x0
      (c_0_0_2_21_2x1))

theorem c_0_0_2_4_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 4, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_4_3x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 4, 3])).drop 2).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_4_3x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 2, 4, 3])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_4_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 2, 4, 3]) = false :=
  node_of_kids (spec9) [0, 0, 2, 4, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_2_4_3x0
      (any_drop_split _ _ 2 4 c_0_0_2_4_3x1
      (c_0_0_2_4_3x2)))

theorem c_0_0_7_2_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 2, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_7_2_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 2, 0])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_7_2_0x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 2, 0])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_7_2_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 7, 2, 0]) = false :=
  node_of_kids (spec9) [0, 0, 7, 2, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_7_2_0x0
      (any_drop_split _ _ 2 1 c_0_0_7_2_0x1
      (c_0_0_7_2_0x2)))

theorem c_0_0_7_2_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 2, 3])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_7_2_3x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 2, 3])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_7_2_3x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 2, 3])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_7_2_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 7, 2, 3]) = false :=
  node_of_kids (spec9) [0, 0, 7, 2, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_7_2_3x0
      (any_drop_split _ _ 1 2 c_0_0_7_2_3x1
      (c_0_0_7_2_3x2)))

theorem c_0_0_7_32_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 32, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_7_32_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 32, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_7_32_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 7, 32, 0]) = false :=
  node_of_kids (spec9) [0, 0, 7, 32, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_7_32_0x0
      (c_0_0_7_32_0x1))

theorem c_0_0_7_6_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 6, 2])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_7_6_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 7, 6, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_7_6_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 7, 6, 2]) = false :=
  node_of_kids (spec9) [0, 0, 7, 6, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_7_6_2x0
      (c_0_0_7_6_2x1))

theorem c_0_1_12_1_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 12, 1, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_12_1_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 12, 1, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_12_1_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 12, 1, 0]) = false :=
  node_of_kids (spec9) [0, 1, 12, 1, 0] 5
    (any_drop_split _ _ 0 4 c_0_1_12_1_0x0
      (c_0_1_12_1_0x1))

theorem c_0_1_8_13_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 8, 13, 0])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_8_13_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 8, 13, 0])).drop 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_8_13_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 8, 13, 0]) = false :=
  node_of_kids (spec9) [0, 1, 8, 13, 0] 5
    (any_drop_split _ _ 0 1 c_0_1_8_13_0x0
      (c_0_1_8_13_0x1))

theorem c_0_2_12_17_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 17, 2])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_12_17_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 17, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_12_17_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 12, 17, 2]) = false :=
  node_of_kids (spec9) [0, 2, 12, 17, 2] 5
    (any_drop_split _ _ 0 5 c_0_2_12_17_2x0
      (c_0_2_12_17_2x1))

theorem c_0_2_12_23_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 23, 2])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_12_23_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 23, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_12_23_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 12, 23, 2]) = false :=
  node_of_kids (spec9) [0, 2, 12, 23, 2] 5
    (any_drop_split _ _ 0 5 c_0_2_12_23_2x0
      (c_0_2_12_23_2x1))

theorem c_0_2_12_31_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 31, 1])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_12_31_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 31, 1])).drop 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_12_31_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 12, 31, 1]) = false :=
  node_of_kids (spec9) [0, 2, 12, 31, 1] 5
    (any_drop_split _ _ 0 1 c_0_2_12_31_1x0
      (c_0_2_12_31_1x1))

theorem c_0_2_12_34_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 34, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_12_34_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 34, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_12_34_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 12, 34, 0]) = false :=
  node_of_kids (spec9) [0, 2, 12, 34, 0] 5
    (any_drop_split _ _ 0 2 c_0_2_12_34_0x0
      (c_0_2_12_34_0x1))

theorem c_0_2_12_6_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 6, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_12_6_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 6, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_12_6_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 12, 6, 4]) = false :=
  node_of_kids (spec9) [0, 2, 12, 6, 4] 5
    (any_drop_split _ _ 0 2 c_0_2_12_6_4x0
      (c_0_2_12_6_4x1))

theorem c_0_2_12_9_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 9, 3])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_12_9_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 12, 9, 3])).drop 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_12_9_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 12, 9, 3]) = false :=
  node_of_kids (spec9) [0, 2, 12, 9, 3] 5
    (any_drop_split _ _ 0 1 c_0_2_12_9_3x0
      (c_0_2_12_9_3x1))

theorem c_0_0_13_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 0])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_13_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 0])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_13_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 0])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_13_0x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 0])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_13_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 13, 0]) = false :=
  node_of_kids (spec9) [0, 0, 13, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_13_0x0
      (any_drop_split _ _ 2 1 c_0_0_13_0x1
      (any_drop_split _ _ 3 1 c_0_0_13_0x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 13, 0] 4 6 n_0_0_13_0_4)
      (c_0_0_13_0x4)))))

theorem c_0_0_13_15x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 15])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_13_15x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 15])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_13_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 13, 15]) = false :=
  node_of_kids (spec9) [0, 0, 13, 15] 6
    (any_drop_split _ _ 0 4 c_0_0_13_15x0
      (c_0_0_13_15x1))

theorem c_0_0_13_21x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 21])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_13_21x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 21])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_13_21 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 13, 21]) = false :=
  node_of_kids (spec9) [0, 0, 13, 21] 6
    (any_drop_split _ _ 0 4 c_0_0_13_21x0
      (c_0_0_13_21x1))

theorem c_0_0_13_26x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 26])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_13_26x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 26])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_13_26x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 13, 26])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_13_26 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 13, 26]) = false :=
  node_of_kids (spec9) [0, 0, 13, 26] 6
    (any_drop_split _ _ 0 2 c_0_0_13_26x0
      (any_drop_split _ _ 2 1 c_0_0_13_26x1
      (c_0_0_13_26x2)))

theorem c_0_0_2_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 1])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 1])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 1])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 1]) = false :=
  node_of_kids (spec9) [0, 0, 2, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_2_1x0
      (any_drop_split _ _ 1 3 c_0_0_2_1x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 2, 1] 4 6 n_0_0_2_1_4)
      (c_0_0_2_1x3))))

theorem c_0_0_2_11x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 11])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 11])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_11 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 11]) = false :=
  node_of_kids (spec9) [0, 0, 2, 11] 6
    (any_drop_split _ _ 0 4 c_0_0_2_11x0
      (c_0_0_2_11x1))

theorem c_0_0_2_12x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 12])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 12])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_12 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 12]) = false :=
  node_of_kids (spec9) [0, 0, 2, 12] 6
    (any_drop_split _ _ 0 5 c_0_0_2_12x0
      (c_0_0_2_12x1))

theorem c_0_0_2_15x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 15])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_15x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 15])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_15x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 15])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 15]) = false :=
  node_of_kids (spec9) [0, 0, 2, 15] 6
    (any_drop_split _ _ 0 1 c_0_0_2_15x0
      (any_drop_split _ _ 1 1 c_0_0_2_15x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 2, 15] 2 6 n_0_0_2_15_2)
      (c_0_0_2_15x3))))

theorem c_0_0_2_18x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 18])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 18])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_18 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 18]) = false :=
  node_of_kids (spec9) [0, 0, 2, 18] 6
    (any_drop_split _ _ 0 4 c_0_0_2_18x0
      (c_0_0_2_18x1))

theorem c_0_0_2_21x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 21])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 21])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 21])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_21 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 21]) = false :=
  node_of_kids (spec9) [0, 0, 2, 21] 6
    (any_drop_split _ _ 0 1 c_0_0_2_21x0
      (any_drop_split _ _ 1 1 c_0_0_2_21x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 2, 21] 2 6 n_0_0_2_21_2)
      (c_0_0_2_21x3))))

theorem c_0_0_2_3x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 3])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_3x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 3])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_3 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 3]) = false :=
  node_of_kids (spec9) [0, 0, 2, 3] 6
    (any_drop_split _ _ 0 3 c_0_0_2_3x0
      (c_0_0_2_3x1))

theorem c_0_0_2_34x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 34])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_34x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 34])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_34x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 34])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_34 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 34]) = false :=
  node_of_kids (spec9) [0, 0, 2, 34] 6
    (any_drop_split _ _ 0 1 c_0_0_2_34x0
      (any_drop_split _ _ 1 3 c_0_0_2_34x1
      (c_0_0_2_34x2)))

theorem c_0_0_2_37x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 37])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_37x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 37])).drop 1).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_37x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 37])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_37 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 37]) = false :=
  node_of_kids (spec9) [0, 0, 2, 37] 6
    (any_drop_split _ _ 0 1 c_0_0_2_37x0
      (any_drop_split _ _ 1 4 c_0_0_2_37x1
      (c_0_0_2_37x2)))

theorem c_0_0_2_4x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 4])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 4])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 4])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 4]) = false :=
  node_of_kids (spec9) [0, 0, 2, 4] 6
    (any_drop_split _ _ 0 1 c_0_0_2_4x0
      (any_drop_split _ _ 1 2 c_0_0_2_4x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 2, 4] 3 6 n_0_0_2_4_3)
      (c_0_0_2_4x3))))

theorem c_0_0_2_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 7])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 2, 7])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 2, 7]) = false :=
  node_of_kids (spec9) [0, 0, 2, 7] 6
    (any_drop_split _ _ 0 5 c_0_0_2_7x0
      (c_0_0_2_7x1))

theorem c_0_0_7_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 2])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_7_2x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 2])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_7_2x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 2])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_7_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 7, 2]) = false :=
  node_of_kids (spec9) [0, 0, 7, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 7, 2] 0 6 n_0_0_7_2_0)
      (any_drop_split _ _ 1 2 c_0_0_7_2x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 7, 2] 3 6 n_0_0_7_2_3)
      (any_drop_split _ _ 4 1 c_0_0_7_2x3
      (c_0_0_7_2x4)))))

theorem c_0_0_7_32x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 32])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_7_32x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 32])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_7_32x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 32])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_7_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 7, 32]) = false :=
  node_of_kids (spec9) [0, 0, 7, 32] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 7, 32] 0 6 n_0_0_7_32_0)
      (any_drop_split _ _ 1 2 c_0_0_7_32x1
      (any_drop_split _ _ 3 2 c_0_0_7_32x2
      (c_0_0_7_32x3))))

theorem c_0_0_7_36x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 36])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_7_36x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 36])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_7_36 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 7, 36]) = false :=
  node_of_kids (spec9) [0, 0, 7, 36] 6
    (any_drop_split _ _ 0 5 c_0_0_7_36x0
      (c_0_0_7_36x1))

theorem c_0_0_7_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 6])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_7_6x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 6])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_7_6x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 7, 6])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_7_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 7, 6]) = false :=
  node_of_kids (spec9) [0, 0, 7, 6] 6
    (any_drop_split _ _ 0 2 c_0_0_7_6x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 7, 6] 2 6 n_0_0_7_6_2)
      (any_drop_split _ _ 3 2 c_0_0_7_6x2
      (c_0_0_7_6x3))))

theorem c_0_0_9_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 9, 0])).drop 0).take 10).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_9_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 9, 0])).drop 10).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_9_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 9, 0]) = false :=
  node_of_kids (spec9) [0, 0, 9, 0] 6
    (any_drop_split _ _ 0 10 c_0_0_9_0x0
      (c_0_0_9_0x1))

theorem c_0_1_12_1x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 12, 1])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_12_1x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 12, 1])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_12_1x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 12, 1])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_12_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 12, 1]) = false :=
  node_of_kids (spec9) [0, 1, 12, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 12, 1] 0 6 n_0_1_12_1_0)
      (any_drop_split _ _ 1 3 c_0_1_12_1x1
      (any_drop_split _ _ 4 1 c_0_1_12_1x2
      (c_0_1_12_1x3))))

theorem c_0_1_12_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 12, 2])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_12_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 12, 2])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_12_2x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 12, 2])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_12_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 12, 2]) = false :=
  node_of_kids (spec9) [0, 1, 12, 2] 6
    (any_drop_split _ _ 0 3 c_0_1_12_2x0
      (any_drop_split _ _ 3 1 c_0_1_12_2x1
      (c_0_1_12_2x2)))

theorem c_0_1_12_38x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 12, 38])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_12_38x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 12, 38])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_12_38 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 12, 38]) = false :=
  node_of_kids (spec9) [0, 1, 12, 38] 6
    (any_drop_split _ _ 0 3 c_0_1_12_38x0
      (c_0_1_12_38x1))

theorem c_0_1_1_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 1, 0])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_1_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 1, 0])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_1_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 1, 0]) = false :=
  node_of_kids (spec9) [0, 1, 1, 0] 6
    (any_drop_split _ _ 0 5 c_0_1_1_0x0
      (c_0_1_1_0x1))

theorem c_0_1_1_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 1, 32])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_1_32x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 1, 32])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_1_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 1, 32]) = false :=
  node_of_kids (spec9) [0, 1, 1, 32] 6
    (any_drop_split _ _ 0 3 c_0_1_1_32x0
      (c_0_1_1_32x1))

theorem c_0_1_1_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 1, 8])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_1_8x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 1, 8])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_1_8x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 1, 8])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_1_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 1, 8]) = false :=
  node_of_kids (spec9) [0, 1, 1, 8] 6
    (any_drop_split _ _ 0 2 c_0_1_1_8x0
      (any_drop_split _ _ 2 2 c_0_1_1_8x1
      (c_0_1_1_8x2)))

theorem c_0_1_8_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 0])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 0])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 0]) = false :=
  node_of_kids (spec9) [0, 1, 8, 0] 6
    (any_drop_split _ _ 0 3 c_0_1_8_0x0
      (c_0_1_8_0x1))

theorem c_0_1_8_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 1])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_1x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 1])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 1]) = false :=
  node_of_kids (spec9) [0, 1, 8, 1] 6
    (any_drop_split _ _ 0 5 c_0_1_8_1x0
      (c_0_1_8_1x1))

theorem c_0_1_8_13x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 13])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_13x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 13])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_13x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 13])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_13 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 13]) = false :=
  node_of_kids (spec9) [0, 1, 8, 13] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 8, 13] 0 6 n_0_1_8_13_0)
      (any_drop_split _ _ 1 1 c_0_1_8_13x1
      (any_drop_split _ _ 2 2 c_0_1_8_13x2
      (c_0_1_8_13x3))))

theorem c_0_1_8_27x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 27])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_27x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 27])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_27x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 27])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_27 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 27]) = false :=
  node_of_kids (spec9) [0, 1, 8, 27] 6
    (any_drop_split _ _ 0 1 c_0_1_8_27x0
      (any_drop_split _ _ 1 2 c_0_1_8_27x1
      (c_0_1_8_27x2)))

theorem c_0_1_8_30x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 30])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_30x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 30])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_30x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 30])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_30 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 30]) = false :=
  node_of_kids (spec9) [0, 1, 8, 30] 6
    (any_drop_split _ _ 0 1 c_0_1_8_30x0
      (any_drop_split _ _ 1 3 c_0_1_8_30x1
      (c_0_1_8_30x2)))

theorem c_0_1_8_39x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 39])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_39x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 39])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_39 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 39]) = false :=
  node_of_kids (spec9) [0, 1, 8, 39] 6
    (any_drop_split _ _ 0 3 c_0_1_8_39x0
      (c_0_1_8_39x1))

theorem c_0_1_8_4x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 4])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_4x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 4])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 4]) = false :=
  node_of_kids (spec9) [0, 1, 8, 4] 6
    (any_drop_split _ _ 0 5 c_0_1_8_4x0
      (c_0_1_8_4x1))

theorem c_0_1_8_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 6])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_6x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 6])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 6]) = false :=
  node_of_kids (spec9) [0, 1, 8, 6] 6
    (any_drop_split _ _ 0 2 c_0_1_8_6x0
      (c_0_1_8_6x1))

theorem c_0_1_8_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 9])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_9x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 9])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_8_9x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 8, 9])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_8_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 8, 9]) = false :=
  node_of_kids (spec9) [0, 1, 8, 9] 6
    (any_drop_split _ _ 0 1 c_0_1_8_9x0
      (any_drop_split _ _ 1 2 c_0_1_8_9x1
      (c_0_1_8_9x2)))

theorem c_0_2_12_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 0])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 0])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_12_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 12, 0]) = false :=
  node_of_kids (spec9) [0, 2, 12, 0] 6
    (any_drop_split _ _ 0 3 c_0_2_12_0x0
      (c_0_2_12_0x1))

theorem c_0_2_12_17x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 17])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_17x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 17])).drop 3).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_17x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 17])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_12_17 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 12, 17]) = false :=
  node_of_kids (spec9) [0, 2, 12, 17] 6
    (any_drop_split _ _ 0 2 c_0_2_12_17x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 12, 17] 2 6 n_0_2_12_17_2)
      (any_drop_split _ _ 3 3 c_0_2_12_17x2
      (c_0_2_12_17x3))))

theorem c_0_2_12_23x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 23])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_23x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 23])).drop 3).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_23x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 23])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_12_23 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 12, 23]) = false :=
  node_of_kids (spec9) [0, 2, 12, 23] 6
    (any_drop_split _ _ 0 2 c_0_2_12_23x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 12, 23] 2 6 n_0_2_12_23_2)
      (any_drop_split _ _ 3 3 c_0_2_12_23x2
      (c_0_2_12_23x3))))

theorem c_0_2_12_31x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 31])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_31x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 31])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_31x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 31])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_12_31 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 12, 31]) = false :=
  node_of_kids (spec9) [0, 2, 12, 31] 6
    (any_drop_split _ _ 0 1 c_0_2_12_31x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 12, 31] 1 6 n_0_2_12_31_1)
      (any_drop_split _ _ 2 2 c_0_2_12_31x2
      (c_0_2_12_31x3))))

theorem c_0_2_12_34x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 34])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_34x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 34])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_34x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 34])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_12_34 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 12, 34]) = false :=
  node_of_kids (spec9) [0, 2, 12, 34] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 12, 34] 0 6 n_0_2_12_34_0)
      (any_drop_split _ _ 1 2 c_0_2_12_34x1
      (any_drop_split _ _ 3 2 c_0_2_12_34x2
      (c_0_2_12_34x3))))

theorem c_0_2_12_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 6])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_6x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 6])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_6x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 6])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_12_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 12, 6]) = false :=
  node_of_kids (spec9) [0, 2, 12, 6] 6
    (any_drop_split _ _ 0 2 c_0_2_12_6x0
      (any_drop_split _ _ 2 2 c_0_2_12_6x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 12, 6] 4 6 n_0_2_12_6_4)
      (c_0_2_12_6x3))))

theorem c_0_2_12_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 9])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_9x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 9])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_12_9x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 12, 9])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_12_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 12, 9]) = false :=
  node_of_kids (spec9) [0, 2, 12, 9] 6
    (any_drop_split _ _ 0 1 c_0_2_12_9x0
      (any_drop_split _ _ 1 2 c_0_2_12_9x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 2, 12, 9] 3 6 n_0_2_12_9_3)
      (c_0_2_12_9x3))))

theorem c_0_2_18_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 18, 0])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_18_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 18, 0])).drop 5).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_18_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 18, 0])).drop 10).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_18_0x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 18, 0])).drop 14).take 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_18_0x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 18, 0])).drop 21).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_18_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 18, 0]) = false :=
  node_of_kids (spec9) [0, 2, 18, 0] 6
    (any_drop_split _ _ 0 5 c_0_2_18_0x0
      (any_drop_split _ _ 5 5 c_0_2_18_0x1
      (any_drop_split _ _ 10 4 c_0_2_18_0x2
      (any_drop_split _ _ 14 7 c_0_2_18_0x3
      (c_0_2_18_0x4)))))

theorem c_0_2_6_30x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 6, 30])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_6_30x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 6, 30])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_6_30 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 6, 30]) = false :=
  node_of_kids (spec9) [0, 2, 6, 30] 6
    (any_drop_split _ _ 0 2 c_0_2_6_30x0
      (c_0_2_6_30x1))

theorem c_0_2_6_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 6, 8])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_6_8x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 6, 8])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_6_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 6, 8]) = false :=
  node_of_kids (spec9) [0, 2, 6, 8] 6
    (any_drop_split _ _ 0 2 c_0_2_6_8x0
      (c_0_2_6_8x1))

theorem c_0_4_2_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 2, 0])).drop 0).take 13).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_2_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 2, 0])).drop 13).take 14).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_2_0x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 2, 0])).drop 27).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_2_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 2, 0]) = false :=
  node_of_kids (spec9) [0, 4, 2, 0] 6
    (any_drop_split _ _ 0 13 c_0_4_2_0x0
      (any_drop_split _ _ 13 14 c_0_4_2_0x1
      (c_0_4_2_0x2)))

theorem c_0_4_2_14x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 2, 14])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_2_14x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 2, 14])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_2_14 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 2, 14]) = false :=
  node_of_kids (spec9) [0, 4, 2, 14] 6
    (any_drop_split _ _ 0 5 c_0_4_2_14x0
      (c_0_4_2_14x1))

theorem c_0_4_3_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 3, 0])).drop 0).take 11).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_3_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 3, 0])).drop 11).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_3_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 3, 0]) = false :=
  node_of_kids (spec9) [0, 4, 3, 0] 6
    (any_drop_split _ _ 0 11 c_0_4_3_0x0
      (c_0_4_3_0x1))

theorem c_0_4_7_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 7, 0])).drop 0).take 20).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_7_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 7, 0])).drop 20).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_7_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 7, 0]) = false :=
  node_of_kids (spec9) [0, 4, 7, 0] 6
    (any_drop_split _ _ 0 20 c_0_4_7_0x0
      (c_0_4_7_0x1))

theorem c_0_0_13x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 13])).drop 1).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_13x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 13])).drop 10).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_13x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 13])).drop 16).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_13x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 13])).drop 22).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_13x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 13])).drop 27).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_13 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 13]) = false :=
  node_of_kids (spec9) [0, 0, 13] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 13] 0 7 n_0_0_13_0)
      (any_drop_split _ _ 1 9 c_0_0_13x1
      (any_drop_split _ _ 10 5 c_0_0_13x2
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 0, 13] 15 7 n_0_0_13_15)
      (any_drop_split _ _ 16 5 c_0_0_13x4
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 0, 13] 21 7 n_0_0_13_21)
      (any_drop_split _ _ 22 4 c_0_0_13x6
      (any_drop_split _ _ 26 1 (heavy_step (spec9) [0, 0, 13] 26 7 n_0_0_13_26)
      (c_0_0_13x8)))))))))

theorem c_0_0_18x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 18])).drop 0).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_18x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 18])).drop 5).take 12).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_18x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 18])).drop 17).take 16).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_18x3 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 18])).drop 33).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_18 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 18]) = false :=
  node_of_kids (spec9) [0, 0, 18] 7
    (any_drop_split _ _ 0 5 c_0_0_18x0
      (any_drop_split _ _ 5 12 c_0_0_18x1
      (any_drop_split _ _ 17 16 c_0_0_18x2
      (c_0_0_18x3))))

theorem c_0_0_2x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 2).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 5).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 8).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 13).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 16).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 19).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 22).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x17 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 28).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x19 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 35).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x21 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 38).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x22 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 43).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x23 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 46).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_2x24 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 2])).drop 49).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 2]) = false :=
  node_of_kids (spec9) [0, 0, 2] 7
    (any_drop_split _ _ 0 1 c_0_0_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 2] 1 7 n_0_0_2_1)
      (any_drop_split _ _ 2 1 c_0_0_2x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 2] 3 7 n_0_0_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 2] 4 7 n_0_0_2_4)
      (any_drop_split _ _ 5 2 c_0_0_2x5
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 0, 2] 7 7 n_0_0_2_7)
      (any_drop_split _ _ 8 3 c_0_0_2x7
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 0, 2] 11 7 n_0_0_2_11)
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 0, 2] 12 7 n_0_0_2_12)
      (any_drop_split _ _ 13 2 c_0_0_2x10
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 0, 2] 15 7 n_0_0_2_15)
      (any_drop_split _ _ 16 2 c_0_0_2x12
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 0, 2] 18 7 n_0_0_2_18)
      (any_drop_split _ _ 19 2 c_0_0_2x14
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 0, 2] 21 7 n_0_0_2_21)
      (any_drop_split _ _ 22 6 c_0_0_2x16
      (any_drop_split _ _ 28 6 c_0_0_2x17
      (any_drop_split _ _ 34 1 (heavy_step (spec9) [0, 0, 2] 34 7 n_0_0_2_34)
      (any_drop_split _ _ 35 2 c_0_0_2x19
      (any_drop_split _ _ 37 1 (heavy_step (spec9) [0, 0, 2] 37 7 n_0_0_2_37)
      (any_drop_split _ _ 38 5 c_0_0_2x21
      (any_drop_split _ _ 43 3 c_0_0_2x22
      (any_drop_split _ _ 46 3 c_0_0_2x23
      (c_0_0_2x24)))))))))))))))))))))))))

theorem c_0_0_7x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 3).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_7x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 7).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_7x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 11).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_7x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 16).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_7x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 26).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_7x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 33).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_7x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 37).take 12).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_7x12 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 7])).drop 49).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 7]) = false :=
  node_of_kids (spec9) [0, 0, 7] 7
    (any_drop_split _ _ 0 2 c_0_0_7x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 7] 2 7 n_0_0_7_2)
      (any_drop_split _ _ 3 3 c_0_0_7x2
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 7] 6 7 n_0_0_7_6)
      (any_drop_split _ _ 7 4 c_0_0_7x4
      (any_drop_split _ _ 11 5 c_0_0_7x5
      (any_drop_split _ _ 16 10 c_0_0_7x6
      (any_drop_split _ _ 26 6 c_0_0_7x7
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 0, 7] 32 7 n_0_0_7_32)
      (any_drop_split _ _ 33 3 c_0_0_7x9
      (any_drop_split _ _ 36 1 (heavy_step (spec9) [0, 0, 7] 36 7 n_0_0_7_36)
      (any_drop_split _ _ 37 12 c_0_0_7x11
      (c_0_0_7x12)))))))))))))

theorem c_0_0_9x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 9])).drop 1).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_9x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 9])).drop 3).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_9x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 9])).drop 5).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_9x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 9])).drop 9).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_9x5 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 9])).drop 17).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_9 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 9]) = false :=
  node_of_kids (spec9) [0, 0, 9] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 9] 0 7 n_0_0_9_0)
      (any_drop_split _ _ 1 2 c_0_0_9x1
      (any_drop_split _ _ 3 2 c_0_0_9x2
      (any_drop_split _ _ 5 4 c_0_0_9x3
      (any_drop_split _ _ 9 8 c_0_0_9x4
      (c_0_0_9x5))))))

theorem c_0_1_1x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 1).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 4).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_1x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 9).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_1x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 12).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_1x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 15).take 17).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_1x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 33).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_1x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 40).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_1x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 45).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_1x11 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 1])).drop 55).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 1]) = false :=
  node_of_kids (spec9) [0, 1, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 1] 0 7 n_0_1_1_0)
      (any_drop_split _ _ 1 3 c_0_1_1x1
      (any_drop_split _ _ 4 4 c_0_1_1x2
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 1, 1] 8 7 n_0_1_1_8)
      (any_drop_split _ _ 9 3 c_0_1_1x4
      (any_drop_split _ _ 12 3 c_0_1_1x5
      (any_drop_split _ _ 15 17 c_0_1_1x6
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 1, 1] 32 7 n_0_1_1_32)
      (any_drop_split _ _ 33 7 c_0_1_1x8
      (any_drop_split _ _ 40 5 c_0_1_1x9
      (any_drop_split _ _ 45 10 c_0_1_1x10
      (c_0_1_1x11))))))))))))

theorem c_0_1_12x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 3).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 9).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 11).take 12).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 23).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 30).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 31).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 33).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 39).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_12x12 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 12])).drop 45).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 12]) = false :=
  node_of_kids (spec9) [0, 1, 12] 7
    (any_drop_split _ _ 0 1 c_0_1_12x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 12] 1 7 n_0_1_12_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 12] 2 7 n_0_1_12_2)
      (any_drop_split _ _ 3 6 c_0_1_12x3
      (any_drop_split _ _ 9 2 c_0_1_12x4
      (any_drop_split _ _ 11 12 c_0_1_12x5
      (any_drop_split _ _ 23 7 c_0_1_12x6
      (any_drop_split _ _ 30 1 c_0_1_12x7
      (any_drop_split _ _ 31 2 c_0_1_12x8
      (any_drop_split _ _ 33 5 c_0_1_12x9
      (any_drop_split _ _ 38 1 (heavy_step (spec9) [0, 1, 12] 38 7 n_0_1_12_38)
      (any_drop_split _ _ 39 6 c_0_1_12x11
      (c_0_1_12x12)))))))))))))

theorem c_0_1_8x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 5).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 7).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 10).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 14).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 20).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 23).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 24).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 26).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 28).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 31).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 40).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_8x21 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 8])).drop 48).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 8]) = false :=
  node_of_kids (spec9) [0, 1, 8] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 8] 0 7 n_0_1_8_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 8] 1 7 n_0_1_8_1)
      (any_drop_split _ _ 2 2 c_0_1_8x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 8] 4 7 n_0_1_8_4)
      (any_drop_split _ _ 5 1 c_0_1_8x4
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 1, 8] 6 7 n_0_1_8_6)
      (any_drop_split _ _ 7 2 c_0_1_8x6
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 1, 8] 9 7 n_0_1_8_9)
      (any_drop_split _ _ 10 3 c_0_1_8x8
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 1, 8] 13 7 n_0_1_8_13)
      (any_drop_split _ _ 14 6 c_0_1_8x10
      (any_drop_split _ _ 20 3 c_0_1_8x11
      (any_drop_split _ _ 23 1 c_0_1_8x12
      (any_drop_split _ _ 24 2 c_0_1_8x13
      (any_drop_split _ _ 26 1 c_0_1_8x14
      (any_drop_split _ _ 27 1 (heavy_step (spec9) [0, 1, 8] 27 7 n_0_1_8_27)
      (any_drop_split _ _ 28 2 c_0_1_8x16
      (any_drop_split _ _ 30 1 (heavy_step (spec9) [0, 1, 8] 30 7 n_0_1_8_30)
      (any_drop_split _ _ 31 8 c_0_1_8x18
      (any_drop_split _ _ 39 1 (heavy_step (spec9) [0, 1, 8] 39 7 n_0_1_8_39)
      (any_drop_split _ _ 40 8 c_0_1_8x20
      (c_0_1_8x21))))))))))))))))))))))

theorem c_0_2_12x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 1).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 7).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 10).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 13).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 14).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 18).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 20).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 24).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 28).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x15 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 32).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x17 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 35).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 44).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x19 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 45).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 46).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_12x21 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 12])).drop 49).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 12]) = false :=
  node_of_kids (spec9) [0, 2, 12] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 12] 0 7 n_0_2_12_0)
      (any_drop_split _ _ 1 5 c_0_2_12x1
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 2, 12] 6 7 n_0_2_12_6)
      (any_drop_split _ _ 7 2 c_0_2_12x3
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 2, 12] 9 7 n_0_2_12_9)
      (any_drop_split _ _ 10 3 c_0_2_12x5
      (any_drop_split _ _ 13 1 c_0_2_12x6
      (any_drop_split _ _ 14 3 c_0_2_12x7
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 2, 12] 17 7 n_0_2_12_17)
      (any_drop_split _ _ 18 2 c_0_2_12x9
      (any_drop_split _ _ 20 3 c_0_2_12x10
      (any_drop_split _ _ 23 1 (heavy_step (spec9) [0, 2, 12] 23 7 n_0_2_12_23)
      (any_drop_split _ _ 24 4 c_0_2_12x12
      (any_drop_split _ _ 28 3 c_0_2_12x13
      (any_drop_split _ _ 31 1 (heavy_step (spec9) [0, 2, 12] 31 7 n_0_2_12_31)
      (any_drop_split _ _ 32 2 c_0_2_12x15
      (any_drop_split _ _ 34 1 (heavy_step (spec9) [0, 2, 12] 34 7 n_0_2_12_34)
      (any_drop_split _ _ 35 9 c_0_2_12x17
      (any_drop_split _ _ 44 1 c_0_2_12x18
      (any_drop_split _ _ 45 1 c_0_2_12x19
      (any_drop_split _ _ 46 3 c_0_2_12x20
      (c_0_2_12x21))))))))))))))))))))))

theorem c_0_2_18x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 18])).drop 1).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_18x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 18])).drop 6).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_18x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 18])).drop 11).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_18x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 18])).drop 15).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_18x5 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 18])).drop 22).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_18 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 18]) = false :=
  node_of_kids (spec9) [0, 2, 18] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 18] 0 7 n_0_2_18_0)
      (any_drop_split _ _ 1 5 c_0_2_18x1
      (any_drop_split _ _ 6 5 c_0_2_18x2
      (any_drop_split _ _ 11 4 c_0_2_18x3
      (any_drop_split _ _ 15 7 c_0_2_18x4
      (c_0_2_18x5))))))

theorem c_0_2_6x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 6])).drop 0).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 6])).drop 9).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 6])).drop 11).take 15).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_6x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 6])).drop 26).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_6x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 6])).drop 31).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_6x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 6])).drop 33).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_6x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 6])).drop 44).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 6]) = false :=
  node_of_kids (spec9) [0, 2, 6] 7
    (any_drop_split _ _ 0 8 c_0_2_6x0
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 2, 6] 8 7 n_0_2_6_8)
      (any_drop_split _ _ 9 2 c_0_2_6x2
      (any_drop_split _ _ 11 15 c_0_2_6x3
      (any_drop_split _ _ 26 4 c_0_2_6x4
      (any_drop_split _ _ 30 1 (heavy_step (spec9) [0, 2, 6] 30 7 n_0_2_6_30)
      (any_drop_split _ _ 31 2 c_0_2_6x6
      (any_drop_split _ _ 33 11 c_0_2_6x7
      (c_0_2_6x8)))))))))

theorem c_0_3_12x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 12])).drop 0).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_12x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 12])).drop 9).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_12x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 12])).drop 19).take 13).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_12x3 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 12])).drop 32).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_12 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 12]) = false :=
  node_of_kids (spec9) [0, 3, 12] 7
    (any_drop_split _ _ 0 9 c_0_3_12x0
      (any_drop_split _ _ 9 10 c_0_3_12x1
      (any_drop_split _ _ 19 13 c_0_3_12x2
      (c_0_3_12x3))))

theorem c_0_4_2x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 2])).drop 1).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_2x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 2])).drop 5).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_2x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 2])).drop 11).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_2x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 2])).drop 15).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_2x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 2])).drop 26).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_2 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 2]) = false :=
  node_of_kids (spec9) [0, 4, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 4, 2] 0 7 n_0_4_2_0)
      (any_drop_split _ _ 1 4 c_0_4_2x1
      (any_drop_split _ _ 5 6 c_0_4_2x2
      (any_drop_split _ _ 11 3 c_0_4_2x3
      (any_drop_split _ _ 14 1 (heavy_step (spec9) [0, 4, 2] 14 7 n_0_4_2_14)
      (any_drop_split _ _ 15 11 c_0_4_2x5
      (c_0_4_2x6)))))))

theorem c_0_4_3x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 3])).drop 1).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_3x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 3])).drop 3).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_3x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 3])).drop 8).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_3x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 3])).drop 15).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_3x5 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 3])).drop 23).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_3 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 3]) = false :=
  node_of_kids (spec9) [0, 4, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 4, 3] 0 7 n_0_4_3_0)
      (any_drop_split _ _ 1 2 c_0_4_3x1
      (any_drop_split _ _ 3 5 c_0_4_3x2
      (any_drop_split _ _ 8 7 c_0_4_3x3
      (any_drop_split _ _ 15 8 c_0_4_3x4
      (c_0_4_3x5))))))

theorem c_0_4_7x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 7])).drop 1).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_7x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 7])).drop 3).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_7x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 7])).drop 9).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_7x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 7])).drop 10).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_7x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 7])).drop 13).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_7x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 7])).drop 20).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_7 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 7]) = false :=
  node_of_kids (spec9) [0, 4, 7] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 4, 7] 0 7 n_0_4_7_0)
      (any_drop_split _ _ 1 2 c_0_4_7x1
      (any_drop_split _ _ 3 6 c_0_4_7x2
      (any_drop_split _ _ 9 1 c_0_4_7x3
      (any_drop_split _ _ 10 3 c_0_4_7x4
      (any_drop_split _ _ 13 7 c_0_4_7x5
      (c_0_4_7x6)))))))

end Cyclic

end NineGram

end Conway99
