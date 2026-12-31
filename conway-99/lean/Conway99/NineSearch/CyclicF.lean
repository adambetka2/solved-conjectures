module

public import Conway99.NineSearch.CyclicD

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem c_0_2_10_1_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 2, 10, 1, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_2_10_1_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 2, 10, 1, 0, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_2_10_1_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 2, 10, 1, 0, 0]) = false :=
  node_of_kids (spec9) [0, 2, 10, 1, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_2_10_1_0_0x0
      (c_0_2_10_1_0_0x1))

theorem c_0_2_10_1_0_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 2, 10, 1, 0, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_2_10_1_0_1x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 2, 10, 1, 0, 1])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_2_10_1_0_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 2, 10, 1, 0, 1]) = false :=
  node_of_kids (spec9) [0, 2, 10, 1, 0, 1] 4
    (any_drop_split _ _ 0 3 c_0_2_10_1_0_1x0
      (c_0_2_10_1_0_1x1))

theorem c_0_2_10_4_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 2, 10, 4, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_2_10_4_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 2, 10, 4, 0, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_2_10_4_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 2, 10, 4, 0, 0]) = false :=
  node_of_kids (spec9) [0, 2, 10, 4, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_2_10_4_0_0x0
      (c_0_2_10_4_0_0x1))

theorem c_0_2_10_4_0_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 2, 10, 4, 0, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_2_10_4_0_1x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 2, 10, 4, 0, 1])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_2_10_4_0_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 2, 10, 4, 0, 1]) = false :=
  node_of_kids (spec9) [0, 2, 10, 4, 0, 1] 4
    (any_drop_split _ _ 0 3 c_0_2_10_4_0_1x0
      (c_0_2_10_4_0_1x1))

theorem c_0_3_13_19_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_13_19_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_13_19_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 0]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_3_13_19_0_0x0
      (c_0_3_13_19_0_0x1))

theorem c_0_3_13_19_0_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_13_19_0_1x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 1])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_13_19_0_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 1]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 0, 1] 4
    (any_drop_split _ _ 0 3 c_0_3_13_19_0_1x0
      (c_0_3_13_19_0_1x1))

theorem c_0_3_13_19_0_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_13_19_0_2x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 2])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_13_19_0_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 2]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 0, 2] 4
    (any_drop_split _ _ 0 3 c_0_3_13_19_0_2x0
      (c_0_3_13_19_0_2x1))

theorem c_0_3_13_19_0_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_13_19_0_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 3])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_13_19_0_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 3]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 0, 3] 4
    (any_drop_split _ _ 0 3 c_0_3_13_19_0_3x0
      (c_0_3_13_19_0_3x1))

theorem c_0_3_13_19_0_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_13_19_0_4x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 4])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_13_19_0_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 13, 19, 0, 4]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 0, 4] 4
    (any_drop_split _ _ 0 3 c_0_3_13_19_0_4x0
      (c_0_3_13_19_0_4x1))

theorem c_0_0_5_0_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_5_0_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 0, 0])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_5_0_0x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 0, 0])).drop 4).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_5_0_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 0, 0])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_5_0_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 5, 0, 0]) = false :=
  node_of_kids (spec9) [0, 0, 5, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_5_0_0x0
      (any_drop_split _ _ 3 1 c_0_0_5_0_0x1
      (any_drop_split _ _ 4 2 c_0_0_5_0_0x2
      (c_0_0_5_0_0x3))))

theorem c_0_0_5_0_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 0, 4])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_5_0_4x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 0, 4])).drop 3).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_5_0_4x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 0, 4])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_5_0_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 5, 0, 4]) = false :=
  node_of_kids (spec9) [0, 0, 5, 0, 4] 5
    (any_drop_split _ _ 0 3 c_0_0_5_0_4x0
      (any_drop_split _ _ 3 2 c_0_0_5_0_4x1
      (c_0_0_5_0_4x2)))

theorem c_0_0_5_35_3x0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 35, 3])).drop 0).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_5_35_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 5, 35, 3]) = false :=
  node_of_kids (spec9) [0, 0, 5, 35, 3] 5
    (c_0_0_5_35_3x0)

theorem c_0_0_5_4_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 4, 3])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_5_4_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 4, 3])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_5_4_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 5, 4, 3]) = false :=
  node_of_kids (spec9) [0, 0, 5, 4, 3] 5
    (any_drop_split _ _ 0 5 c_0_0_5_4_3x0
      (c_0_0_5_4_3x1))

theorem c_0_0_5_4_4x0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 5, 4, 4])).drop 0).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_5_4_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 5, 4, 4]) = false :=
  node_of_kids (spec9) [0, 0, 5, 4, 4] 5
    (c_0_0_5_4_4x0)

theorem c_0_1_10_31_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 31, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_10_31_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 31, 1])).drop 2).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_10_31_1x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 31, 1])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_10_31_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 10, 31, 1]) = false :=
  node_of_kids (spec9) [0, 1, 10, 31, 1] 5
    (any_drop_split _ _ 0 2 c_0_1_10_31_1x0
      (any_drop_split _ _ 2 3 c_0_1_10_31_1x1
      (c_0_1_10_31_1x2)))

theorem c_0_1_10_31_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 31, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_10_31_5x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 31, 5])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_10_31_5x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 31, 5])).drop 2).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_10_31_5x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 31, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_10_31_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 10, 31, 5]) = false :=
  node_of_kids (spec9) [0, 1, 10, 31, 5] 5
    (any_drop_split _ _ 0 1 c_0_1_10_31_5x0
      (any_drop_split _ _ 1 1 c_0_1_10_31_5x1
      (any_drop_split _ _ 2 4 c_0_1_10_31_5x2
      (c_0_1_10_31_5x3))))

theorem c_0_1_10_32_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 32, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_10_32_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 32, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_10_32_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 10, 32, 1]) = false :=
  node_of_kids (spec9) [0, 1, 10, 32, 1] 5
    (any_drop_split _ _ 0 2 c_0_1_10_32_1x0
      (c_0_1_10_32_1x1))

theorem c_0_1_10_9_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 9, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_10_9_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 10, 9, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_10_9_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 10, 9, 4]) = false :=
  node_of_kids (spec9) [0, 1, 10, 9, 4] 5
    (any_drop_split _ _ 0 2 c_0_1_10_9_4x0
      (c_0_1_10_9_4x1))

theorem c_0_2_10_13_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 13, 0])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_13_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 13, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_13_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 13, 0]) = false :=
  node_of_kids (spec9) [0, 2, 10, 13, 0] 5
    (any_drop_split _ _ 0 5 c_0_2_10_13_0x0
      (c_0_2_10_13_0x1))

theorem c_0_2_10_13_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 13, 5])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_13_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 13, 5])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_13_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 13, 5]) = false :=
  node_of_kids (spec9) [0, 2, 10, 13, 5] 5
    (any_drop_split _ _ 0 5 c_0_2_10_13_5x0
      (c_0_2_10_13_5x1))

theorem c_0_2_10_13_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 13, 6])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_13_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 13, 6])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_13_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 13, 6]) = false :=
  node_of_kids (spec9) [0, 2, 10, 13, 6] 5
    (any_drop_split _ _ 0 4 c_0_2_10_13_6x0
      (c_0_2_10_13_6x1))

theorem c_0_2_10_1_0x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 1, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_1_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 1, 0]) = false :=
  node_of_kids (spec9) [0, 2, 10, 1, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 10, 1, 0] 0 5 n_0_2_10_1_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 10, 1, 0] 1 5 n_0_2_10_1_0_1)
      (c_0_2_10_1_0x2)))

theorem c_0_2_10_1_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 1, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_1_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 1, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_1_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 1, 1]) = false :=
  node_of_kids (spec9) [0, 2, 10, 1, 1] 5
    (any_drop_split _ _ 0 2 c_0_2_10_1_1x0
      (c_0_2_10_1_1x1))

theorem c_0_2_10_1_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 1, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_1_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 1, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_1_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 1, 2]) = false :=
  node_of_kids (spec9) [0, 2, 10, 1, 2] 5
    (any_drop_split _ _ 0 2 c_0_2_10_1_2x0
      (c_0_2_10_1_2x1))

theorem c_0_2_10_32_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 32, 2])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_32_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 32, 2])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_32_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 32, 2]) = false :=
  node_of_kids (spec9) [0, 2, 10, 32, 2] 5
    (any_drop_split _ _ 0 3 c_0_2_10_32_2x0
      (c_0_2_10_32_2x1))

theorem c_0_2_10_48_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 48, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_48_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 48, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_48_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 48, 0]) = false :=
  node_of_kids (spec9) [0, 2, 10, 48, 0] 5
    (any_drop_split _ _ 0 4 c_0_2_10_48_0x0
      (c_0_2_10_48_0x1))

theorem c_0_2_10_48_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 48, 1])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_48_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 48, 1])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_48_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 48, 1]) = false :=
  node_of_kids (spec9) [0, 2, 10, 48, 1] 5
    (any_drop_split _ _ 0 5 c_0_2_10_48_1x0
      (c_0_2_10_48_1x1))

theorem c_0_2_10_48_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 48, 6])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_48_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 48, 6])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_48_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 48, 6]) = false :=
  node_of_kids (spec9) [0, 2, 10, 48, 6] 5
    (any_drop_split _ _ 0 5 c_0_2_10_48_6x0
      (c_0_2_10_48_6x1))

theorem c_0_2_10_4_0x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 4, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_4_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 4, 0]) = false :=
  node_of_kids (spec9) [0, 2, 10, 4, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 10, 4, 0] 0 5 n_0_2_10_4_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 10, 4, 0] 1 5 n_0_2_10_4_0_1)
      (c_0_2_10_4_0x2)))

theorem c_0_2_10_4_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 4, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_4_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 4, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_4_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 4, 1]) = false :=
  node_of_kids (spec9) [0, 2, 10, 4, 1] 5
    (any_drop_split _ _ 0 2 c_0_2_10_4_1x0
      (c_0_2_10_4_1x1))

theorem c_0_2_10_4_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 4, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_4_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 4, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_4_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 4, 2]) = false :=
  node_of_kids (spec9) [0, 2, 10, 4, 2] 5
    (any_drop_split _ _ 0 2 c_0_2_10_4_2x0
      (c_0_2_10_4_2x1))

theorem c_0_2_10_50_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 50, 0])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_50_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 50, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_50_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 50, 0]) = false :=
  node_of_kids (spec9) [0, 2, 10, 50, 0] 5
    (any_drop_split _ _ 0 5 c_0_2_10_50_0x0
      (c_0_2_10_50_0x1))

theorem c_0_2_10_50_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 50, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_50_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 50, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_50_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 50, 1]) = false :=
  node_of_kids (spec9) [0, 2, 10, 50, 1] 5
    (any_drop_split _ _ 0 4 c_0_2_10_50_1x0
      (c_0_2_10_50_1x1))

theorem c_0_2_10_50_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 50, 6])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_50_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 50, 6])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_50_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 50, 6]) = false :=
  node_of_kids (spec9) [0, 2, 10, 50, 6] 5
    (any_drop_split _ _ 0 5 c_0_2_10_50_6x0
      (c_0_2_10_50_6x1))

theorem c_0_2_10_7_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 7, 0])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_7_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 7, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_7_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 7, 0]) = false :=
  node_of_kids (spec9) [0, 2, 10, 7, 0] 5
    (any_drop_split _ _ 0 5 c_0_2_10_7_0x0
      (c_0_2_10_7_0x1))

theorem c_0_2_10_7_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 7, 5])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_7_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 7, 5])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_7_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 7, 5]) = false :=
  node_of_kids (spec9) [0, 2, 10, 7, 5] 5
    (any_drop_split _ _ 0 4 c_0_2_10_7_5x0
      (c_0_2_10_7_5x1))

theorem c_0_2_10_7_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 7, 6])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_10_7_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 10, 7, 6])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_10_7_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 10, 7, 6]) = false :=
  node_of_kids (spec9) [0, 2, 10, 7, 6] 5
    (any_drop_split _ _ 0 5 c_0_2_10_7_6x0
      (c_0_2_10_7_6x1))

theorem t_0_3_13_19_0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_13_19_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 13, 19, 0]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 13, 19, 0] 0 5 n_0_3_13_19_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 13, 19, 0] 1 5 n_0_3_13_19_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 13, 19, 0] 2 5 n_0_3_13_19_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 13, 19, 0] 3 5 n_0_3_13_19_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 3, 13, 19, 0] 4 5 n_0_3_13_19_0_4)
      (t_0_3_13_19_0))))))

theorem c_0_3_13_19_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_13_19_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_13_19_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 13, 19, 1]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 1] 5
    (any_drop_split _ _ 0 2 c_0_3_13_19_1x0
      (c_0_3_13_19_1x1))

theorem c_0_3_13_19_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_13_19_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_13_19_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 13, 19, 2]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 2] 5
    (any_drop_split _ _ 0 2 c_0_3_13_19_2x0
      (c_0_3_13_19_2x1))

theorem c_0_3_13_19_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_13_19_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_13_19_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 13, 19, 3]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 3] 5
    (any_drop_split _ _ 0 2 c_0_3_13_19_3x0
      (c_0_3_13_19_3x1))

theorem c_0_3_13_19_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_13_19_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_13_19_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 13, 19, 4]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 4] 5
    (any_drop_split _ _ 0 2 c_0_3_13_19_4x0
      (c_0_3_13_19_4x1))

theorem c_0_3_13_19_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_13_19_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 13, 19, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_13_19_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 13, 19, 5]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19, 5] 5
    (any_drop_split _ _ 0 2 c_0_3_13_19_5x0
      (c_0_3_13_19_5x1))

theorem c_0_3_8_0_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 8, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_8_0_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 8, 0, 0])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_8_0_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 8, 0, 0]) = false :=
  node_of_kids (spec9) [0, 3, 8, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_3_8_0_0x0
      (c_0_3_8_0_0x1))

theorem c_0_0_19_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 19, 2])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_19_2x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 19, 2])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_19_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 19, 2]) = false :=
  node_of_kids (spec9) [0, 0, 19, 2] 6
    (any_drop_split _ _ 0 3 c_0_0_19_2x0
      (c_0_0_19_2x1))

theorem c_0_0_19_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 19, 7])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_19_7x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 19, 7])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_19_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 19, 7]) = false :=
  node_of_kids (spec9) [0, 0, 19, 7] 6
    (any_drop_split _ _ 0 4 c_0_0_19_7x0
      (c_0_0_19_7x1))

theorem c_0_0_21_13x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 21, 13])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_21_13x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 21, 13])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_21_13 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 21, 13]) = false :=
  node_of_kids (spec9) [0, 0, 21, 13] 6
    (any_drop_split _ _ 0 5 c_0_0_21_13x0
      (c_0_0_21_13x1))

theorem c_0_0_21_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 21, 2])).drop 0).take 12).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_21_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 21, 2])).drop 12).take 12).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_21_2x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 21, 2])).drop 24).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_21_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 21, 2]) = false :=
  node_of_kids (spec9) [0, 0, 21, 2] 6
    (any_drop_split _ _ 0 12 c_0_0_21_2x0
      (any_drop_split _ _ 12 12 c_0_0_21_2x1
      (c_0_0_21_2x2)))

theorem c_0_0_5_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 0])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_5_0x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 0])).drop 5).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_5_0x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 0])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_5_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 5, 0]) = false :=
  node_of_kids (spec9) [0, 0, 5, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 5, 0] 0 6 n_0_0_5_0_0)
      (any_drop_split _ _ 1 3 c_0_0_5_0x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 5, 0] 4 6 n_0_0_5_0_4)
      (any_drop_split _ _ 5 2 c_0_0_5_0x3
      (c_0_0_5_0x4)))))

theorem c_0_0_5_35x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 35])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_5_35x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 35])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_5_35 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 5, 35]) = false :=
  node_of_kids (spec9) [0, 0, 5, 35] 6
    (any_drop_split _ _ 0 3 c_0_0_5_35x0
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 5, 35] 3 6 n_0_0_5_35_3)
      (c_0_0_5_35x2)))

theorem c_0_0_5_39x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 39])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_5_39x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 39])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_5_39 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 5, 39]) = false :=
  node_of_kids (spec9) [0, 0, 5, 39] 6
    (any_drop_split _ _ 0 4 c_0_0_5_39x0
      (c_0_0_5_39x1))

theorem c_0_0_5_4x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 4])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_5_4x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 5, 4])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_5_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 5, 4]) = false :=
  node_of_kids (spec9) [0, 0, 5, 4] 6
    (any_drop_split _ _ 0 3 c_0_0_5_4x0
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 5, 4] 3 6 n_0_0_5_4_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 5, 4] 4 6 n_0_0_5_4_4)
      (c_0_0_5_4x3))))

theorem c_0_1_10_10x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 10])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_10x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 10])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_10_10 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 10, 10]) = false :=
  node_of_kids (spec9) [0, 1, 10, 10] 6
    (any_drop_split _ _ 0 5 c_0_1_10_10x0
      (c_0_1_10_10x1))

theorem c_0_1_10_31x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 31])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_31x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 31])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_31x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 31])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_31x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 31])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_10_31 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 10, 31]) = false :=
  node_of_kids (spec9) [0, 1, 10, 31] 6
    (any_drop_split _ _ 0 1 c_0_1_10_31x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 10, 31] 1 6 n_0_1_10_31_1)
      (any_drop_split _ _ 2 1 c_0_1_10_31x2
      (any_drop_split _ _ 3 2 c_0_1_10_31x3
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 10, 31] 5 6 n_0_1_10_31_5)
      (c_0_1_10_31x5))))))

theorem c_0_1_10_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 32])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_32x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 32])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_32x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 32])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_10_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 10, 32]) = false :=
  node_of_kids (spec9) [0, 1, 10, 32] 6
    (any_drop_split _ _ 0 1 c_0_1_10_32x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 10, 32] 1 6 n_0_1_10_32_1)
      (any_drop_split _ _ 2 1 c_0_1_10_32x2
      (c_0_1_10_32x3))))

theorem c_0_1_10_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 9])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_9x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 9])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_9x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 9])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_10_9x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 10, 9])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_10_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 10, 9]) = false :=
  node_of_kids (spec9) [0, 1, 10, 9] 6
    (any_drop_split _ _ 0 1 c_0_1_10_9x0
      (any_drop_split _ _ 1 1 c_0_1_10_9x1
      (any_drop_split _ _ 2 2 c_0_1_10_9x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 10, 9] 4 6 n_0_1_10_9_4)
      (c_0_1_10_9x4)))))

theorem c_0_1_15_18x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 15, 18])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_15_18x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 15, 18])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_15_18 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 15, 18]) = false :=
  node_of_kids (spec9) [0, 1, 15, 18] 6
    (any_drop_split _ _ 0 3 c_0_1_15_18x0
      (c_0_1_15_18x1))

theorem c_0_1_20_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 2])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_20_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 2])).drop 4).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_20_2x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 2])).drop 10).take 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_20_2x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 2])).drop 17).take 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_20_2x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 2])).drop 24).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_20_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 20, 2]) = false :=
  node_of_kids (spec9) [0, 1, 20, 2] 6
    (any_drop_split _ _ 0 4 c_0_1_20_2x0
      (any_drop_split _ _ 4 6 c_0_1_20_2x1
      (any_drop_split _ _ 10 7 c_0_1_20_2x2
      (any_drop_split _ _ 17 7 c_0_1_20_2x3
      (c_0_1_20_2x4)))))

theorem c_0_1_20_23x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 23])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_20_23x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 23])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_20_23 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 20, 23]) = false :=
  node_of_kids (spec9) [0, 1, 20, 23] 6
    (any_drop_split _ _ 0 5 c_0_1_20_23x0
      (c_0_1_20_23x1))

theorem c_0_1_20_4x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 4])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_20_4x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 20, 4])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_20_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 20, 4]) = false :=
  node_of_kids (spec9) [0, 1, 20, 4] 6
    (any_drop_split _ _ 0 5 c_0_1_20_4x0
      (c_0_1_20_4x1))

theorem c_0_2_10_1x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 1])).drop 3).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_1x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 1])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 1]) = false :=
  node_of_kids (spec9) [0, 2, 10, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 10, 1] 0 6 n_0_2_10_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 10, 1] 1 6 n_0_2_10_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 10, 1] 2 6 n_0_2_10_1_2)
      (any_drop_split _ _ 3 3 c_0_2_10_1x3
      (c_0_2_10_1x4)))))

theorem c_0_2_10_13x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 13])).drop 1).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_13x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 13])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_13 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 13]) = false :=
  node_of_kids (spec9) [0, 2, 10, 13] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 10, 13] 0 6 n_0_2_10_13_0)
      (any_drop_split _ _ 1 4 c_0_2_10_13x1
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2, 10, 13] 5 6 n_0_2_10_13_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 2, 10, 13] 6 6 n_0_2_10_13_6)
      (c_0_2_10_13x4)))))

theorem c_0_2_10_18x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 18])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_18x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 18])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_18x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 18])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_18 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 18]) = false :=
  node_of_kids (spec9) [0, 2, 10, 18] 6
    (any_drop_split _ _ 0 1 c_0_2_10_18x0
      (any_drop_split _ _ 1 2 c_0_2_10_18x1
      (c_0_2_10_18x2)))

theorem c_0_2_10_24x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 24])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_24x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 24])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_24x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 24])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_24 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 24]) = false :=
  node_of_kids (spec9) [0, 2, 10, 24] 6
    (any_drop_split _ _ 0 1 c_0_2_10_24x0
      (any_drop_split _ _ 1 2 c_0_2_10_24x1
      (c_0_2_10_24x2)))

theorem c_0_2_10_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 32])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_32x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 32])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 32]) = false :=
  node_of_kids (spec9) [0, 2, 10, 32] 6
    (any_drop_split _ _ 0 2 c_0_2_10_32x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 10, 32] 2 6 n_0_2_10_32_2)
      (c_0_2_10_32x2)))

theorem c_0_2_10_4x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 4])).drop 3).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_4x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 4])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 4]) = false :=
  node_of_kids (spec9) [0, 2, 10, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 10, 4] 0 6 n_0_2_10_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 10, 4] 1 6 n_0_2_10_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 10, 4] 2 6 n_0_2_10_4_2)
      (any_drop_split _ _ 3 3 c_0_2_10_4x3
      (c_0_2_10_4x4)))))

theorem c_0_2_10_48x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 48])).drop 2).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_48x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 48])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_48 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 48]) = false :=
  node_of_kids (spec9) [0, 2, 10, 48] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 10, 48] 0 6 n_0_2_10_48_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 10, 48] 1 6 n_0_2_10_48_1)
      (any_drop_split _ _ 2 4 c_0_2_10_48x2
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 2, 10, 48] 6 6 n_0_2_10_48_6)
      (c_0_2_10_48x4)))))

theorem c_0_2_10_50x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 50])).drop 2).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_50x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 50])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_50 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 50]) = false :=
  node_of_kids (spec9) [0, 2, 10, 50] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 10, 50] 0 6 n_0_2_10_50_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 10, 50] 1 6 n_0_2_10_50_1)
      (any_drop_split _ _ 2 4 c_0_2_10_50x2
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 2, 10, 50] 6 6 n_0_2_10_50_6)
      (c_0_2_10_50x4)))))

theorem c_0_2_10_7x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 7])).drop 1).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_10_7x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 10, 7])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_10_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 10, 7]) = false :=
  node_of_kids (spec9) [0, 2, 10, 7] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 10, 7] 0 6 n_0_2_10_7_0)
      (any_drop_split _ _ 1 4 c_0_2_10_7x1
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2, 10, 7] 5 6 n_0_2_10_7_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 2, 10, 7] 6 6 n_0_2_10_7_6)
      (c_0_2_10_7x4)))))

theorem c_0_2_9_15x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 9, 15])).drop 0).take 18).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_9_15x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 9, 15])).drop 18).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_9_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 9, 15]) = false :=
  node_of_kids (spec9) [0, 2, 9, 15] 6
    (any_drop_split _ _ 0 18 c_0_2_9_15x0
      (c_0_2_9_15x1))

theorem c_0_3_10_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 10, 1])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_10_1x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 10, 1])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_10_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 10, 1]) = false :=
  node_of_kids (spec9) [0, 3, 10, 1] 6
    (any_drop_split _ _ 0 4 c_0_3_10_1x0
      (c_0_3_10_1x1))

theorem c_0_3_13_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 1])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_13_1x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 1])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_13_1x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 1])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_13_1x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 1])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_13_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 13, 1]) = false :=
  node_of_kids (spec9) [0, 3, 13, 1] 6
    (any_drop_split _ _ 0 1 c_0_3_13_1x0
      (any_drop_split _ _ 1 1 c_0_3_13_1x1
      (any_drop_split _ _ 2 2 c_0_3_13_1x2
      (c_0_3_13_1x3))))

theorem t_0_3_13_19 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 19])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_13_19 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 13, 19]) = false :=
  node_of_kids (spec9) [0, 3, 13, 19] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 13, 19] 0 6 n_0_3_13_19_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 13, 19] 1 6 n_0_3_13_19_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 13, 19] 2 6 n_0_3_13_19_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 13, 19] 3 6 n_0_3_13_19_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 3, 13, 19] 4 6 n_0_3_13_19_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 3, 13, 19] 5 6 n_0_3_13_19_5)
      (t_0_3_13_19)))))))

theorem c_0_3_13_21x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 21])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_13_21x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 21])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_13_21 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 13, 21]) = false :=
  node_of_kids (spec9) [0, 3, 13, 21] 6
    (any_drop_split _ _ 0 2 c_0_3_13_21x0
      (c_0_3_13_21x1))

theorem c_0_3_13_26x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 26])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_13_26x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 26])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_13_26 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 13, 26]) = false :=
  node_of_kids (spec9) [0, 3, 13, 26] 6
    (any_drop_split _ _ 0 2 c_0_3_13_26x0
      (c_0_3_13_26x1))

theorem c_0_3_13_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 7])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_13_7x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 7])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_13_7x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 7])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_13_7x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 13, 7])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_13_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 13, 7]) = false :=
  node_of_kids (spec9) [0, 3, 13, 7] 6
    (any_drop_split _ _ 0 1 c_0_3_13_7x0
      (any_drop_split _ _ 1 1 c_0_3_13_7x1
      (any_drop_split _ _ 2 2 c_0_3_13_7x2
      (c_0_3_13_7x3))))

theorem c_0_3_14_10x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 14, 10])).drop 0).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_14_10x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 14, 10])).drop 6).take 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_14_10x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 14, 10])).drop 13).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_14_10x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 14, 10])).drop 17).take 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_14_10x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 14, 10])).drop 24).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_14_10 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 14, 10]) = false :=
  node_of_kids (spec9) [0, 3, 14, 10] 6
    (any_drop_split _ _ 0 6 c_0_3_14_10x0
      (any_drop_split _ _ 6 7 c_0_3_14_10x1
      (any_drop_split _ _ 13 4 c_0_3_14_10x2
      (any_drop_split _ _ 17 7 c_0_3_14_10x3
      (c_0_3_14_10x4)))))

theorem c_0_3_8_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 0])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_8_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 0])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_8_0x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 0])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_8_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 8, 0]) = false :=
  node_of_kids (spec9) [0, 3, 8, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 8, 0] 0 6 n_0_3_8_0_0)
      (any_drop_split _ _ 1 2 c_0_3_8_0x1
      (any_drop_split _ _ 3 2 c_0_3_8_0x2
      (c_0_3_8_0x3))))

theorem c_0_3_8_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 2])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_8_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 2])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_8_2x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 2])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_8_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 8, 2]) = false :=
  node_of_kids (spec9) [0, 3, 8, 2] 6
    (any_drop_split _ _ 0 2 c_0_3_8_2x0
      (any_drop_split _ _ 2 2 c_0_3_8_2x1
      (c_0_3_8_2x2)))

theorem c_0_3_8_31x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 31])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_8_31x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 31])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_8_31 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 8, 31]) = false :=
  node_of_kids (spec9) [0, 3, 8, 31] 6
    (any_drop_split _ _ 0 4 c_0_3_8_31x0
      (c_0_3_8_31x1))

theorem c_0_3_8_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 8])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_8_8x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 8, 8])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_8_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 8, 8]) = false :=
  node_of_kids (spec9) [0, 3, 8, 8] 6
    (any_drop_split _ _ 0 4 c_0_3_8_8x0
      (c_0_3_8_8x1))

theorem c_0_4_1_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 1, 0])).drop 0).take 11).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_1_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 1, 0])).drop 11).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_1_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 1, 0]) = false :=
  node_of_kids (spec9) [0, 4, 1, 0] 6
    (any_drop_split _ _ 0 11 c_0_4_1_0x0
      (c_0_4_1_0x1))

theorem c_0_0_19x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 19])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_19x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 19])).drop 3).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_19x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 19])).drop 6).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_19x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 19])).drop 8).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_19x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 19])).drop 11).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_19x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 19])).drop 16).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_19 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 19]) = false :=
  node_of_kids (spec9) [0, 0, 19] 7
    (any_drop_split _ _ 0 2 c_0_0_19x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 19] 2 7 n_0_0_19_2)
      (any_drop_split _ _ 3 3 c_0_0_19x2
      (any_drop_split _ _ 6 1 c_0_0_19x3
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 0, 19] 7 7 n_0_0_19_7)
      (any_drop_split _ _ 8 3 c_0_0_19x5
      (any_drop_split _ _ 11 5 c_0_0_19x6
      (c_0_0_19x7))))))))

theorem c_0_0_21x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 21])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_21x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 21])).drop 3).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_21x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 21])).drop 9).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_21x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 21])).drop 12).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_21x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 21])).drop 14).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_21x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 21])).drop 23).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_21 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 21]) = false :=
  node_of_kids (spec9) [0, 0, 21] 7
    (any_drop_split _ _ 0 2 c_0_0_21x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 21] 2 7 n_0_0_21_2)
      (any_drop_split _ _ 3 6 c_0_0_21x2
      (any_drop_split _ _ 9 3 c_0_0_21x3
      (any_drop_split _ _ 12 1 c_0_0_21x4
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 0, 21] 13 7 n_0_0_21_13)
      (any_drop_split _ _ 14 9 c_0_0_21x6
      (c_0_0_21x7))))))))

theorem c_0_0_5x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 1).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 5).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 8).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 16).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 21).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 30).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 33).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 36).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 40).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 46).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_5x14 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 5])).drop 48).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 5]) = false :=
  node_of_kids (spec9) [0, 0, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 5] 0 7 n_0_0_5_0)
      (any_drop_split _ _ 1 3 c_0_0_5x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 5] 4 7 n_0_0_5_4)
      (any_drop_split _ _ 5 3 c_0_0_5x3
      (any_drop_split _ _ 8 8 c_0_0_5x4
      (any_drop_split _ _ 16 5 c_0_0_5x5
      (any_drop_split _ _ 21 9 c_0_0_5x6
      (any_drop_split _ _ 30 3 c_0_0_5x7
      (any_drop_split _ _ 33 2 c_0_0_5x8
      (any_drop_split _ _ 35 1 (heavy_step (spec9) [0, 0, 5] 35 7 n_0_0_5_35)
      (any_drop_split _ _ 36 3 c_0_0_5x10
      (any_drop_split _ _ 39 1 (heavy_step (spec9) [0, 0, 5] 39 7 n_0_0_5_39)
      (any_drop_split _ _ 40 6 c_0_0_5x12
      (any_drop_split _ _ 46 2 c_0_0_5x13
      (c_0_0_5x14)))))))))))))))

theorem c_0_1_10x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 10])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 10])).drop 2).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 10])).drop 8).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_10x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 10])).drop 11).take 16).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_10x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 10])).drop 27).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_10x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 10])).drop 33).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_10x10 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 10])).drop 44).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 10]) = false :=
  node_of_kids (spec9) [0, 1, 10] 7
    (any_drop_split _ _ 0 2 c_0_1_10x0
      (any_drop_split _ _ 2 6 c_0_1_10x1
      (any_drop_split _ _ 8 1 c_0_1_10x2
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 1, 10] 9 7 n_0_1_10_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 1, 10] 10 7 n_0_1_10_10)
      (any_drop_split _ _ 11 16 c_0_1_10x5
      (any_drop_split _ _ 27 4 c_0_1_10x6
      (any_drop_split _ _ 31 1 (heavy_step (spec9) [0, 1, 10] 31 7 n_0_1_10_31)
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 1, 10] 32 7 n_0_1_10_32)
      (any_drop_split _ _ 33 11 c_0_1_10x9
      (c_0_1_10x10)))))))))))

theorem c_0_1_15x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 15])).drop 0).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_15x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 15])).drop 11).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_15x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 15])).drop 15).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_15x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 15])).drop 16).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_15x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 15])).drop 19).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_15x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 15])).drop 24).take 15).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_15x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 15])).drop 39).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_15 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 15]) = false :=
  node_of_kids (spec9) [0, 1, 15] 7
    (any_drop_split _ _ 0 11 c_0_1_15x0
      (any_drop_split _ _ 11 4 c_0_1_15x1
      (any_drop_split _ _ 15 1 c_0_1_15x2
      (any_drop_split _ _ 16 2 c_0_1_15x3
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 1, 15] 18 7 n_0_1_15_18)
      (any_drop_split _ _ 19 5 c_0_1_15x5
      (any_drop_split _ _ 24 15 c_0_1_15x6
      (c_0_1_15x7))))))))

theorem c_0_1_20x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 20])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_20x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 20])).drop 3).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_20x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 20])).drop 5).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_20x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 20])).drop 9).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_20x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 20])).drop 11).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_20x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 20])).drop 15).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_20x9 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 20])).drop 24).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_20 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 20]) = false :=
  node_of_kids (spec9) [0, 1, 20] 7
    (any_drop_split _ _ 0 2 c_0_1_20x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 20] 2 7 n_0_1_20_2)
      (any_drop_split _ _ 3 1 c_0_1_20x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 20] 4 7 n_0_1_20_4)
      (any_drop_split _ _ 5 4 c_0_1_20x4
      (any_drop_split _ _ 9 2 c_0_1_20x5
      (any_drop_split _ _ 11 4 c_0_1_20x6
      (any_drop_split _ _ 15 8 c_0_1_20x7
      (any_drop_split _ _ 23 1 (heavy_step (spec9) [0, 1, 20] 23 7 n_0_1_20_23)
      (c_0_1_20x9))))))))))

theorem c_0_2_10x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 5).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 8).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 12).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 14).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 19).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 25).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x15 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 33).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 38).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x17 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 41).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 47).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 49).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_10x22 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 10])).drop 51).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 10]) = false :=
  node_of_kids (spec9) [0, 2, 10] 7
    (any_drop_split _ _ 0 1 c_0_2_10x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 10] 1 7 n_0_2_10_1)
      (any_drop_split _ _ 2 2 c_0_2_10x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 10] 4 7 n_0_2_10_4)
      (any_drop_split _ _ 5 2 c_0_2_10x4
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 2, 10] 7 7 n_0_2_10_7)
      (any_drop_split _ _ 8 4 c_0_2_10x6
      (any_drop_split _ _ 12 1 c_0_2_10x7
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 2, 10] 13 7 n_0_2_10_13)
      (any_drop_split _ _ 14 4 c_0_2_10x9
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 2, 10] 18 7 n_0_2_10_18)
      (any_drop_split _ _ 19 5 c_0_2_10x11
      (any_drop_split _ _ 24 1 (heavy_step (spec9) [0, 2, 10] 24 7 n_0_2_10_24)
      (any_drop_split _ _ 25 7 c_0_2_10x13
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 2, 10] 32 7 n_0_2_10_32)
      (any_drop_split _ _ 33 5 c_0_2_10x15
      (any_drop_split _ _ 38 3 c_0_2_10x16
      (any_drop_split _ _ 41 6 c_0_2_10x17
      (any_drop_split _ _ 47 1 c_0_2_10x18
      (any_drop_split _ _ 48 1 (heavy_step (spec9) [0, 2, 10] 48 7 n_0_2_10_48)
      (any_drop_split _ _ 49 1 c_0_2_10x20
      (any_drop_split _ _ 50 1 (heavy_step (spec9) [0, 2, 10] 50 7 n_0_2_10_50)
      (c_0_2_10x22)))))))))))))))))))))))

theorem c_0_2_9x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 9])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_9x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 9])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_9x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 9])).drop 4).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_9x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 9])).drop 8).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_9x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 9])).drop 10).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_9x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 9])).drop 16).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_9x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 9])).drop 27).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_9 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 9]) = false :=
  node_of_kids (spec9) [0, 2, 9] 7
    (any_drop_split _ _ 0 2 c_0_2_9x0
      (any_drop_split _ _ 2 2 c_0_2_9x1
      (any_drop_split _ _ 4 4 c_0_2_9x2
      (any_drop_split _ _ 8 2 c_0_2_9x3
      (any_drop_split _ _ 10 5 c_0_2_9x4
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 2, 9] 15 7 n_0_2_9_15)
      (any_drop_split _ _ 16 11 c_0_2_9x6
      (c_0_2_9x7))))))))

theorem c_0_3_10x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 10])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_10x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 10])).drop 2).take 12).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_10x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 10])).drop 14).take 15).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_10x4 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 10])).drop 29).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_10 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 10]) = false :=
  node_of_kids (spec9) [0, 3, 10] 7
    (any_drop_split _ _ 0 1 c_0_3_10x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 10] 1 7 n_0_3_10_1)
      (any_drop_split _ _ 2 12 c_0_3_10x2
      (any_drop_split _ _ 14 15 c_0_3_10x3
      (c_0_3_10x4)))))

theorem c_0_3_13x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 2).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 8).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 14).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 16).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 20).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 22).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 25).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 27).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 33).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_13x15 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 13])).drop 38).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_13 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 13]) = false :=
  node_of_kids (spec9) [0, 3, 13] 7
    (any_drop_split _ _ 0 1 c_0_3_13x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 13] 1 7 n_0_3_13_1)
      (any_drop_split _ _ 2 5 c_0_3_13x2
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 3, 13] 7 7 n_0_3_13_7)
      (any_drop_split _ _ 8 6 c_0_3_13x4
      (any_drop_split _ _ 14 2 c_0_3_13x5
      (any_drop_split _ _ 16 3 c_0_3_13x6
      (any_drop_split _ _ 19 1 (heavy_step (spec9) [0, 3, 13] 19 7 n_0_3_13_19)
      (any_drop_split _ _ 20 1 c_0_3_13x8
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 3, 13] 21 7 n_0_3_13_21)
      (any_drop_split _ _ 22 3 c_0_3_13x10
      (any_drop_split _ _ 25 1 c_0_3_13x11
      (any_drop_split _ _ 26 1 (heavy_step (spec9) [0, 3, 13] 26 7 n_0_3_13_26)
      (any_drop_split _ _ 27 6 c_0_3_13x13
      (any_drop_split _ _ 33 5 c_0_3_13x14
      (c_0_3_13x15))))))))))))))))

theorem c_0_3_14x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 14])).drop 0).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_14x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 14])).drop 5).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_14x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 14])).drop 11).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_14x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 14])).drop 14).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_14x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 14])).drop 18).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_14x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 14])).drop 25).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_14 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 14]) = false :=
  node_of_kids (spec9) [0, 3, 14] 7
    (any_drop_split _ _ 0 5 c_0_3_14x0
      (any_drop_split _ _ 5 5 c_0_3_14x1
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 3, 14] 10 7 n_0_3_14_10)
      (any_drop_split _ _ 11 3 c_0_3_14x3
      (any_drop_split _ _ 14 4 c_0_3_14x4
      (any_drop_split _ _ 18 7 c_0_3_14x5
      (c_0_3_14x6)))))))

theorem c_0_3_8x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 8])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_8x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 8])).drop 3).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_8x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 8])).drop 9).take 21).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_8x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 8])).drop 30).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_8x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 8])).drop 32).take 14).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_8x9 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 8])).drop 46).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_8 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 8]) = false :=
  node_of_kids (spec9) [0, 3, 8] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 8] 0 7 n_0_3_8_0)
      (any_drop_split _ _ 1 1 c_0_3_8x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 8] 2 7 n_0_3_8_2)
      (any_drop_split _ _ 3 5 c_0_3_8x3
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 3, 8] 8 7 n_0_3_8_8)
      (any_drop_split _ _ 9 21 c_0_3_8x5
      (any_drop_split _ _ 30 1 c_0_3_8x6
      (any_drop_split _ _ 31 1 (heavy_step (spec9) [0, 3, 8] 31 7 n_0_3_8_31)
      (any_drop_split _ _ 32 14 c_0_3_8x8
      (c_0_3_8x9))))))))))

theorem c_0_4_1x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 1])).drop 1).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_1x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 1])).drop 6).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_1x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 1])).drop 10).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_1x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 1])).drop 15).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_1x5 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 1])).drop 23).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_1 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 1]) = false :=
  node_of_kids (spec9) [0, 4, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 4, 1] 0 7 n_0_4_1_0)
      (any_drop_split _ _ 1 5 c_0_4_1x1
      (any_drop_split _ _ 6 4 c_0_4_1x2
      (any_drop_split _ _ 10 5 c_0_4_1x3
      (any_drop_split _ _ 15 8 c_0_4_1x4
      (c_0_4_1x5))))))

end Cyclic

end NineGram

end Conway99
