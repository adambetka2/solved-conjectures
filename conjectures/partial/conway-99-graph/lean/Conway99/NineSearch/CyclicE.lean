module

public import Conway99.NineSearch.CyclicC

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem c_0_2_2_15_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 2, 2, 15, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_2_2_15_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 2, 2, 15, 0, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_2_2_15_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 2, 2, 15, 0, 0]) = false :=
  node_of_kids (spec9) [0, 2, 2, 15, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_2_2_15_0_0x0
      (c_0_2_2_15_0_0x1))

theorem c_0_2_2_15_0_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 2, 2, 15, 0, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_2_2_15_0_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 2, 2, 15, 0, 3])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_2_2_15_0_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 2, 2, 15, 0, 3]) = false :=
  node_of_kids (spec9) [0, 2, 2, 15, 0, 3] 4
    (any_drop_split _ _ 0 3 c_0_2_2_15_0_3x0
      (c_0_2_2_15_0_3x1))

theorem c_0_2_2_1_2_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 2, 2, 1, 2, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_2_2_1_2_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 2, 2, 1, 2, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_2_2_1_2_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 2, 2, 1, 2, 0]) = false :=
  node_of_kids (spec9) [0, 2, 2, 1, 2, 0] 4
    (any_drop_split _ _ 0 3 c_0_2_2_1_2_0x0
      (c_0_2_2_1_2_0x1))

theorem c_0_2_2_1_2_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 2, 2, 1, 2, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_2_2_1_2_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 2, 2, 1, 2, 3])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_2_2_1_2_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 2, 2, 1, 2, 3]) = false :=
  node_of_kids (spec9) [0, 2, 2, 1, 2, 3] 4
    (any_drop_split _ _ 0 3 c_0_2_2_1_2_3x0
      (c_0_2_2_1_2_3x1))

theorem c_0_3_7_17_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_7_17_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_7_17_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 0]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_3_7_17_0_0x0
      (c_0_3_7_17_0_0x1))

theorem c_0_3_7_17_0_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_7_17_0_1x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 1])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_7_17_0_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 1]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 0, 1] 4
    (any_drop_split _ _ 0 3 c_0_3_7_17_0_1x0
      (c_0_3_7_17_0_1x1))

theorem c_0_3_7_17_0_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_7_17_0_2x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 2])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_7_17_0_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 2]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 0, 2] 4
    (any_drop_split _ _ 0 3 c_0_3_7_17_0_2x0
      (c_0_3_7_17_0_2x1))

theorem c_0_3_7_17_0_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_7_17_0_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 3])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_7_17_0_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 3]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 0, 3] 4
    (any_drop_split _ _ 0 3 c_0_3_7_17_0_3x0
      (c_0_3_7_17_0_3x1))

theorem c_0_3_7_17_0_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_3_7_17_0_4x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 4])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_3_7_17_0_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 3, 7, 17, 0, 4]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 0, 4] 4
    (any_drop_split _ _ 0 3 c_0_3_7_17_0_4x0
      (c_0_3_7_17_0_4x1))

theorem c_0_0_1_0_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 0, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_2x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 0, 2])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_2x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 0, 2])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 1, 0, 2]) = false :=
  node_of_kids (spec9) [0, 0, 1, 0, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_1_0_2x0
      (any_drop_split _ _ 2 1 c_0_0_1_0_2x1
      (c_0_0_1_0_2x2)))

theorem c_0_0_1_0_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 0, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 0, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 1, 0, 3]) = false :=
  node_of_kids (spec9) [0, 0, 1, 0, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_1_0_3x0
      (c_0_0_1_0_3x1))

theorem c_0_0_1_13_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 13, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_13_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 13, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_13_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 1, 13, 2]) = false :=
  node_of_kids (spec9) [0, 0, 1, 13, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_1_13_2x0
      (c_0_0_1_13_2x1))

theorem c_0_0_1_13_3x0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 13, 3])).drop 0).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_13_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 1, 13, 3]) = false :=
  node_of_kids (spec9) [0, 0, 1, 13, 3] 5
    (c_0_0_1_13_3x0)

theorem c_0_0_1_23_2x0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 1, 23, 2])).drop 0).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_23_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 1, 23, 2]) = false :=
  node_of_kids (spec9) [0, 0, 1, 23, 2] 5
    (c_0_0_1_23_2x0)

theorem c_0_1_2_29_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 29, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_2_29_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 29, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_2_29_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 2, 29, 1]) = false :=
  node_of_kids (spec9) [0, 1, 2, 29, 1] 5
    (any_drop_split _ _ 0 4 c_0_1_2_29_1x0
      (c_0_1_2_29_1x1))

theorem c_0_1_2_8_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 8, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_2_8_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 8, 1])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_2_8_1x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 8, 1])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_2_8_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 2, 8, 1]) = false :=
  node_of_kids (spec9) [0, 1, 2, 8, 1] 5
    (any_drop_split _ _ 0 2 c_0_1_2_8_1x0
      (any_drop_split _ _ 2 1 c_0_1_2_8_1x1
      (c_0_1_2_8_1x2)))

theorem c_0_1_2_8_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 8, 3])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_2_8_3x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 8, 3])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_2_8_3x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 8, 3])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_2_8_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 2, 8, 3]) = false :=
  node_of_kids (spec9) [0, 1, 2, 8, 3] 5
    (any_drop_split _ _ 0 1 c_0_1_2_8_3x0
      (any_drop_split _ _ 1 2 c_0_1_2_8_3x1
      (c_0_1_2_8_3x2)))

theorem c_0_1_2_9_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 9, 2])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_2_9_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 2, 9, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_2_9_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 2, 9, 2]) = false :=
  node_of_kids (spec9) [0, 1, 2, 9, 2] 5
    (any_drop_split _ _ 0 4 c_0_1_2_9_2x0
      (c_0_1_2_9_2x1))

theorem c_0_2_2_13_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 13, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_13_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 13, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_13_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 13, 1]) = false :=
  node_of_kids (spec9) [0, 2, 2, 13, 1] 5
    (any_drop_split _ _ 0 4 c_0_2_2_13_1x0
      (c_0_2_2_13_1x1))

theorem c_0_2_2_13_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 13, 2])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_13_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 13, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_13_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 13, 2]) = false :=
  node_of_kids (spec9) [0, 2, 2, 13, 2] 5
    (any_drop_split _ _ 0 5 c_0_2_2_13_2x0
      (c_0_2_2_13_2x1))

theorem c_0_2_2_13_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 13, 5])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_13_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 13, 5])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_13_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 13, 5]) = false :=
  node_of_kids (spec9) [0, 2, 2, 13, 5] 5
    (any_drop_split _ _ 0 3 c_0_2_2_13_5x0
      (c_0_2_2_13_5x1))

theorem c_0_2_2_15_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 15, 0])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_15_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 15, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_15_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 15, 0]) = false :=
  node_of_kids (spec9) [0, 2, 2, 15, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 2, 15, 0] 0 5 n_0_2_2_15_0_0)
      (any_drop_split _ _ 1 2 c_0_2_2_15_0x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 2, 2, 15, 0] 3 5 n_0_2_2_15_0_3)
      (c_0_2_2_15_0x3))))

theorem c_0_2_2_15_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 15, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_15_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 15, 1])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_15_1x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 15, 1])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_15_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 15, 1]) = false :=
  node_of_kids (spec9) [0, 2, 2, 15, 1] 5
    (any_drop_split _ _ 0 2 c_0_2_2_15_1x0
      (any_drop_split _ _ 2 1 c_0_2_2_15_1x1
      (c_0_2_2_15_1x2)))

theorem c_0_2_2_15_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 15, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_15_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 15, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_15_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 15, 4]) = false :=
  node_of_kids (spec9) [0, 2, 2, 15, 4] 5
    (any_drop_split _ _ 0 2 c_0_2_2_15_4x0
      (c_0_2_2_15_4x1))

theorem c_0_2_2_18_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 18, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_18_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 18, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_18_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 18, 1]) = false :=
  node_of_kids (spec9) [0, 2, 2, 18, 1] 5
    (any_drop_split _ _ 0 4 c_0_2_2_18_1x0
      (c_0_2_2_18_1x1))

theorem c_0_2_2_18_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 18, 2])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_18_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 18, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_18_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 18, 2]) = false :=
  node_of_kids (spec9) [0, 2, 2, 18, 2] 5
    (any_drop_split _ _ 0 5 c_0_2_2_18_2x0
      (c_0_2_2_18_2x1))

theorem c_0_2_2_18_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 18, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_18_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 18, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_18_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 18, 5]) = false :=
  node_of_kids (spec9) [0, 2, 2, 18, 5] 5
    (any_drop_split _ _ 0 2 c_0_2_2_18_5x0
      (c_0_2_2_18_5x1))

theorem c_0_2_2_1_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 1, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_1_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 1, 0])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_1_0x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 1, 0])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_1_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 1, 0]) = false :=
  node_of_kids (spec9) [0, 2, 2, 1, 0] 5
    (any_drop_split _ _ 0 2 c_0_2_2_1_0x0
      (any_drop_split _ _ 2 1 c_0_2_2_1_0x1
      (c_0_2_2_1_0x2)))

theorem c_0_2_2_1_2x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 1, 2])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_1_2x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 1, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_1_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 1, 2]) = false :=
  node_of_kids (spec9) [0, 2, 2, 1, 2] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 2, 1, 2] 0 5 n_0_2_2_1_2_0)
      (any_drop_split _ _ 1 2 c_0_2_2_1_2x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 2, 2, 1, 2] 3 5 n_0_2_2_1_2_3)
      (c_0_2_2_1_2x3))))

theorem c_0_2_2_1_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 1, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_1_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 1, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_1_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 1, 4]) = false :=
  node_of_kids (spec9) [0, 2, 2, 1, 4] 5
    (any_drop_split _ _ 0 2 c_0_2_2_1_4x0
      (c_0_2_2_1_4x1))

theorem c_0_2_2_27_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 27, 1])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_27_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 27, 1])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_27_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 27, 1]) = false :=
  node_of_kids (spec9) [0, 2, 2, 27, 1] 5
    (any_drop_split _ _ 0 5 c_0_2_2_27_1x0
      (c_0_2_2_27_1x1))

theorem c_0_2_2_27_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 27, 2])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_27_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 27, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_27_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 27, 2]) = false :=
  node_of_kids (spec9) [0, 2, 2, 27, 2] 5
    (any_drop_split _ _ 0 5 c_0_2_2_27_2x0
      (c_0_2_2_27_2x1))

theorem c_0_2_2_27_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 27, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_27_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 27, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_27_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 27, 5]) = false :=
  node_of_kids (spec9) [0, 2, 2, 27, 5] 5
    (any_drop_split _ _ 0 2 c_0_2_2_27_5x0
      (c_0_2_2_27_5x1))

theorem c_0_2_2_46_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 46, 1])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_46_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 46, 1])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_46_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 46, 1]) = false :=
  node_of_kids (spec9) [0, 2, 2, 46, 1] 5
    (any_drop_split _ _ 0 3 c_0_2_2_46_1x0
      (c_0_2_2_46_1x1))

theorem c_0_2_2_46_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 46, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_46_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 46, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_46_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 46, 2]) = false :=
  node_of_kids (spec9) [0, 2, 2, 46, 2] 5
    (any_drop_split _ _ 0 2 c_0_2_2_46_2x0
      (c_0_2_2_46_2x1))

theorem c_0_2_2_46_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 46, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_46_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 46, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_46_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 46, 3]) = false :=
  node_of_kids (spec9) [0, 2, 2, 46, 3] 5
    (any_drop_split _ _ 0 2 c_0_2_2_46_3x0
      (c_0_2_2_46_3x1))

theorem c_0_2_2_8_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 8, 0])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_2_8_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 2, 8, 0])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_2_8_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 2, 8, 0]) = false :=
  node_of_kids (spec9) [0, 2, 2, 8, 0] 5
    (any_drop_split _ _ 0 3 c_0_2_2_8_0x0
      (c_0_2_2_8_0x1))

theorem c_0_3_2_0_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 2, 0, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_2_0_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 2, 0, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_2_0_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 2, 0, 0]) = false :=
  node_of_kids (spec9) [0, 3, 2, 0, 0] 5
    (any_drop_split _ _ 0 4 c_0_3_2_0_0x0
      (c_0_3_2_0_0x1))

theorem t_0_3_7_17_0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_7_17_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 7, 17, 0]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 7, 17, 0] 0 5 n_0_3_7_17_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 7, 17, 0] 1 5 n_0_3_7_17_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 7, 17, 0] 2 5 n_0_3_7_17_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 7, 17, 0] 3 5 n_0_3_7_17_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 3, 7, 17, 0] 4 5 n_0_3_7_17_0_4)
      (t_0_3_7_17_0))))))

theorem c_0_3_7_17_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_7_17_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_7_17_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 7, 17, 1]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 1] 5
    (any_drop_split _ _ 0 2 c_0_3_7_17_1x0
      (c_0_3_7_17_1x1))

theorem c_0_3_7_17_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_7_17_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_7_17_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 7, 17, 2]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 2] 5
    (any_drop_split _ _ 0 2 c_0_3_7_17_2x0
      (c_0_3_7_17_2x1))

theorem c_0_3_7_17_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_7_17_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_7_17_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 7, 17, 3]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 3] 5
    (any_drop_split _ _ 0 2 c_0_3_7_17_3x0
      (c_0_3_7_17_3x1))

theorem c_0_3_7_17_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_7_17_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_7_17_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 7, 17, 4]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 4] 5
    (any_drop_split _ _ 0 2 c_0_3_7_17_4x0
      (c_0_3_7_17_4x1))

theorem c_0_3_7_17_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_7_17_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 7, 17, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_7_17_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 7, 17, 5]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17, 5] 5
    (any_drop_split _ _ 0 2 c_0_3_7_17_5x0
      (c_0_3_7_17_5x1))

theorem c_0_0_14_11x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 14, 11])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_14_11x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 14, 11])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_14_11 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 14, 11]) = false :=
  node_of_kids (spec9) [0, 0, 14, 11] 6
    (any_drop_split _ _ 0 5 c_0_0_14_11x0
      (c_0_0_14_11x1))

theorem c_0_0_14_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 14, 7])).drop 0).take 10).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_14_7x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 14, 7])).drop 10).take 14).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_14_7x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 14, 7])).drop 24).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_14_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 14, 7]) = false :=
  node_of_kids (spec9) [0, 0, 14, 7] 6
    (any_drop_split _ _ 0 10 c_0_0_14_7x0
      (any_drop_split _ _ 10 14 c_0_0_14_7x1
      (c_0_0_14_7x2)))

theorem c_0_0_1_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 0])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 0])).drop 4).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 0])).drop 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 1, 0]) = false :=
  node_of_kids (spec9) [0, 0, 1, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_1_0x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 1, 0] 2 6 n_0_0_1_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 1, 0] 3 6 n_0_0_1_0_3)
      (any_drop_split _ _ 4 4 c_0_0_1_0x3
      (c_0_0_1_0x4)))))

theorem c_0_0_1_13x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 13])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 13])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_13 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 1, 13]) = false :=
  node_of_kids (spec9) [0, 0, 1, 13] 6
    (any_drop_split _ _ 0 2 c_0_0_1_13x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 1, 13] 2 6 n_0_0_1_13_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 1, 13] 3 6 n_0_0_1_13_3)
      (c_0_0_1_13x3))))

theorem c_0_0_1_23x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 23])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_23x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 23])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_23 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 1, 23]) = false :=
  node_of_kids (spec9) [0, 0, 1, 23] 6
    (any_drop_split _ _ 0 2 c_0_0_1_23x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 1, 23] 2 6 n_0_0_1_23_2)
      (c_0_0_1_23x2)))

theorem c_0_0_1_38x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 38])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_38x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 1, 38])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_38 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 1, 38]) = false :=
  node_of_kids (spec9) [0, 0, 1, 38] 6
    (any_drop_split _ _ 0 3 c_0_0_1_38x0
      (c_0_0_1_38x1))

theorem c_0_0_4_5x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 4, 5])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 4, 5])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_5 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 4, 5]) = false :=
  node_of_kids (spec9) [0, 0, 4, 5] 6
    (any_drop_split _ _ 0 2 c_0_0_4_5x0
      (c_0_0_4_5x1))

theorem c_0_0_4_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 4, 7])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 4, 7])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 4, 7]) = false :=
  node_of_kids (spec9) [0, 0, 4, 7] 6
    (any_drop_split _ _ 0 2 c_0_0_4_7x0
      (c_0_0_4_7x1))

theorem c_0_1_19_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 19, 0])).drop 0).take 11).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_19_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 19, 0])).drop 11).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_19_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 19, 0]) = false :=
  node_of_kids (spec9) [0, 1, 19, 0] 6
    (any_drop_split _ _ 0 11 c_0_1_19_0x0
      (c_0_1_19_0x1))

theorem c_0_1_21_4x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 21, 4])).drop 0).take 19).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_21_4x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 21, 4])).drop 19).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_21_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 21, 4]) = false :=
  node_of_kids (spec9) [0, 1, 21, 4] 6
    (any_drop_split _ _ 0 19 c_0_1_21_4x0
      (c_0_1_21_4x1))

theorem c_0_1_2_29x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 29])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_29x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 29])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_29x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 29])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_29x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 29])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_2_29 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 2, 29]) = false :=
  node_of_kids (spec9) [0, 1, 2, 29] 6
    (any_drop_split _ _ 0 1 c_0_1_2_29x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 2, 29] 1 6 n_0_1_2_29_1)
      (any_drop_split _ _ 2 1 c_0_1_2_29x2
      (any_drop_split _ _ 3 2 c_0_1_2_29x3
      (c_0_1_2_29x4)))))

theorem c_0_1_2_30x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 30])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_30x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 30])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_2_30 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 2, 30]) = false :=
  node_of_kids (spec9) [0, 1, 2, 30] 6
    (any_drop_split _ _ 0 5 c_0_1_2_30x0
      (c_0_1_2_30x1))

theorem c_0_1_2_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 8])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_8x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 8])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_8x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 8])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_8x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 8])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_2_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 2, 8]) = false :=
  node_of_kids (spec9) [0, 1, 2, 8] 6
    (any_drop_split _ _ 0 1 c_0_1_2_8x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 2, 8] 1 6 n_0_1_2_8_1)
      (any_drop_split _ _ 2 1 c_0_1_2_8x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1, 2, 8] 3 6 n_0_1_2_8_3)
      (any_drop_split _ _ 4 1 c_0_1_2_8x4
      (c_0_1_2_8x5))))))

theorem c_0_1_2_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 9])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_9x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 9])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_2_9x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 2, 9])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_2_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 2, 9]) = false :=
  node_of_kids (spec9) [0, 1, 2, 9] 6
    (any_drop_split _ _ 0 2 c_0_1_2_9x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 2, 9] 2 6 n_0_1_2_9_2)
      (any_drop_split _ _ 3 2 c_0_1_2_9x2
      (c_0_1_2_9x3))))

theorem c_0_1_3_16x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 3, 16])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_3_16x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 3, 16])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_3_16 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 3, 16]) = false :=
  node_of_kids (spec9) [0, 1, 3, 16] 6
    (any_drop_split _ _ 0 2 c_0_1_3_16x0
      (c_0_1_3_16x1))

theorem c_0_1_9_13x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 13])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_9_13x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 13])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_9_13 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 9, 13]) = false :=
  node_of_kids (spec9) [0, 1, 9, 13] 6
    (any_drop_split _ _ 0 5 c_0_1_9_13x0
      (c_0_1_9_13x1))

theorem c_0_1_9_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 7])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_9_7x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 7])).drop 5).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_9_7x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 7])).drop 9).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_9_7x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 7])).drop 14).take 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_9_7x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 7])).drop 22).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_9_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 9, 7]) = false :=
  node_of_kids (spec9) [0, 1, 9, 7] 6
    (any_drop_split _ _ 0 5 c_0_1_9_7x0
      (any_drop_split _ _ 5 4 c_0_1_9_7x1
      (any_drop_split _ _ 9 5 c_0_1_9_7x2
      (any_drop_split _ _ 14 8 c_0_1_9_7x3
      (c_0_1_9_7x4)))))

theorem c_0_1_9_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 9])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_9_9x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 9, 9])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_9_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 9, 9]) = false :=
  node_of_kids (spec9) [0, 1, 9, 9] 6
    (any_drop_split _ _ 0 5 c_0_1_9_9x0
      (c_0_1_9_9x1))

theorem c_0_2_17_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 17, 7])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_17_7x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 17, 7])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_17_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 17, 7]) = false :=
  node_of_kids (spec9) [0, 2, 17, 7] 6
    (any_drop_split _ _ 0 4 c_0_2_17_7x0
      (c_0_2_17_7x1))

theorem c_0_2_2_1x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 1])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_1x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 1])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_1x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 1])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 1]) = false :=
  node_of_kids (spec9) [0, 2, 2, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 2, 1] 0 6 n_0_2_2_1_0)
      (any_drop_split _ _ 1 1 c_0_2_2_1x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 2, 1] 2 6 n_0_2_2_1_2)
      (any_drop_split _ _ 3 1 c_0_2_2_1x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 2, 1] 4 6 n_0_2_2_1_4)
      (c_0_2_2_1x5))))))

theorem c_0_2_2_13x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 13])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_13x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 13])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_13x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 13])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_13 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 13]) = false :=
  node_of_kids (spec9) [0, 2, 2, 13] 6
    (any_drop_split _ _ 0 1 c_0_2_2_13x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 2, 13] 1 6 n_0_2_2_13_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 2, 13] 2 6 n_0_2_2_13_2)
      (any_drop_split _ _ 3 2 c_0_2_2_13x3
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2, 2, 13] 5 6 n_0_2_2_13_5)
      (c_0_2_2_13x5))))))

theorem c_0_2_2_15x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 15])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_15x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 15])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 15]) = false :=
  node_of_kids (spec9) [0, 2, 2, 15] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 2, 15] 0 6 n_0_2_2_15_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 2, 15] 1 6 n_0_2_2_15_1)
      (any_drop_split _ _ 2 2 c_0_2_2_15x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 2, 15] 4 6 n_0_2_2_15_4)
      (c_0_2_2_15x4)))))

theorem c_0_2_2_18x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 18])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_18x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 18])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_18x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 18])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_18 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 18]) = false :=
  node_of_kids (spec9) [0, 2, 2, 18] 6
    (any_drop_split _ _ 0 1 c_0_2_2_18x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 2, 18] 1 6 n_0_2_2_18_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 2, 18] 2 6 n_0_2_2_18_2)
      (any_drop_split _ _ 3 2 c_0_2_2_18x3
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2, 2, 18] 5 6 n_0_2_2_18_5)
      (c_0_2_2_18x5))))))

theorem c_0_2_2_27x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 27])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_27x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 27])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_27x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 27])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_27 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 27]) = false :=
  node_of_kids (spec9) [0, 2, 2, 27] 6
    (any_drop_split _ _ 0 1 c_0_2_2_27x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 2, 27] 1 6 n_0_2_2_27_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 2, 27] 2 6 n_0_2_2_27_2)
      (any_drop_split _ _ 3 2 c_0_2_2_27x3
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2, 2, 27] 5 6 n_0_2_2_27_5)
      (c_0_2_2_27x5))))))

theorem c_0_2_2_34x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 34])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_34x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 34])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_34x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 34])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_34 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 34]) = false :=
  node_of_kids (spec9) [0, 2, 2, 34] 6
    (any_drop_split _ _ 0 1 c_0_2_2_34x0
      (any_drop_split _ _ 1 2 c_0_2_2_34x1
      (c_0_2_2_34x2)))

theorem c_0_2_2_46x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 46])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_46x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 46])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_46 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 46]) = false :=
  node_of_kids (spec9) [0, 2, 2, 46] 6
    (any_drop_split _ _ 0 1 c_0_2_2_46x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 2, 46] 1 6 n_0_2_2_46_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 2, 46] 2 6 n_0_2_2_46_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 2, 2, 46] 3 6 n_0_2_2_46_3)
      (c_0_2_2_46x4)))))

theorem c_0_2_2_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 6])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_6x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 6])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_6x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 6])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 6]) = false :=
  node_of_kids (spec9) [0, 2, 2, 6] 6
    (any_drop_split _ _ 0 2 c_0_2_2_6x0
      (any_drop_split _ _ 2 1 c_0_2_2_6x1
      (c_0_2_2_6x2)))

theorem c_0_2_2_8x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 8])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_2_8x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 2, 8])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_2_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 2, 8]) = false :=
  node_of_kids (spec9) [0, 2, 2, 8] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 2, 8] 0 6 n_0_2_2_8_0)
      (any_drop_split _ _ 1 2 c_0_2_2_8x1
      (c_0_2_2_8x2)))

theorem c_0_3_11_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 11, 2])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_11_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 11, 2])).drop 3).take 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_11_2x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 11, 2])).drop 10).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_11_2x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 11, 2])).drop 14).take 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_11_2x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 11, 2])).drop 22).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_11_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 11, 2]) = false :=
  node_of_kids (spec9) [0, 3, 11, 2] 6
    (any_drop_split _ _ 0 3 c_0_3_11_2x0
      (any_drop_split _ _ 3 7 c_0_3_11_2x1
      (any_drop_split _ _ 10 4 c_0_3_11_2x2
      (any_drop_split _ _ 14 8 c_0_3_11_2x3
      (c_0_3_11_2x4)))))

theorem c_0_3_2_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 0])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_2_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 0])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_2_0x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 0])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_2_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 2, 0]) = false :=
  node_of_kids (spec9) [0, 3, 2, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 2, 0] 0 6 n_0_3_2_0_0)
      (any_drop_split _ _ 1 3 c_0_3_2_0x1
      (any_drop_split _ _ 4 1 c_0_3_2_0x2
      (c_0_3_2_0x3))))

theorem c_0_3_2_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 2])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_2_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 2])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_2_2x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 2])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_2_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 2, 2]) = false :=
  node_of_kids (spec9) [0, 3, 2, 2] 6
    (any_drop_split _ _ 0 3 c_0_3_2_2x0
      (any_drop_split _ _ 3 1 c_0_3_2_2x1
      (c_0_3_2_2x2)))

theorem c_0_3_2_30x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 30])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_2_30x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 30])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_2_30 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 2, 30]) = false :=
  node_of_kids (spec9) [0, 3, 2, 30] 6
    (any_drop_split _ _ 0 4 c_0_3_2_30x0
      (c_0_3_2_30x1))

theorem c_0_3_2_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 8])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_2_8x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 2, 8])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_2_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 2, 8]) = false :=
  node_of_kids (spec9) [0, 3, 2, 8] 6
    (any_drop_split _ _ 0 4 c_0_3_2_8x0
      (c_0_3_2_8x1))

theorem c_0_3_7_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 1])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_7_1x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 1])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_7_1x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 1])).drop 4).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_7_1x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 1])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_7_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 7, 1]) = false :=
  node_of_kids (spec9) [0, 3, 7, 1] 6
    (any_drop_split _ _ 0 2 c_0_3_7_1x0
      (any_drop_split _ _ 2 2 c_0_3_7_1x1
      (any_drop_split _ _ 4 2 c_0_3_7_1x2
      (c_0_3_7_1x3))))

theorem t_0_3_7_17 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 17])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_7_17 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 7, 17]) = false :=
  node_of_kids (spec9) [0, 3, 7, 17] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 7, 17] 0 6 n_0_3_7_17_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 7, 17] 1 6 n_0_3_7_17_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 7, 17] 2 6 n_0_3_7_17_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 7, 17] 3 6 n_0_3_7_17_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 3, 7, 17] 4 6 n_0_3_7_17_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 3, 7, 17] 5 6 n_0_3_7_17_5)
      (t_0_3_7_17)))))))

theorem c_0_3_7_19x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 19])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_7_19x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 19])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_7_19 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 7, 19]) = false :=
  node_of_kids (spec9) [0, 3, 7, 19] 6
    (any_drop_split _ _ 0 2 c_0_3_7_19x0
      (c_0_3_7_19x1))

theorem c_0_3_7_25x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 25])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_7_25x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 25])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_7_25x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 25])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_7_25x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 25])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_7_25 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 7, 25]) = false :=
  node_of_kids (spec9) [0, 3, 7, 25] 6
    (any_drop_split _ _ 0 1 c_0_3_7_25x0
      (any_drop_split _ _ 1 2 c_0_3_7_25x1
      (any_drop_split _ _ 3 2 c_0_3_7_25x2
      (c_0_3_7_25x3))))

theorem c_0_3_7_38x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 38])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_7_38x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 7, 38])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_7_38 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 7, 38]) = false :=
  node_of_kids (spec9) [0, 3, 7, 38] 6
    (any_drop_split _ _ 0 2 c_0_3_7_38x0
      (c_0_3_7_38x1))

theorem c_0_0_1x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 1).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 5).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 8).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 11).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 14).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 19).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 21).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 24).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 33).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 39).take 15).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_1x14 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 1])).drop 54).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 1]) = false :=
  node_of_kids (spec9) [0, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 1] 0 7 n_0_0_1_0)
      (any_drop_split _ _ 1 4 c_0_0_1x1
      (any_drop_split _ _ 5 3 c_0_0_1x2
      (any_drop_split _ _ 8 3 c_0_0_1x3
      (any_drop_split _ _ 11 2 c_0_0_1x4
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 0, 1] 13 7 n_0_0_1_13)
      (any_drop_split _ _ 14 5 c_0_0_1x6
      (any_drop_split _ _ 19 2 c_0_0_1x7
      (any_drop_split _ _ 21 2 c_0_0_1x8
      (any_drop_split _ _ 23 1 (heavy_step (spec9) [0, 0, 1] 23 7 n_0_0_1_23)
      (any_drop_split _ _ 24 9 c_0_0_1x10
      (any_drop_split _ _ 33 5 c_0_0_1x11
      (any_drop_split _ _ 38 1 (heavy_step (spec9) [0, 0, 1] 38 7 n_0_0_1_38)
      (any_drop_split _ _ 39 15 c_0_0_1x13
      (c_0_0_1x14)))))))))))))))

theorem c_0_0_14x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 14])).drop 0).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_14x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 14])).drop 3).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_14x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 14])).drop 8).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_14x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 14])).drop 12).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_14x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 14])).drop 19).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_14 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 14]) = false :=
  node_of_kids (spec9) [0, 0, 14] 7
    (any_drop_split _ _ 0 3 c_0_0_14x0
      (any_drop_split _ _ 3 4 c_0_0_14x1
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 0, 14] 7 7 n_0_0_14_7)
      (any_drop_split _ _ 8 3 c_0_0_14x3
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 0, 14] 11 7 n_0_0_14_11)
      (any_drop_split _ _ 12 7 c_0_0_14x5
      (c_0_0_14x6)))))))

theorem c_0_0_4x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 4])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 4])).drop 2).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_4x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 4])).drop 3).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_4x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 4])).drop 4).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_4x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 4])).drop 6).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_4x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 4])).drop 8).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_4x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 4])).drop 11).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_4x9 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 4])).drop 14).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 4]) = false :=
  node_of_kids (spec9) [0, 0, 4] 7
    (any_drop_split _ _ 0 2 c_0_0_4x0
      (any_drop_split _ _ 2 1 c_0_0_4x1
      (any_drop_split _ _ 3 1 c_0_0_4x2
      (any_drop_split _ _ 4 1 c_0_0_4x3
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 4] 5 7 n_0_0_4_5)
      (any_drop_split _ _ 6 1 c_0_0_4x5
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 0, 4] 7 7 n_0_0_4_7)
      (any_drop_split _ _ 8 3 c_0_0_4x7
      (any_drop_split _ _ 11 3 c_0_0_4x8
      (c_0_0_4x9))))))))))

theorem c_0_1_19x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 19])).drop 1).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_19x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 19])).drop 3).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_19x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 19])).drop 8).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_19x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 19])).drop 13).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_19x5 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 19])).drop 20).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_19 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 19]) = false :=
  node_of_kids (spec9) [0, 1, 19] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 19] 0 7 n_0_1_19_0)
      (any_drop_split _ _ 1 2 c_0_1_19x1
      (any_drop_split _ _ 3 5 c_0_1_19x2
      (any_drop_split _ _ 8 5 c_0_1_19x3
      (any_drop_split _ _ 13 7 c_0_1_19x4
      (c_0_1_19x5))))))

theorem c_0_1_2x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 2])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 2])).drop 2).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_2x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 2])).drop 10).take 15).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_2x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 2])).drop 25).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_2x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 2])).drop 28).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_2x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 2])).drop 31).take 15).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_2x10 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 2])).drop 46).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 2]) = false :=
  node_of_kids (spec9) [0, 1, 2] 7
    (any_drop_split _ _ 0 2 c_0_1_2x0
      (any_drop_split _ _ 2 6 c_0_1_2x1
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 1, 2] 8 7 n_0_1_2_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 1, 2] 9 7 n_0_1_2_9)
      (any_drop_split _ _ 10 15 c_0_1_2x4
      (any_drop_split _ _ 25 3 c_0_1_2x5
      (any_drop_split _ _ 28 1 c_0_1_2x6
      (any_drop_split _ _ 29 1 (heavy_step (spec9) [0, 1, 2] 29 7 n_0_1_2_29)
      (any_drop_split _ _ 30 1 (heavy_step (spec9) [0, 1, 2] 30 7 n_0_1_2_30)
      (any_drop_split _ _ 31 15 c_0_1_2x9
      (c_0_1_2x10)))))))))))

theorem c_0_1_21x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 21])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_21x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 21])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_21x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 21])).drop 5).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_21x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 21])).drop 11).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_21x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 21])).drop 13).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_21x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 21])).drop 20).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_21x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 21])).drop 22).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_21 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 21]) = false :=
  node_of_kids (spec9) [0, 1, 21] 7
    (any_drop_split _ _ 0 2 c_0_1_21x0
      (any_drop_split _ _ 2 2 c_0_1_21x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 21] 4 7 n_0_1_21_4)
      (any_drop_split _ _ 5 6 c_0_1_21x3
      (any_drop_split _ _ 11 2 c_0_1_21x4
      (any_drop_split _ _ 13 7 c_0_1_21x5
      (any_drop_split _ _ 20 2 c_0_1_21x6
      (c_0_1_21x7))))))))

theorem c_0_1_3x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 3])).drop 0).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 3])).drop 4).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_3x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 3])).drop 5).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_3x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 3])).drop 13).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_3x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 3])).drop 17).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_3x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 3])).drop 23).take 14).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_3x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 3])).drop 37).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 3]) = false :=
  node_of_kids (spec9) [0, 1, 3] 7
    (any_drop_split _ _ 0 4 c_0_1_3x0
      (any_drop_split _ _ 4 1 c_0_1_3x1
      (any_drop_split _ _ 5 8 c_0_1_3x2
      (any_drop_split _ _ 13 3 c_0_1_3x3
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 1, 3] 16 7 n_0_1_3_16)
      (any_drop_split _ _ 17 6 c_0_1_3x5
      (any_drop_split _ _ 23 14 c_0_1_3x6
      (c_0_1_3x7))))))))

theorem c_0_1_9x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 9])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 9])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_9x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 9])).drop 4).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_9x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 9])).drop 8).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_9x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 9])).drop 10).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_9x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 9])).drop 14).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_9x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 9])).drop 17).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_9x10 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 9])).drop 28).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 9]) = false :=
  node_of_kids (spec9) [0, 1, 9] 7
    (any_drop_split _ _ 0 2 c_0_1_9x0
      (any_drop_split _ _ 2 2 c_0_1_9x1
      (any_drop_split _ _ 4 3 c_0_1_9x2
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 1, 9] 7 7 n_0_1_9_7)
      (any_drop_split _ _ 8 1 c_0_1_9x4
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 1, 9] 9 7 n_0_1_9_9)
      (any_drop_split _ _ 10 3 c_0_1_9x6
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 1, 9] 13 7 n_0_1_9_13)
      (any_drop_split _ _ 14 3 c_0_1_9x8
      (any_drop_split _ _ 17 11 c_0_1_9x9
      (c_0_1_9x10)))))))))))

theorem c_0_2_17x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 17])).drop 0).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_17x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 17])).drop 8).take 17).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_17x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 17])).drop 25).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_17x4 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 17])).drop 34).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_17 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 17]) = false :=
  node_of_kids (spec9) [0, 2, 17] 7
    (any_drop_split _ _ 0 7 c_0_2_17x0
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 2, 17] 7 7 n_0_2_17_7)
      (any_drop_split _ _ 8 17 c_0_2_17x2
      (any_drop_split _ _ 25 9 c_0_2_17x3
      (c_0_2_17x4)))))

theorem c_0_2_2x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 2).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 7).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 9).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 12).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 14).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 16).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 19).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 23).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 28).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 35).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x19 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 43).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x21 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 47).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_2x22 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 2])).drop 55).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 2]) = false :=
  node_of_kids (spec9) [0, 2, 2] 7
    (any_drop_split _ _ 0 1 c_0_2_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 2] 1 7 n_0_2_2_1)
      (any_drop_split _ _ 2 4 c_0_2_2x2
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 2, 2] 6 7 n_0_2_2_6)
      (any_drop_split _ _ 7 1 c_0_2_2x4
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 2, 2] 8 7 n_0_2_2_8)
      (any_drop_split _ _ 9 3 c_0_2_2x6
      (any_drop_split _ _ 12 1 c_0_2_2x7
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 2, 2] 13 7 n_0_2_2_13)
      (any_drop_split _ _ 14 1 c_0_2_2x9
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 2, 2] 15 7 n_0_2_2_15)
      (any_drop_split _ _ 16 2 c_0_2_2x11
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 2, 2] 18 7 n_0_2_2_18)
      (any_drop_split _ _ 19 4 c_0_2_2x13
      (any_drop_split _ _ 23 4 c_0_2_2x14
      (any_drop_split _ _ 27 1 (heavy_step (spec9) [0, 2, 2] 27 7 n_0_2_2_27)
      (any_drop_split _ _ 28 6 c_0_2_2x16
      (any_drop_split _ _ 34 1 (heavy_step (spec9) [0, 2, 2] 34 7 n_0_2_2_34)
      (any_drop_split _ _ 35 8 c_0_2_2x18
      (any_drop_split _ _ 43 3 c_0_2_2x19
      (any_drop_split _ _ 46 1 (heavy_step (spec9) [0, 2, 2] 46 7 n_0_2_2_46)
      (any_drop_split _ _ 47 8 c_0_2_2x21
      (c_0_2_2x22)))))))))))))))))))))))

theorem c_0_3_11x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 11])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_11x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 11])).drop 3).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_11x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 11])).drop 7).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_11x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 11])).drop 14).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_11x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 11])).drop 20).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_11x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 11])).drop 25).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_11 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 11]) = false :=
  node_of_kids (spec9) [0, 3, 11] 7
    (any_drop_split _ _ 0 2 c_0_3_11x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 11] 2 7 n_0_3_11_2)
      (any_drop_split _ _ 3 4 c_0_3_11x2
      (any_drop_split _ _ 7 7 c_0_3_11x3
      (any_drop_split _ _ 14 6 c_0_3_11x4
      (any_drop_split _ _ 20 5 c_0_3_11x5
      (c_0_3_11x6)))))))

theorem c_0_3_2x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 2])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_2x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 2])).drop 3).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_2x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 2])).drop 9).take 21).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_2x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 2])).drop 31).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_2x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 2])).drop 40).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 2]) = false :=
  node_of_kids (spec9) [0, 3, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 2] 0 7 n_0_3_2_0)
      (any_drop_split _ _ 1 1 c_0_3_2x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 2] 2 7 n_0_3_2_2)
      (any_drop_split _ _ 3 5 c_0_3_2x3
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 3, 2] 8 7 n_0_3_2_8)
      (any_drop_split _ _ 9 21 c_0_3_2x5
      (any_drop_split _ _ 30 1 (heavy_step (spec9) [0, 3, 2] 30 7 n_0_3_2_30)
      (any_drop_split _ _ 31 9 c_0_3_2x7
      (c_0_3_2x8)))))))))

theorem c_0_3_7x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 4).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 7).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 13).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 18).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 20).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 26).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 31).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_7x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 35).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem t_0_3_7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 7])).drop 39).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_7 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 7]) = false :=
  node_of_kids (spec9) [0, 3, 7] 7
    (any_drop_split _ _ 0 1 c_0_3_7x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 7] 1 7 n_0_3_7_1)
      (any_drop_split _ _ 2 2 c_0_3_7x2
      (any_drop_split _ _ 4 3 c_0_3_7x3
      (any_drop_split _ _ 7 6 c_0_3_7x4
      (any_drop_split _ _ 13 4 c_0_3_7x5
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 3, 7] 17 7 n_0_3_7_17)
      (any_drop_split _ _ 18 1 c_0_3_7x7
      (any_drop_split _ _ 19 1 (heavy_step (spec9) [0, 3, 7] 19 7 n_0_3_7_19)
      (any_drop_split _ _ 20 5 c_0_3_7x9
      (any_drop_split _ _ 25 1 (heavy_step (spec9) [0, 3, 7] 25 7 n_0_3_7_25)
      (any_drop_split _ _ 26 5 c_0_3_7x11
      (any_drop_split _ _ 31 4 c_0_3_7x12
      (any_drop_split _ _ 35 3 c_0_3_7x13
      (any_drop_split _ _ 38 1 (heavy_step (spec9) [0, 3, 7] 38 7 n_0_3_7_38)
      (t_0_3_7))))))))))))))))

end Cyclic

end NineGram

end Conway99
