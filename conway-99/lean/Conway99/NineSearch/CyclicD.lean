module

public import Conway99.NineSearch.CyclicB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem c_0_0_12_15_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 12, 15, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_12_15_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 12, 15, 0, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_12_15_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 12, 15, 0, 0]) = false :=
  node_of_kids (spec9) [0, 0, 12, 15, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_0_12_15_0_0x0
      (c_0_0_12_15_0_0x1))

theorem c_0_0_12_15_0_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 12, 15, 0, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_12_15_0_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 12, 15, 0, 3])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_12_15_0_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 12, 15, 0, 3]) = false :=
  node_of_kids (spec9) [0, 0, 12, 15, 0, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_12_15_0_3x0
      (c_0_0_12_15_0_3x1))

theorem c_0_0_12_4_2_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 12, 4, 2, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_12_4_2_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 12, 4, 2, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_12_4_2_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 12, 4, 2, 0]) = false :=
  node_of_kids (spec9) [0, 0, 12, 4, 2, 0] 4
    (any_drop_split _ _ 0 3 c_0_0_12_4_2_0x0
      (c_0_0_12_4_2_0x1))

theorem c_0_0_12_4_2_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 12, 4, 2, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_12_4_2_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 12, 4, 2, 3])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_12_4_2_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 12, 4, 2, 3]) = false :=
  node_of_kids (spec9) [0, 0, 12, 4, 2, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_12_4_2_3x0
      (c_0_0_12_4_2_3x1))

theorem c_0_1_18_17_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_18_17_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 0])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_18_17_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 0]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_1_18_17_0_0x0
      (c_0_1_18_17_0_0x1))

theorem c_0_1_18_17_0_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_18_17_0_1x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 1])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_18_17_0_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 1]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 0, 1] 4
    (any_drop_split _ _ 0 3 c_0_1_18_17_0_1x0
      (c_0_1_18_17_0_1x1))

theorem c_0_1_18_17_0_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_18_17_0_2x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 2])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_18_17_0_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 2]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 0, 2] 4
    (any_drop_split _ _ 0 3 c_0_1_18_17_0_2x0
      (c_0_1_18_17_0_2x1))

theorem c_0_1_18_17_0_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_18_17_0_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 3])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_18_17_0_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 3]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 0, 3] 4
    (any_drop_split _ _ 0 3 c_0_1_18_17_0_3x0
      (c_0_1_18_17_0_3x1))

theorem c_0_1_18_17_0_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_18_17_0_4x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 4])).drop 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_18_17_0_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 18, 17, 0, 4]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 0, 4] 4
    (any_drop_split _ _ 0 3 c_0_1_18_17_0_4x0
      (c_0_1_18_17_0_4x1))

theorem c_0_0_12_15_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 15, 0])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_15_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 15, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_15_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 15, 0]) = false :=
  node_of_kids (spec9) [0, 0, 12, 15, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 12, 15, 0] 0 5 n_0_0_12_15_0_0)
      (any_drop_split _ _ 1 2 c_0_0_12_15_0x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 12, 15, 0] 3 5 n_0_0_12_15_0_3)
      (c_0_0_12_15_0x3))))

theorem c_0_0_12_15_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 15, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_15_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 15, 1])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_15_1x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 15, 1])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_15_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 15, 1]) = false :=
  node_of_kids (spec9) [0, 0, 12, 15, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_12_15_1x0
      (any_drop_split _ _ 2 1 c_0_0_12_15_1x1
      (c_0_0_12_15_1x2)))

theorem c_0_0_12_15_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 15, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_15_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 15, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_15_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 15, 4]) = false :=
  node_of_kids (spec9) [0, 0, 12, 15, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_12_15_4x0
      (c_0_0_12_15_4x1))

theorem c_0_0_12_18_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 18, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_18_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 18, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_18_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 18, 0]) = false :=
  node_of_kids (spec9) [0, 0, 12, 18, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_12_18_0x0
      (c_0_0_12_18_0x1))

theorem c_0_0_12_18_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 18, 2])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_18_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 18, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_18_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 18, 2]) = false :=
  node_of_kids (spec9) [0, 0, 12, 18, 2] 5
    (any_drop_split _ _ 0 5 c_0_0_12_18_2x0
      (c_0_0_12_18_2x1))

theorem c_0_0_12_18_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 18, 6])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_18_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 18, 6])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_18_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 18, 6]) = false :=
  node_of_kids (spec9) [0, 0, 12, 18, 6] 5
    (any_drop_split _ _ 0 2 c_0_0_12_18_6x0
      (c_0_0_12_18_6x1))

theorem c_0_0_12_27_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 27, 0])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_27_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 27, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_27_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 27, 0]) = false :=
  node_of_kids (spec9) [0, 0, 12, 27, 0] 5
    (any_drop_split _ _ 0 5 c_0_0_12_27_0x0
      (c_0_0_12_27_0x1))

theorem c_0_0_12_27_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 27, 2])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_27_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 27, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_27_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 27, 2]) = false :=
  node_of_kids (spec9) [0, 0, 12, 27, 2] 5
    (any_drop_split _ _ 0 5 c_0_0_12_27_2x0
      (c_0_0_12_27_2x1))

theorem c_0_0_12_27_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 27, 6])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_27_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 27, 6])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_27_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 27, 6]) = false :=
  node_of_kids (spec9) [0, 0, 12, 27, 6] 5
    (any_drop_split _ _ 0 2 c_0_0_12_27_6x0
      (c_0_0_12_27_6x1))

theorem c_0_0_12_2_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 2, 0])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_2_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 2, 0])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_2_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 2, 0]) = false :=
  node_of_kids (spec9) [0, 0, 12, 2, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_12_2_0x0
      (c_0_0_12_2_0x1))

theorem c_0_0_12_48_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 48, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_48_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 48, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_48_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 48, 0]) = false :=
  node_of_kids (spec9) [0, 0, 12, 48, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_12_48_0x0
      (c_0_0_12_48_0x1))

theorem c_0_0_12_48_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 48, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_48_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 48, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_48_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 48, 2]) = false :=
  node_of_kids (spec9) [0, 0, 12, 48, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_12_48_2x0
      (c_0_0_12_48_2x1))

theorem c_0_0_12_48_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 48, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_48_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 48, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_48_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 48, 3]) = false :=
  node_of_kids (spec9) [0, 0, 12, 48, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_12_48_3x0
      (c_0_0_12_48_3x1))

theorem c_0_0_12_4_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 4, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_4_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 4, 0])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_4_0x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 4, 0])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_4_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 4, 0]) = false :=
  node_of_kids (spec9) [0, 0, 12, 4, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_12_4_0x0
      (any_drop_split _ _ 2 1 c_0_0_12_4_0x1
      (c_0_0_12_4_0x2)))

theorem c_0_0_12_4_2x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 4, 2])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_4_2x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 4, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_4_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 4, 2]) = false :=
  node_of_kids (spec9) [0, 0, 12, 4, 2] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 12, 4, 2] 0 5 n_0_0_12_4_2_0)
      (any_drop_split _ _ 1 2 c_0_0_12_4_2x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 12, 4, 2] 3 5 n_0_0_12_4_2_3)
      (c_0_0_12_4_2x3))))

theorem c_0_0_12_4_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 4, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_4_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 4, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_4_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 4, 4]) = false :=
  node_of_kids (spec9) [0, 0, 12, 4, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_12_4_4x0
      (c_0_0_12_4_4x1))

theorem c_0_0_12_7_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 7, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_7_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 7, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_7_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 7, 1]) = false :=
  node_of_kids (spec9) [0, 0, 12, 7, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_12_7_1x0
      (c_0_0_12_7_1x1))

theorem c_0_0_12_7_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 7, 2])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_7_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 7, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_7_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 7, 2]) = false :=
  node_of_kids (spec9) [0, 0, 12, 7, 2] 5
    (any_drop_split _ _ 0 5 c_0_0_12_7_2x0
      (c_0_0_12_7_2x1))

theorem c_0_0_12_7_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 7, 6])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_12_7_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 12, 7, 6])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_12_7_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 12, 7, 6]) = false :=
  node_of_kids (spec9) [0, 0, 12, 7, 6] 5
    (any_drop_split _ _ 0 4 c_0_0_12_7_6x0
      (c_0_0_12_7_6x1))

theorem c_0_0_17_0_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 17, 0, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_17_0_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 17, 0, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_17_0_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 17, 0, 1]) = false :=
  node_of_kids (spec9) [0, 0, 17, 0, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_17_0_1x0
      (c_0_0_17_0_1x1))

theorem t_0_1_18_17_0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_18_17_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 18, 17, 0]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 18, 17, 0] 0 5 n_0_1_18_17_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 18, 17, 0] 1 5 n_0_1_18_17_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 18, 17, 0] 2 5 n_0_1_18_17_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1, 18, 17, 0] 3 5 n_0_1_18_17_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 18, 17, 0] 4 5 n_0_1_18_17_0_4)
      (t_0_1_18_17_0))))))

theorem c_0_1_18_17_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_18_17_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_18_17_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 18, 17, 1]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 1] 5
    (any_drop_split _ _ 0 2 c_0_1_18_17_1x0
      (c_0_1_18_17_1x1))

theorem c_0_1_18_17_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_18_17_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_18_17_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 18, 17, 2]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 2] 5
    (any_drop_split _ _ 0 2 c_0_1_18_17_2x0
      (c_0_1_18_17_2x1))

theorem c_0_1_18_17_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_18_17_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_18_17_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 18, 17, 3]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 3] 5
    (any_drop_split _ _ 0 2 c_0_1_18_17_3x0
      (c_0_1_18_17_3x1))

theorem c_0_1_18_17_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_18_17_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_18_17_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 18, 17, 4]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 4] 5
    (any_drop_split _ _ 0 2 c_0_1_18_17_4x0
      (c_0_1_18_17_4x1))

theorem c_0_1_18_17_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_18_17_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 18, 17, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_18_17_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 18, 17, 5]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17, 5] 5
    (any_drop_split _ _ 0 2 c_0_1_18_17_5x0
      (c_0_1_18_17_5x1))

theorem c_0_2_5_31_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 31, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_5_31_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 31, 0])).drop 2).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_5_31_0x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 31, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_5_31_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 5, 31, 0]) = false :=
  node_of_kids (spec9) [0, 2, 5, 31, 0] 5
    (any_drop_split _ _ 0 2 c_0_2_5_31_0x0
      (any_drop_split _ _ 2 3 c_0_2_5_31_0x1
      (c_0_2_5_31_0x2)))

theorem c_0_2_5_31_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 31, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_5_31_5x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 31, 5])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_5_31_5x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 31, 5])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_5_31_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 5, 31, 5]) = false :=
  node_of_kids (spec9) [0, 2, 5, 31, 5] 5
    (any_drop_split _ _ 0 1 c_0_2_5_31_5x0
      (any_drop_split _ _ 1 2 c_0_2_5_31_5x1
      (c_0_2_5_31_5x2)))

theorem c_0_2_5_35_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 35, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_5_35_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 35, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_5_35_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 5, 35, 0]) = false :=
  node_of_kids (spec9) [0, 2, 5, 35, 0] 5
    (any_drop_split _ _ 0 2 c_0_2_5_35_0x0
      (c_0_2_5_35_0x1))

theorem c_0_2_5_5_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 5, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_5_5_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 5, 5, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_5_5_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 5, 5, 4]) = false :=
  node_of_kids (spec9) [0, 2, 5, 5, 4] 5
    (any_drop_split _ _ 0 2 c_0_2_5_5_4x0
      (c_0_2_5_5_4x1))

theorem c_0_3_5_1_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 5, 1, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_5_1_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 5, 1, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_5_1_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 5, 1, 0]) = false :=
  node_of_kids (spec9) [0, 3, 5, 1, 0] 5
    (any_drop_split _ _ 0 4 c_0_3_5_1_0x0
      (c_0_3_5_1_0x1))

theorem c_0_0_12_15x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 15])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_15x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 15])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 15]) = false :=
  node_of_kids (spec9) [0, 0, 12, 15] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 12, 15] 0 6 n_0_0_12_15_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 12, 15] 1 6 n_0_0_12_15_1)
      (any_drop_split _ _ 2 2 c_0_0_12_15x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 12, 15] 4 6 n_0_0_12_15_4)
      (c_0_0_12_15x4)))))

theorem c_0_0_12_18x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 18])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_18x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 18])).drop 3).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_18x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 18])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_18 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 18]) = false :=
  node_of_kids (spec9) [0, 0, 12, 18] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 12, 18] 0 6 n_0_0_12_18_0)
      (any_drop_split _ _ 1 1 c_0_0_12_18x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 12, 18] 2 6 n_0_0_12_18_2)
      (any_drop_split _ _ 3 3 c_0_0_12_18x3
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 12, 18] 6 6 n_0_0_12_18_6)
      (c_0_0_12_18x5))))))

theorem c_0_0_12_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 2])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_2x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 2])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 2]) = false :=
  node_of_kids (spec9) [0, 0, 12, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 12, 2] 0 6 n_0_0_12_2_0)
      (any_drop_split _ _ 1 2 c_0_0_12_2x1
      (c_0_0_12_2x2)))

theorem c_0_0_12_27x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 27])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_27x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 27])).drop 3).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_27x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 27])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_27 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 27]) = false :=
  node_of_kids (spec9) [0, 0, 12, 27] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 12, 27] 0 6 n_0_0_12_27_0)
      (any_drop_split _ _ 1 1 c_0_0_12_27x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 12, 27] 2 6 n_0_0_12_27_2)
      (any_drop_split _ _ 3 3 c_0_0_12_27x3
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 12, 27] 6 6 n_0_0_12_27_6)
      (c_0_0_12_27x5))))))

theorem c_0_0_12_31x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 31])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_31x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 31])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_31x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 31])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_31 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 31]) = false :=
  node_of_kids (spec9) [0, 0, 12, 31] 6
    (any_drop_split _ _ 0 1 c_0_0_12_31x0
      (any_drop_split _ _ 1 2 c_0_0_12_31x1
      (c_0_0_12_31x2)))

theorem c_0_0_12_4x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 4])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_4x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 4])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_4x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 4])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 4]) = false :=
  node_of_kids (spec9) [0, 0, 12, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 12, 4] 0 6 n_0_0_12_4_0)
      (any_drop_split _ _ 1 1 c_0_0_12_4x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 12, 4] 2 6 n_0_0_12_4_2)
      (any_drop_split _ _ 3 1 c_0_0_12_4x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 12, 4] 4 6 n_0_0_12_4_4)
      (c_0_0_12_4x5))))))

theorem c_0_0_12_48x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 48])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_48x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 48])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_48 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 48]) = false :=
  node_of_kids (spec9) [0, 0, 12, 48] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 12, 48] 0 6 n_0_0_12_48_0)
      (any_drop_split _ _ 1 1 c_0_0_12_48x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 12, 48] 2 6 n_0_0_12_48_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 12, 48] 3 6 n_0_0_12_48_3)
      (c_0_0_12_48x4)))))

theorem c_0_0_12_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 7])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_7x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 7])).drop 3).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_7x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 7])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 7]) = false :=
  node_of_kids (spec9) [0, 0, 12, 7] 6
    (any_drop_split _ _ 0 1 c_0_0_12_7x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 12, 7] 1 6 n_0_0_12_7_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 12, 7] 2 6 n_0_0_12_7_2)
      (any_drop_split _ _ 3 3 c_0_0_12_7x3
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 12, 7] 6 6 n_0_0_12_7_6)
      (c_0_0_12_7x5))))))

theorem c_0_0_12_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 9])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_9x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 9])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_12_9x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 12, 9])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_12_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 12, 9]) = false :=
  node_of_kids (spec9) [0, 0, 12, 9] 6
    (any_drop_split _ _ 0 2 c_0_0_12_9x0
      (any_drop_split _ _ 2 1 c_0_0_12_9x1
      (c_0_0_12_9x2)))

theorem c_0_0_17_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 0])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_17_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 0])).drop 2).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_17_0x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 0])).drop 5).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_17_0x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 0])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_17_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 17, 0]) = false :=
  node_of_kids (spec9) [0, 0, 17, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_17_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 17, 0] 1 6 n_0_0_17_0_1)
      (any_drop_split _ _ 2 3 c_0_0_17_0x2
      (any_drop_split _ _ 5 2 c_0_0_17_0x3
      (c_0_0_17_0x4)))))

theorem c_0_0_17_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 32])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_17_32x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 32])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_17_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 17, 32]) = false :=
  node_of_kids (spec9) [0, 0, 17, 32] 6
    (any_drop_split _ _ 0 4 c_0_0_17_32x0
      (c_0_0_17_32x1))

theorem c_0_0_17_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 6])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_17_6x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 6])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_17_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 17, 6]) = false :=
  node_of_kids (spec9) [0, 0, 17, 6] 6
    (any_drop_split _ _ 0 4 c_0_0_17_6x0
      (c_0_0_17_6x1))

theorem c_0_0_17_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 8])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_17_8x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 8])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_17_8x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 8])).drop 4).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_17_8x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 17, 8])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_17_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 17, 8]) = false :=
  node_of_kids (spec9) [0, 0, 17, 8] 6
    (any_drop_split _ _ 0 3 c_0_0_17_8x0
      (any_drop_split _ _ 3 1 c_0_0_17_8x1
      (any_drop_split _ _ 4 2 c_0_0_17_8x2
      (c_0_0_17_8x3))))

theorem t_0_1_18_17 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 17])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_18_17 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 18, 17]) = false :=
  node_of_kids (spec9) [0, 1, 18, 17] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 18, 17] 0 6 n_0_1_18_17_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 18, 17] 1 6 n_0_1_18_17_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 18, 17] 2 6 n_0_1_18_17_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1, 18, 17] 3 6 n_0_1_18_17_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 18, 17] 4 6 n_0_1_18_17_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 18, 17] 5 6 n_0_1_18_17_5)
      (t_0_1_18_17)))))))

theorem c_0_1_18_24x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 24])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_18_24x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 24])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_18_24 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 18, 24]) = false :=
  node_of_kids (spec9) [0, 1, 18, 24] 6
    (any_drop_split _ _ 0 2 c_0_1_18_24x0
      (c_0_1_18_24x1))

theorem c_0_1_18_25x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 25])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_18_25x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 25])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_18_25x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 25])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_18_25x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 25])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_18_25 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 18, 25]) = false :=
  node_of_kids (spec9) [0, 1, 18, 25] 6
    (any_drop_split _ _ 0 1 c_0_1_18_25x0
      (any_drop_split _ _ 1 2 c_0_1_18_25x1
      (any_drop_split _ _ 3 2 c_0_1_18_25x2
      (c_0_1_18_25x3))))

theorem c_0_1_18_37x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 37])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_18_37x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 37])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_18_37 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 18, 37]) = false :=
  node_of_kids (spec9) [0, 1, 18, 37] 6
    (any_drop_split _ _ 0 2 c_0_1_18_37x0
      (c_0_1_18_37x1))

theorem c_0_1_18_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 7])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_18_7x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 7])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_18_7x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 7])).drop 4).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_18_7x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 18, 7])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_18_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 18, 7]) = false :=
  node_of_kids (spec9) [0, 1, 18, 7] 6
    (any_drop_split _ _ 0 2 c_0_1_18_7x0
      (any_drop_split _ _ 2 2 c_0_1_18_7x1
      (any_drop_split _ _ 4 2 c_0_1_18_7x2
      (c_0_1_18_7x3))))

theorem c_0_1_5_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 5, 0])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_5_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 5, 0])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_5_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 5, 0]) = false :=
  node_of_kids (spec9) [0, 1, 5, 0] 6
    (any_drop_split _ _ 0 4 c_0_1_5_0x0
      (c_0_1_5_0x1))

theorem c_0_1_5_10x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 5, 10])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_5_10x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 5, 10])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_5_10 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 5, 10]) = false :=
  node_of_kids (spec9) [0, 1, 5, 10] 6
    (any_drop_split _ _ 0 3 c_0_1_5_10x0
      (c_0_1_5_10x1))

theorem c_0_1_5_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 5, 32])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_5_32x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 5, 32])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_5_32x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 5, 32])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_5_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 5, 32]) = false :=
  node_of_kids (spec9) [0, 1, 5, 32] 6
    (any_drop_split _ _ 0 1 c_0_1_5_32x0
      (any_drop_split _ _ 1 1 c_0_1_5_32x1
      (c_0_1_5_32x2)))

theorem c_0_1_7_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 7, 2])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_7_2x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 7, 2])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_7_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 7, 2]) = false :=
  node_of_kids (spec9) [0, 1, 7, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_7_2x0
      (c_0_1_7_2x1))

theorem c_0_1_7_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 7, 8])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_7_8x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 7, 8])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_7_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 7, 8]) = false :=
  node_of_kids (spec9) [0, 1, 7, 8] 6
    (any_drop_split _ _ 0 2 c_0_1_7_8x0
      (c_0_1_7_8x1))

theorem c_0_2_20_4x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 20, 4])).drop 0).take 18).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_20_4x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 20, 4])).drop 18).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_20_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 20, 4]) = false :=
  node_of_kids (spec9) [0, 2, 20, 4] 6
    (any_drop_split _ _ 0 18 c_0_2_20_4x0
      (c_0_2_20_4x1))

theorem c_0_2_4_11x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 4, 11])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_4_11x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 4, 11])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_4_11 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 4, 11]) = false :=
  node_of_kids (spec9) [0, 2, 4, 11] 6
    (any_drop_split _ _ 0 5 c_0_2_4_11x0
      (c_0_2_4_11x1))

theorem c_0_2_4_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 4, 7])).drop 0).take 10).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_4_7x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 4, 7])).drop 10).take 13).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_4_7x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 4, 7])).drop 23).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_4_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 4, 7]) = false :=
  node_of_kids (spec9) [0, 2, 4, 7] 6
    (any_drop_split _ _ 0 10 c_0_2_4_7x0
      (any_drop_split _ _ 10 13 c_0_2_4_7x1
      (c_0_2_4_7x2)))

theorem c_0_2_5_31x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 31])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_5_31x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 31])).drop 2).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_5_31x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 31])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_5_31 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 5, 31]) = false :=
  node_of_kids (spec9) [0, 2, 5, 31] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 5, 31] 0 6 n_0_2_5_31_0)
      (any_drop_split _ _ 1 1 c_0_2_5_31x1
      (any_drop_split _ _ 2 3 c_0_2_5_31x2
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2, 5, 31] 5 6 n_0_2_5_31_5)
      (c_0_2_5_31x4)))))

theorem c_0_2_5_35x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 35])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_5_35x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 35])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_5_35 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 5, 35]) = false :=
  node_of_kids (spec9) [0, 2, 5, 35] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 5, 35] 0 6 n_0_2_5_35_0)
      (any_drop_split _ _ 1 1 c_0_2_5_35x1
      (c_0_2_5_35x2)))

theorem c_0_2_5_5x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 5])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_5_5x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 5])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_5_5x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 5])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_5_5 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 5, 5]) = false :=
  node_of_kids (spec9) [0, 2, 5, 5] 6
    (any_drop_split _ _ 0 1 c_0_2_5_5x0
      (any_drop_split _ _ 1 3 c_0_2_5_5x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 5, 5] 4 6 n_0_2_5_5_4)
      (c_0_2_5_5x3))))

theorem c_0_2_5_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 9])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_5_9x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 5, 9])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_5_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 5, 9]) = false :=
  node_of_kids (spec9) [0, 2, 5, 9] 6
    (any_drop_split _ _ 0 5 c_0_2_5_9x0
      (c_0_2_5_9x1))

theorem c_0_3_1_4x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 1, 4])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_1_4x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 1, 4])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_1_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 1, 4]) = false :=
  node_of_kids (spec9) [0, 3, 1, 4] 6
    (any_drop_split _ _ 0 4 c_0_3_1_4x0
      (c_0_3_1_4x1))

theorem c_0_3_5_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 0])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 0])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 0]) = false :=
  node_of_kids (spec9) [0, 3, 5, 0] 6
    (any_drop_split _ _ 0 4 c_0_3_5_0x0
      (c_0_3_5_0x1))

theorem c_0_3_5_1x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 1])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_1x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 1])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_1x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 1])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 1]) = false :=
  node_of_kids (spec9) [0, 3, 5, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 5, 1] 0 6 n_0_3_5_1_0)
      (any_drop_split _ _ 1 3 c_0_3_5_1x1
      (any_drop_split _ _ 4 1 c_0_3_5_1x2
      (c_0_3_5_1x3))))

theorem c_0_3_5_16x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 16])).drop 0).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_16x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 16])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_16 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 16]) = false :=
  node_of_kids (spec9) [0, 3, 5, 16] 6
    (any_drop_split _ _ 0 6 c_0_3_5_16x0
      (c_0_3_5_16x1))

theorem c_0_3_5_18x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 18])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_18x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 18])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_18x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 18])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_18 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 18]) = false :=
  node_of_kids (spec9) [0, 3, 5, 18] 6
    (any_drop_split _ _ 0 3 c_0_3_5_18x0
      (any_drop_split _ _ 3 2 c_0_3_5_18x1
      (c_0_3_5_18x2)))

theorem c_0_3_5_24x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 24])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_24x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 24])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_24x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 24])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_24 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 24]) = false :=
  node_of_kids (spec9) [0, 3, 5, 24] 6
    (any_drop_split _ _ 0 3 c_0_3_5_24x0
      (any_drop_split _ _ 3 2 c_0_3_5_24x1
      (c_0_3_5_24x2)))

theorem c_0_3_5_3x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 3])).drop 0).take 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_3x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 3])).drop 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_3 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 3]) = false :=
  node_of_kids (spec9) [0, 3, 5, 3] 6
    (any_drop_split _ _ 0 8 c_0_3_5_3x0
      (c_0_3_5_3x1))

theorem c_0_3_5_35x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 35])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_35x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 35])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_35 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 35]) = false :=
  node_of_kids (spec9) [0, 3, 5, 35] 6
    (any_drop_split _ _ 0 3 c_0_3_5_35x0
      (c_0_3_5_35x1))

theorem c_0_3_5_4x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 4])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_4x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 4])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 4]) = false :=
  node_of_kids (spec9) [0, 3, 5, 4] 6
    (any_drop_split _ _ 0 5 c_0_3_5_4x0
      (c_0_3_5_4x1))

theorem c_0_3_5_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 6])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_6x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 6])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_5_6x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 5, 6])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_5_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 5, 6]) = false :=
  node_of_kids (spec9) [0, 3, 5, 6] 6
    (any_drop_split _ _ 0 3 c_0_3_5_6x0
      (any_drop_split _ _ 3 1 c_0_3_5_6x1
      (c_0_3_5_6x2)))

theorem c_0_4_0_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 0, 1])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_0_1x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 0, 1])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_0_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 0, 1]) = false :=
  node_of_kids (spec9) [0, 4, 0, 1] 6
    (any_drop_split _ _ 0 3 c_0_4_0_1x0
      (c_0_4_0_1x1))

theorem c_0_4_0_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 0, 6])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_0_6x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 0, 6])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_0_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 0, 6]) = false :=
  node_of_kids (spec9) [0, 4, 0, 6] 6
    (any_drop_split _ _ 0 4 c_0_4_0_6x0
      (c_0_4_0_6x1))

theorem c_0_0_12x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 3).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 5).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 8).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 10).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 14).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 16).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 19).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 25).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 28).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 32).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x19 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 38).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 45).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_12x22 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 12])).drop 49).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 12]) = false :=
  node_of_kids (spec9) [0, 0, 12] 7
    (any_drop_split _ _ 0 2 c_0_0_12x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 12] 2 7 n_0_0_12_2)
      (any_drop_split _ _ 3 1 c_0_0_12x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 12] 4 7 n_0_0_12_4)
      (any_drop_split _ _ 5 2 c_0_0_12x4
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 0, 12] 7 7 n_0_0_12_7)
      (any_drop_split _ _ 8 1 c_0_0_12x6
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 0, 12] 9 7 n_0_0_12_9)
      (any_drop_split _ _ 10 4 c_0_0_12x8
      (any_drop_split _ _ 14 1 c_0_0_12x9
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 0, 12] 15 7 n_0_0_12_15)
      (any_drop_split _ _ 16 2 c_0_0_12x11
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 0, 12] 18 7 n_0_0_12_18)
      (any_drop_split _ _ 19 6 c_0_0_12x13
      (any_drop_split _ _ 25 2 c_0_0_12x14
      (any_drop_split _ _ 27 1 (heavy_step (spec9) [0, 0, 12] 27 7 n_0_0_12_27)
      (any_drop_split _ _ 28 3 c_0_0_12x16
      (any_drop_split _ _ 31 1 (heavy_step (spec9) [0, 0, 12] 31 7 n_0_0_12_31)
      (any_drop_split _ _ 32 6 c_0_0_12x18
      (any_drop_split _ _ 38 7 c_0_0_12x19
      (any_drop_split _ _ 45 3 c_0_0_12x20
      (any_drop_split _ _ 48 1 (heavy_step (spec9) [0, 0, 12] 48 7 n_0_0_12_48)
      (c_0_0_12x22)))))))))))))))))))))))

theorem c_0_0_17x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 17])).drop 1).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_17x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 17])).drop 7).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_17x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 17])).drop 9).take 22).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_17x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 17])).drop 31).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_17x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 17])).drop 33).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_17 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 17]) = false :=
  node_of_kids (spec9) [0, 0, 17] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 17] 0 7 n_0_0_17_0)
      (any_drop_split _ _ 1 5 c_0_0_17x1
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 17] 6 7 n_0_0_17_6)
      (any_drop_split _ _ 7 1 c_0_0_17x3
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 0, 17] 8 7 n_0_0_17_8)
      (any_drop_split _ _ 9 22 c_0_0_17x5
      (any_drop_split _ _ 31 1 c_0_0_17x6
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 0, 17] 32 7 n_0_0_17_32)
      (c_0_0_17x8)))))))))

theorem c_0_1_13x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 13])).drop 0).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_13x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 13])).drop 3).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_13x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 13])).drop 11).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_13x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 13])).drop 17).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_13x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 13])).drop 19).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_13x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 13])).drop 30).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_13x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 13])).drop 39).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_13 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 13]) = false :=
  node_of_kids (spec9) [0, 1, 13] 7
    (any_drop_split _ _ 0 3 c_0_1_13x0
      (any_drop_split _ _ 3 8 c_0_1_13x1
      (any_drop_split _ _ 11 6 c_0_1_13x2
      (any_drop_split _ _ 17 2 c_0_1_13x3
      (any_drop_split _ _ 19 11 c_0_1_13x4
      (any_drop_split _ _ 30 9 c_0_1_13x5
      (c_0_1_13x6)))))))

theorem c_0_1_18x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 1).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 8).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 9).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 16).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 18).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 23).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 26).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 27).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 36).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_18x15 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 18])).drop 38).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_18 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 18]) = false :=
  node_of_kids (spec9) [0, 1, 18] 7
    (any_drop_split _ _ 0 1 c_0_1_18x0
      (any_drop_split _ _ 1 6 c_0_1_18x1
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 1, 18] 7 7 n_0_1_18_7)
      (any_drop_split _ _ 8 1 c_0_1_18x3
      (any_drop_split _ _ 9 7 c_0_1_18x4
      (any_drop_split _ _ 16 1 c_0_1_18x5
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 1, 18] 17 7 n_0_1_18_17)
      (any_drop_split _ _ 18 5 c_0_1_18x7
      (any_drop_split _ _ 23 1 c_0_1_18x8
      (any_drop_split _ _ 24 1 (heavy_step (spec9) [0, 1, 18] 24 7 n_0_1_18_24)
      (any_drop_split _ _ 25 1 (heavy_step (spec9) [0, 1, 18] 25 7 n_0_1_18_25)
      (any_drop_split _ _ 26 1 c_0_1_18x11
      (any_drop_split _ _ 27 9 c_0_1_18x12
      (any_drop_split _ _ 36 1 c_0_1_18x13
      (any_drop_split _ _ 37 1 (heavy_step (spec9) [0, 1, 18] 37 7 n_0_1_18_37)
      (c_0_1_18x15))))))))))))))))

theorem c_0_1_5x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 5])).drop 1).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 5])).drop 11).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 5])).drop 16).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_5x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 5])).drop 23).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_5x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 5])).drop 33).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_5x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 5])).drop 42).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_5x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 5])).drop 48).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_5x10 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 5])).drop 51).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 5]) = false :=
  node_of_kids (spec9) [0, 1, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 5] 0 7 n_0_1_5_0)
      (any_drop_split _ _ 1 9 c_0_1_5x1
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 1, 5] 10 7 n_0_1_5_10)
      (any_drop_split _ _ 11 5 c_0_1_5x3
      (any_drop_split _ _ 16 7 c_0_1_5x4
      (any_drop_split _ _ 23 9 c_0_1_5x5
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 1, 5] 32 7 n_0_1_5_32)
      (any_drop_split _ _ 33 9 c_0_1_5x7
      (any_drop_split _ _ 42 6 c_0_1_5x8
      (any_drop_split _ _ 48 3 c_0_1_5x9
      (c_0_1_5x10)))))))))))

theorem c_0_1_7x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 7])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 7])).drop 3).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_7x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 7])).drop 9).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_7x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 7])).drop 17).take 14).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_7x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 7])).drop 31).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_7x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 7])).drop 38).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_7x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 7])).drop 47).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_7x9 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 7])).drop 53).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 7]) = false :=
  node_of_kids (spec9) [0, 1, 7] 7
    (any_drop_split _ _ 0 2 c_0_1_7x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 7] 2 7 n_0_1_7_2)
      (any_drop_split _ _ 3 5 c_0_1_7x2
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 1, 7] 8 7 n_0_1_7_8)
      (any_drop_split _ _ 9 8 c_0_1_7x4
      (any_drop_split _ _ 17 14 c_0_1_7x5
      (any_drop_split _ _ 31 7 c_0_1_7x6
      (any_drop_split _ _ 38 9 c_0_1_7x7
      (any_drop_split _ _ 47 6 c_0_1_7x8
      (c_0_1_7x9))))))))))

theorem c_0_2_20x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 20])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_20x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 20])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_20x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 20])).drop 5).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_20x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 20])).drop 10).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_20x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 20])).drop 12).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_20x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 20])).drop 15).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_20x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 20])).drop 22).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_20 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 20]) = false :=
  node_of_kids (spec9) [0, 2, 20] 7
    (any_drop_split _ _ 0 2 c_0_2_20x0
      (any_drop_split _ _ 2 2 c_0_2_20x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 20] 4 7 n_0_2_20_4)
      (any_drop_split _ _ 5 5 c_0_2_20x3
      (any_drop_split _ _ 10 2 c_0_2_20x4
      (any_drop_split _ _ 12 3 c_0_2_20x5
      (any_drop_split _ _ 15 7 c_0_2_20x6
      (c_0_2_20x7))))))))

theorem c_0_2_4x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 4])).drop 0).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_4x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 4])).drop 3).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_4x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 4])).drop 8).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_4x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 4])).drop 12).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_4x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 4])).drop 19).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_4 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 4]) = false :=
  node_of_kids (spec9) [0, 2, 4] 7
    (any_drop_split _ _ 0 3 c_0_2_4x0
      (any_drop_split _ _ 3 4 c_0_2_4x1
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 2, 4] 7 7 n_0_2_4_7)
      (any_drop_split _ _ 8 3 c_0_2_4x3
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 2, 4] 11 7 n_0_2_4_11)
      (any_drop_split _ _ 12 7 c_0_2_4x5
      (c_0_2_4x6)))))))

theorem c_0_2_5x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 5])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 5])).drop 2).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 5])).drop 6).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_5x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 5])).drop 10).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_5x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 5])).drop 18).take 13).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_5x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 5])).drop 32).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_5x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 5])).drop 36).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_5x11 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 5])).drop 46).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 5]) = false :=
  node_of_kids (spec9) [0, 2, 5] 7
    (any_drop_split _ _ 0 2 c_0_2_5x0
      (any_drop_split _ _ 2 3 c_0_2_5x1
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2, 5] 5 7 n_0_2_5_5)
      (any_drop_split _ _ 6 3 c_0_2_5x3
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 2, 5] 9 7 n_0_2_5_9)
      (any_drop_split _ _ 10 8 c_0_2_5x5
      (any_drop_split _ _ 18 13 c_0_2_5x6
      (any_drop_split _ _ 31 1 (heavy_step (spec9) [0, 2, 5] 31 7 n_0_2_5_31)
      (any_drop_split _ _ 32 3 c_0_2_5x8
      (any_drop_split _ _ 35 1 (heavy_step (spec9) [0, 2, 5] 35 7 n_0_2_5_35)
      (any_drop_split _ _ 36 10 c_0_2_5x10
      (c_0_2_5x11))))))))))))

theorem c_0_3_1x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 1])).drop 0).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 1])).drop 3).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_1x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 1])).drop 5).take 12).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_1x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 1])).drop 17).take 17).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_1x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 1])).drop 34).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_1x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 1])).drop 36).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 1]) = false :=
  node_of_kids (spec9) [0, 3, 1] 7
    (any_drop_split _ _ 0 3 c_0_3_1x0
      (any_drop_split _ _ 3 1 c_0_3_1x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 3, 1] 4 7 n_0_3_1_4)
      (any_drop_split _ _ 5 12 c_0_3_1x3
      (any_drop_split _ _ 17 17 c_0_3_1x4
      (any_drop_split _ _ 34 2 c_0_3_1x5
      (c_0_3_1x6)))))))

theorem c_0_3_5x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 2).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 5).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 7).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 9).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 13).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 17).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 19).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x15 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 25).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 29).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x17 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 31).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x19 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 36).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 40).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x21 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 41).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_5x22 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 5])).drop 47).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 5]) = false :=
  node_of_kids (spec9) [0, 3, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 5] 0 7 n_0_3_5_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 5] 1 7 n_0_3_5_1)
      (any_drop_split _ _ 2 1 c_0_3_5x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 5] 3 7 n_0_3_5_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 3, 5] 4 7 n_0_3_5_4)
      (any_drop_split _ _ 5 1 c_0_3_5x5
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 3, 5] 6 7 n_0_3_5_6)
      (any_drop_split _ _ 7 2 c_0_3_5x7
      (any_drop_split _ _ 9 4 c_0_3_5x8
      (any_drop_split _ _ 13 3 c_0_3_5x9
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 3, 5] 16 7 n_0_3_5_16)
      (any_drop_split _ _ 17 1 c_0_3_5x11
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 3, 5] 18 7 n_0_3_5_18)
      (any_drop_split _ _ 19 5 c_0_3_5x13
      (any_drop_split _ _ 24 1 (heavy_step (spec9) [0, 3, 5] 24 7 n_0_3_5_24)
      (any_drop_split _ _ 25 4 c_0_3_5x15
      (any_drop_split _ _ 29 2 c_0_3_5x16
      (any_drop_split _ _ 31 4 c_0_3_5x17
      (any_drop_split _ _ 35 1 (heavy_step (spec9) [0, 3, 5] 35 7 n_0_3_5_35)
      (any_drop_split _ _ 36 4 c_0_3_5x19
      (any_drop_split _ _ 40 1 c_0_3_5x20
      (any_drop_split _ _ 41 6 c_0_3_5x21
      (c_0_3_5x22)))))))))))))))))))))))

theorem c_0_3_6x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 6])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 6])).drop 1).take 15).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_6x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 6])).drop 16).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_6x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 6])).drop 17).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_6x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 6])).drop 23).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_6x5 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 6])).drop 26).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 6]) = false :=
  node_of_kids (spec9) [0, 3, 6] 7
    (any_drop_split _ _ 0 1 c_0_3_6x0
      (any_drop_split _ _ 1 15 c_0_3_6x1
      (any_drop_split _ _ 16 1 c_0_3_6x2
      (any_drop_split _ _ 17 6 c_0_3_6x3
      (any_drop_split _ _ 23 3 c_0_3_6x4
      (c_0_3_6x5))))))

theorem c_0_4_0x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 0])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_0x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 0])).drop 2).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_0x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 0])).drop 5).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_0x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 0])).drop 7).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_0x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 0])).drop 9).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_0x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 0])).drop 13).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_0x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 0])).drop 17).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_0 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 0]) = false :=
  node_of_kids (spec9) [0, 4, 0] 7
    (any_drop_split _ _ 0 1 c_0_4_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 4, 0] 1 7 n_0_4_0_1)
      (any_drop_split _ _ 2 3 c_0_4_0x2
      (any_drop_split _ _ 5 1 c_0_4_0x3
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 4, 0] 6 7 n_0_4_0_6)
      (any_drop_split _ _ 7 2 c_0_4_0x5
      (any_drop_split _ _ 9 4 c_0_4_0x6
      (any_drop_split _ _ 13 4 c_0_4_0x7
      (c_0_4_0x8)))))))))

end Cyclic

end NineGram

end Conway99
