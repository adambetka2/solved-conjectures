module

public import Conway99.NineSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem c_0_0_0_17_1_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_1_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_1_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_1_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 1, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_1_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_17_1_1x1
      (c_0_0_0_17_1_1x2)))

theorem c_0_0_0_17_1_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_1_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_1_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_1_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 1, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_1_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_17_1_3x1
      (c_0_0_0_17_1_3x2)))

theorem c_0_0_0_17_1_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_1_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 4])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_1_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_1_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 1, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_1_4x0
      (any_drop_split _ _ 3 1 c_0_0_0_17_1_4x1
      (c_0_0_0_17_1_4x2)))

theorem c_0_0_0_17_1_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_1_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 5])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_1_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 5])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_1_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 1, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 1, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_1_5x0
      (any_drop_split _ _ 3 2 c_0_0_0_17_1_5x1
      (c_0_0_0_17_1_5x2)))

theorem c_0_0_0_17_2_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_2_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_2_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_2_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 2, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_2_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_17_2_1x1
      (c_0_0_0_17_2_1x2)))

theorem c_0_0_0_17_2_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_2_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_2_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_2_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 2, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_2_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_17_2_3x1
      (c_0_0_0_17_2_3x2)))

theorem c_0_0_0_17_2_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_2_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_2_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_2_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 2, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_2_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_17_2_4x1
      (c_0_0_0_17_2_4x2)))

theorem c_0_0_0_17_2_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_2_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_2_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_2_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 2, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 2, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_2_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_17_2_5x1
      (c_0_0_0_17_2_5x2)))

theorem c_0_0_0_17_4_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_4_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_4_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_4_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 4, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_4_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_17_4_1x1
      (c_0_0_0_17_4_1x2)))

theorem c_0_0_0_17_4_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_4_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 2])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_4_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 2])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_4_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 4, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_4_2x0
      (any_drop_split _ _ 3 2 c_0_0_0_17_4_2x1
      (c_0_0_0_17_4_2x2)))

theorem c_0_0_0_17_4_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_4_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_4_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_4_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 4, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_17_4_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_17_4_4x1
      (c_0_0_0_17_4_4x2)))

theorem c_0_0_0_17_4_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_4_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_4_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_4_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 4, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 4, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_17_4_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_17_4_5x1
      (c_0_0_0_17_4_5x2)))

theorem c_0_0_0_17_5_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_5_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_5_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_5_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 5, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_5_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_17_5_1x1
      (c_0_0_0_17_5_1x2)))

theorem c_0_0_0_17_5_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_5_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 2])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_5_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 2])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_5_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 5, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_5_2x0
      (any_drop_split _ _ 3 2 c_0_0_0_17_5_2x1
      (c_0_0_0_17_5_2x2)))

theorem c_0_0_0_17_5_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_5_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_5_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_5_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 5, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_17_5_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_17_5_4x1
      (c_0_0_0_17_5_4x2)))

theorem c_0_0_0_17_5_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_5_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_5_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_5_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 5, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 5, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_17_5_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_17_5_5x1
      (c_0_0_0_17_5_5x2)))

theorem c_0_0_0_17_6_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_6_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_6_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_6_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 6, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_6_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_17_6_1x1
      (c_0_0_0_17_6_1x2)))

theorem c_0_0_0_17_6_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_6_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 2])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_6_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_6_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 6, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_17_6_2x0
      (any_drop_split _ _ 3 1 c_0_0_0_17_6_2x1
      (c_0_0_0_17_6_2x2)))

theorem c_0_0_0_17_6_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_6_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_6_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_6_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 6, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_17_6_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_17_6_4x1
      (c_0_0_0_17_6_4x2)))

theorem c_0_0_0_17_6_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_6_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_6_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_6_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 17, 6, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 6, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_17_6_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_17_6_5x1
      (c_0_0_0_17_6_5x2)))

theorem c_0_0_0_23_1_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_1_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_1_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_1_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 1, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_1_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_23_1_1x1
      (c_0_0_0_23_1_1x2)))

theorem c_0_0_0_23_1_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_1_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_1_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_1_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 1, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_1_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_23_1_3x1
      (c_0_0_0_23_1_3x2)))

theorem c_0_0_0_23_1_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_1_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 4])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_1_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_1_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 1, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_1_4x0
      (any_drop_split _ _ 3 1 c_0_0_0_23_1_4x1
      (c_0_0_0_23_1_4x2)))

theorem c_0_0_0_23_1_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_1_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 5])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_1_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 5])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_1_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 1, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 1, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_1_5x0
      (any_drop_split _ _ 3 2 c_0_0_0_23_1_5x1
      (c_0_0_0_23_1_5x2)))

theorem c_0_0_0_23_2_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_2_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_2_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_2_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 2, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_2_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_23_2_1x1
      (c_0_0_0_23_2_1x2)))

theorem c_0_0_0_23_2_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_2_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_2_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_2_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 2, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_2_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_23_2_3x1
      (c_0_0_0_23_2_3x2)))

theorem c_0_0_0_23_2_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_2_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_2_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_2_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 2, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_2_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_23_2_4x1
      (c_0_0_0_23_2_4x2)))

theorem c_0_0_0_23_2_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_2_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_2_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_2_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 2, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 2, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_2_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_23_2_5x1
      (c_0_0_0_23_2_5x2)))

theorem c_0_0_0_23_4_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_4_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_4_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_4_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 4, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_4_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_23_4_1x1
      (c_0_0_0_23_4_1x2)))

theorem c_0_0_0_23_4_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_4_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 2])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_4_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 2])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_4_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 4, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_4_2x0
      (any_drop_split _ _ 3 2 c_0_0_0_23_4_2x1
      (c_0_0_0_23_4_2x2)))

theorem c_0_0_0_23_4_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_4_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_4_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_4_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 4, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_23_4_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_23_4_4x1
      (c_0_0_0_23_4_4x2)))

theorem c_0_0_0_23_4_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_4_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_4_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_4_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 4, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 4, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_23_4_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_23_4_5x1
      (c_0_0_0_23_4_5x2)))

theorem c_0_0_0_23_5_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_5_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_5_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_5_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 5, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_5_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_23_5_1x1
      (c_0_0_0_23_5_1x2)))

theorem c_0_0_0_23_5_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_5_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 2])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_5_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 2])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_5_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 5, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_5_2x0
      (any_drop_split _ _ 3 2 c_0_0_0_23_5_2x1
      (c_0_0_0_23_5_2x2)))

theorem c_0_0_0_23_5_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_5_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_5_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_5_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 5, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_23_5_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_23_5_4x1
      (c_0_0_0_23_5_4x2)))

theorem c_0_0_0_23_5_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_5_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_5_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_5_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 5, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 5, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_23_5_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_23_5_5x1
      (c_0_0_0_23_5_5x2)))

theorem c_0_0_0_23_6_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_6_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_6_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_6_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 6, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_6_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_23_6_1x1
      (c_0_0_0_23_6_1x2)))

theorem c_0_0_0_23_6_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_6_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 2])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_6_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_6_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 6, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_23_6_2x0
      (any_drop_split _ _ 3 1 c_0_0_0_23_6_2x1
      (c_0_0_0_23_6_2x2)))

theorem c_0_0_0_23_6_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_6_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_6_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_6_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 6, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_23_6_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_23_6_4x1
      (c_0_0_0_23_6_4x2)))

theorem c_0_0_0_23_6_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_6_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_23_6_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_23_6_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 23, 6, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 6, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_23_6_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_23_6_5x1
      (c_0_0_0_23_6_5x2)))

theorem c_0_0_0_32_1_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_1_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_1_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_1_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 1, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_1_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_32_1_1x1
      (c_0_0_0_32_1_1x2)))

theorem c_0_0_0_32_1_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_1_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 3])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_1_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 3])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_1_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 1, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_1_3x0
      (any_drop_split _ _ 3 1 c_0_0_0_32_1_3x1
      (c_0_0_0_32_1_3x2)))

theorem c_0_0_0_32_1_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_1_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 4])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_1_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_1_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 1, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_1_4x0
      (any_drop_split _ _ 3 1 c_0_0_0_32_1_4x1
      (c_0_0_0_32_1_4x2)))

theorem c_0_0_0_32_1_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_1_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_1_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_1_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 1, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 1, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_1_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_32_1_5x1
      (c_0_0_0_32_1_5x2)))

theorem c_0_0_0_32_2_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_2_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_2_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_2_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 2, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_2_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_32_2_1x1
      (c_0_0_0_32_2_1x2)))

theorem c_0_0_0_32_2_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_2_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_2_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_2_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 2, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_2_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_32_2_3x1
      (c_0_0_0_32_2_3x2)))

theorem c_0_0_0_32_2_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_2_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_2_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_2_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 2, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_2_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_32_2_4x1
      (c_0_0_0_32_2_4x2)))

theorem c_0_0_0_32_2_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_2_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_2_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_2_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 2, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 2, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_2_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_32_2_5x1
      (c_0_0_0_32_2_5x2)))

theorem c_0_0_0_32_4_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_4_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_4_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_4_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 4, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_4_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_32_4_1x1
      (c_0_0_0_32_4_1x2)))

theorem c_0_0_0_32_4_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_4_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 2])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_4_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 2])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_4_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 4, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_4_2x0
      (any_drop_split _ _ 3 2 c_0_0_0_32_4_2x1
      (c_0_0_0_32_4_2x2)))

theorem c_0_0_0_32_4_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_4_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_4_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_4_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 4, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_32_4_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_32_4_4x1
      (c_0_0_0_32_4_4x2)))

theorem c_0_0_0_32_4_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_4_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_4_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_4_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 4, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 4, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_32_4_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_32_4_5x1
      (c_0_0_0_32_4_5x2)))

theorem c_0_0_0_32_5_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_5_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_5_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_5_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 5, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_5_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_32_5_1x1
      (c_0_0_0_32_5_1x2)))

theorem c_0_0_0_32_5_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_5_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 2])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_5_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 2])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_5_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 5, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_5_2x0
      (any_drop_split _ _ 3 2 c_0_0_0_32_5_2x1
      (c_0_0_0_32_5_2x2)))

theorem c_0_0_0_32_5_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_5_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_5_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_5_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 5, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_32_5_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_32_5_4x1
      (c_0_0_0_32_5_4x2)))

theorem c_0_0_0_32_5_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_5_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_5_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_5_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 5, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 5, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_32_5_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_32_5_5x1
      (c_0_0_0_32_5_5x2)))

theorem c_0_0_0_32_6_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_6_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_6_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_6_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 6, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_6_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_32_6_1x1
      (c_0_0_0_32_6_1x2)))

theorem c_0_0_0_32_6_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_6_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 2])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_6_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_6_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 6, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_32_6_2x0
      (any_drop_split _ _ 3 1 c_0_0_0_32_6_2x1
      (c_0_0_0_32_6_2x2)))

theorem c_0_0_0_32_6_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_6_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_6_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_6_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 6, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_32_6_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_32_6_4x1
      (c_0_0_0_32_6_4x2)))

theorem c_0_0_0_32_6_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_6_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_32_6_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_32_6_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 32, 6, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 6, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_32_6_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_32_6_5x1
      (c_0_0_0_32_6_5x2)))

theorem c_0_0_0_35_1_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_1_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_1_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_1_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 1, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_1_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_35_1_1x1
      (c_0_0_0_35_1_1x2)))

theorem c_0_0_0_35_1_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_1_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_1_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_1_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 1, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_1_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_35_1_3x1
      (c_0_0_0_35_1_3x2)))

theorem c_0_0_0_35_1_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_1_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_1_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_1_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 1, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_1_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_35_1_4x1
      (c_0_0_0_35_1_4x2)))

theorem c_0_0_0_35_1_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_1_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_1_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_1_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 1, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 1, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_1_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_35_1_5x1
      (c_0_0_0_35_1_5x2)))

theorem c_0_0_0_35_2_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_2_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_2_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_2_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 2, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_2_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_35_2_1x1
      (c_0_0_0_35_2_1x2)))

theorem c_0_0_0_35_2_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_2_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 3])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_2_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 3])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_2_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 2, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_2_3x0
      (any_drop_split _ _ 3 1 c_0_0_0_35_2_3x1
      (c_0_0_0_35_2_3x2)))

theorem c_0_0_0_35_2_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_2_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 4])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_2_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_2_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 2, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_2_4x0
      (any_drop_split _ _ 3 1 c_0_0_0_35_2_4x1
      (c_0_0_0_35_2_4x2)))

theorem c_0_0_0_35_2_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_2_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_2_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_2_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 2, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 2, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_2_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_35_2_5x1
      (c_0_0_0_35_2_5x2)))

theorem c_0_0_0_35_4_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_4_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_4_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_4_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 4, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_4_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_35_4_1x1
      (c_0_0_0_35_4_1x2)))

theorem c_0_0_0_35_4_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_4_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 2])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_4_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_4_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 4, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_4_2x0
      (any_drop_split _ _ 3 1 c_0_0_0_35_4_2x1
      (c_0_0_0_35_4_2x2)))

theorem c_0_0_0_35_4_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_4_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_4_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_4_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 4, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_35_4_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_35_4_4x1
      (c_0_0_0_35_4_4x2)))

theorem c_0_0_0_35_4_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_4_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_4_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_4_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 4, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 4, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_35_4_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_35_4_5x1
      (c_0_0_0_35_4_5x2)))

theorem c_0_0_0_35_5_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_5_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_5_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_5_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 5, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_5_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_35_5_1x1
      (c_0_0_0_35_5_1x2)))

theorem c_0_0_0_35_5_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_5_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 2])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_5_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_5_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 5, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_5_2x0
      (any_drop_split _ _ 3 1 c_0_0_0_35_5_2x1
      (c_0_0_0_35_5_2x2)))

theorem c_0_0_0_35_5_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_5_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_5_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_5_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 5, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_35_5_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_35_5_4x1
      (c_0_0_0_35_5_4x2)))

theorem c_0_0_0_35_5_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_5_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_5_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_5_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 5, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 5, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_35_5_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_35_5_5x1
      (c_0_0_0_35_5_5x2)))

theorem c_0_0_0_35_6_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_6_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_6_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_6_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 6, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_6_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_35_6_1x1
      (c_0_0_0_35_6_1x2)))

theorem c_0_0_0_35_6_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_6_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 2])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_6_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_6_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 6, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_35_6_2x0
      (any_drop_split _ _ 3 1 c_0_0_0_35_6_2x1
      (c_0_0_0_35_6_2x2)))

theorem c_0_0_0_35_6_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 4])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_6_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 4])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_6_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_6_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 6, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_35_6_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_35_6_4x1
      (c_0_0_0_35_6_4x2)))

theorem c_0_0_0_35_6_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 5])).drop 0).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_6_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 5])).drop 2).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_35_6_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_35_6_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 35, 6, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 6, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_35_6_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_35_6_5x1
      (c_0_0_0_35_6_5x2)))

theorem c_0_0_0_6_1_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_1_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 2])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_1_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_1_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 1, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_1_2x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_1_2x1
      (c_0_0_0_6_1_2x2)))

theorem c_0_0_0_6_1_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_1_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 3])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_1_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 3])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_1_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 1, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_1_3x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_1_3x1
      (c_0_0_0_6_1_3x2)))

theorem c_0_0_0_6_1_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_1_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_1_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_1_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 1, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_1_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_1_4x1
      (c_0_0_0_6_1_4x2)))

theorem c_0_0_0_6_1_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_1_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 5])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_1_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 5])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_1_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 1, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 1, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_1_5x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_1_5x1
      (c_0_0_0_6_1_5x2)))

theorem c_0_0_0_6_3_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_3_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_3_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_3_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 3, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_3_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_3_1x1
      (c_0_0_0_6_3_1x2)))

theorem c_0_0_0_6_3_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_3_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_3_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_3_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 3, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_3_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_3_3x1
      (c_0_0_0_6_3_3x2)))

theorem c_0_0_0_6_3_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_3_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 4])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_3_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_3_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 3, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_3_4x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_3_4x1
      (c_0_0_0_6_3_4x2)))

theorem c_0_0_0_6_3_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_3_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 5])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_3_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 5])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_3_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 3, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 3, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_3_5x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_3_5x1
      (c_0_0_0_6_3_5x2)))

theorem c_0_0_0_6_4_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_4_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_4_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_4_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 4, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_4_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_4_1x1
      (c_0_0_0_6_4_1x2)))

theorem c_0_0_0_6_4_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_4_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_4_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_4_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 4, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_4_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_4_3x1
      (c_0_0_0_6_4_3x2)))

theorem c_0_0_0_6_4_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_4_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 4])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_4_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_4_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 4, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_4_4x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_4_4x1
      (c_0_0_0_6_4_4x2)))

theorem c_0_0_0_6_4_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_4_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 5])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_4_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 5])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_4_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 4, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 4, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_4_5x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_4_5x1
      (c_0_0_0_6_4_5x2)))

theorem c_0_0_0_6_5_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_5_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_5_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_5_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 5, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_5_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_5_1x1
      (c_0_0_0_6_5_1x2)))

theorem c_0_0_0_6_5_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_5_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 3])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_5_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 3])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_5_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 5, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_5_3x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_5_3x1
      (c_0_0_0_6_5_3x2)))

theorem c_0_0_0_6_5_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_5_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 4])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_5_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_5_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 5, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_5_4x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_5_4x1
      (c_0_0_0_6_5_4x2)))

theorem c_0_0_0_6_5_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_5_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_5_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_5_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 5, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 5, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_5_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_5_5x1
      (c_0_0_0_6_5_5x2)))

theorem c_0_0_0_6_6_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_6_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_6_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_6_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 6, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_6_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_6_1x1
      (c_0_0_0_6_6_1x2)))

theorem c_0_0_0_6_6_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_6_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_6_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_6_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 6, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_6_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_6_3x1
      (c_0_0_0_6_6_3x2)))

theorem c_0_0_0_6_6_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_6_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_6_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_6_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 6, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_6_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_6_6_4x1
      (c_0_0_0_6_6_4x2)))

theorem c_0_0_0_6_6_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_6_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_6_6_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_6_6_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 6, 6, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 6, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_6_6_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_6_6_5x1
      (c_0_0_0_6_6_5x2)))

theorem c_0_0_0_9_1_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 2])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_2x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 2])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_2x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_1_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 1, 2] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_1_2x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_1_2x1
      (c_0_0_0_9_1_2x2)))

theorem c_0_0_0_9_1_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 3])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 3])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_1_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 1, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_1_3x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_1_3x1
      (c_0_0_0_9_1_3x2)))

theorem c_0_0_0_9_1_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_1_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 1, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_1_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_1_4x1
      (c_0_0_0_9_1_4x2)))

theorem c_0_0_0_9_1_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 5])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 5])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_1_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 1, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 1, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_1_5x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_1_5x1
      (c_0_0_0_9_1_5x2)))

theorem c_0_0_0_9_3_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_3_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 3, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_3_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_3_1x1
      (c_0_0_0_9_3_1x2)))

theorem c_0_0_0_9_3_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_3_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 3, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_3_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_3_3x1
      (c_0_0_0_9_3_3x2)))

theorem c_0_0_0_9_3_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_3_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 3, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_3_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_3_4x1
      (c_0_0_0_9_3_4x2)))

theorem c_0_0_0_9_3_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_3_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 3, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 3, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_3_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_3_5x1
      (c_0_0_0_9_3_5x2)))

theorem c_0_0_0_9_4_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 1])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_4_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 4, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_4_1x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_4_1x1
      (c_0_0_0_9_4_1x2)))

theorem c_0_0_0_9_4_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_4_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 4, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_4_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_4_3x1
      (c_0_0_0_9_4_3x2)))

theorem c_0_0_0_9_4_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_4_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 4, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_4_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_4_4x1
      (c_0_0_0_9_4_4x2)))

theorem c_0_0_0_9_4_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_4_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 4, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 4, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_4_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_4_5x1
      (c_0_0_0_9_4_5x2)))

theorem c_0_0_0_9_5_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_5_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_5_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_5_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 5, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_5_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_5_1x1
      (c_0_0_0_9_5_1x2)))

theorem c_0_0_0_9_5_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_5_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 3])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_5_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 3])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_5_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 5, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_5_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_5_3x1
      (c_0_0_0_9_5_3x2)))

theorem c_0_0_0_9_5_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_5_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 4])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_5_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 4])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_5_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 5, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_5_4x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_5_4x1
      (c_0_0_0_9_5_4x2)))

theorem c_0_0_0_9_5_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_5_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_5_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_5_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 5, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 5, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_5_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_5_5x1
      (c_0_0_0_9_5_5x2)))

theorem c_0_0_0_9_6_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 1])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_6_1x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 1])).drop 3).take 2).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_6_1x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 1])).drop 5).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_6_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 6, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_6_1x0
      (any_drop_split _ _ 3 2 c_0_0_0_9_6_1x1
      (c_0_0_0_9_6_1x2)))

theorem c_0_0_0_9_6_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 3])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_6_3x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 3])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_6_3x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 3])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_6_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 6, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_6_3x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_6_3x1
      (c_0_0_0_9_6_3x2)))

theorem c_0_0_0_9_6_4x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 4])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_6_4x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 4])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_6_4x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 4])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_6_4 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 6, 4] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_6_4x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_6_4x1
      (c_0_0_0_9_6_4x2)))

theorem c_0_0_0_9_6_5x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 5])).drop 0).take 3).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_6_5x1 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 5])).drop 3).take 1).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_9_6_5x2 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 5])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_9_6_5 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 0, 0, 9, 6, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 6, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_9_6_5x0
      (any_drop_split _ _ 3 1 c_0_0_0_9_6_5x1
      (c_0_0_0_9_6_5x2)))

theorem c_0_0_0_0_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 0, 0])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 0, 0])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 0, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_0_0_0x0
      (c_0_0_0_0_0x1))

theorem c_0_0_0_12_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 12, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 12, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_0_12_0x0
      (c_0_0_0_12_0x1))

theorem c_0_0_0_12_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 1])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 1])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 12, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 12, 1] 5
    (any_drop_split _ _ 0 3 c_0_0_0_12_1x0
      (c_0_0_0_12_1x1))

theorem c_0_0_0_12_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 3])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 3])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 12, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 12, 3] 5
    (any_drop_split _ _ 0 4 c_0_0_0_12_3x0
      (c_0_0_0_12_3x1))

theorem c_0_0_0_12_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 5])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_5x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 5])).drop 3).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_5x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 12, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 12, 5] 5
    (any_drop_split _ _ 0 3 c_0_0_0_12_5x0
      (any_drop_split _ _ 3 3 c_0_0_0_12_5x1
      (c_0_0_0_12_5x2)))

theorem c_0_0_0_12_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 6])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 6])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 12, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 12, 6] 5
    (any_drop_split _ _ 0 4 c_0_0_0_12_6x0
      (c_0_0_0_12_6x1))

theorem c_0_0_0_12_7x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 7])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_7x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 12, 7])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_7 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 12, 7]) = false :=
  node_of_kids (spec9) [0, 0, 0, 12, 7] 5
    (any_drop_split _ _ 0 3 c_0_0_0_12_7x0
      (c_0_0_0_12_7x1))

theorem c_0_0_0_17_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 1])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_1x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 1])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_1x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 1])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_17_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 17, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_17_1x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 17, 1] 1 5 n_0_0_0_17_1_1)
      (any_drop_split _ _ 2 1 c_0_0_0_17_1x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 17, 1] 3 5 n_0_0_0_17_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 17, 1] 4 5 n_0_0_0_17_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 17, 1] 5 5 n_0_0_0_17_1_5)
      (c_0_0_0_17_1x6)))))))

theorem c_0_0_0_17_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 2])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_2x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 2])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_2x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 2])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_17_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 17, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_17_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 17, 2] 1 5 n_0_0_0_17_2_1)
      (any_drop_split _ _ 2 1 c_0_0_0_17_2x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 17, 2] 3 5 n_0_0_0_17_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 17, 2] 4 5 n_0_0_0_17_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 17, 2] 5 5 n_0_0_0_17_2_5)
      (c_0_0_0_17_2x6)))))))

theorem c_0_0_0_17_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 4])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_4x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 4])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_4x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 4])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_17_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 17, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 4] 5
    (any_drop_split _ _ 0 1 c_0_0_0_17_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 17, 4] 1 5 n_0_0_0_17_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 17, 4] 2 5 n_0_0_0_17_4_2)
      (any_drop_split _ _ 3 1 c_0_0_0_17_4x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 17, 4] 4 5 n_0_0_0_17_4_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 17, 4] 5 5 n_0_0_0_17_4_5)
      (c_0_0_0_17_4x6)))))))

theorem c_0_0_0_17_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_5x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 5])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_5x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_17_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 17, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 5] 5
    (any_drop_split _ _ 0 1 c_0_0_0_17_5x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 17, 5] 1 5 n_0_0_0_17_5_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 17, 5] 2 5 n_0_0_0_17_5_2)
      (any_drop_split _ _ 3 1 c_0_0_0_17_5x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 17, 5] 4 5 n_0_0_0_17_5_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 17, 5] 5 5 n_0_0_0_17_5_5)
      (c_0_0_0_17_5x6)))))))

theorem c_0_0_0_17_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 6])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_6x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 6])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_6x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 17, 6])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_17_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 17, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17, 6] 5
    (any_drop_split _ _ 0 1 c_0_0_0_17_6x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 17, 6] 1 5 n_0_0_0_17_6_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 17, 6] 2 5 n_0_0_0_17_6_2)
      (any_drop_split _ _ 3 1 c_0_0_0_17_6x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 17, 6] 4 5 n_0_0_0_17_6_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 17, 6] 5 5 n_0_0_0_17_6_5)
      (c_0_0_0_17_6x6)))))))

theorem c_0_0_0_23_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 1])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_1x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 1])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_1x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 1])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_23_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 23, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_23_1x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 23, 1] 1 5 n_0_0_0_23_1_1)
      (any_drop_split _ _ 2 1 c_0_0_0_23_1x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 23, 1] 3 5 n_0_0_0_23_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 23, 1] 4 5 n_0_0_0_23_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 23, 1] 5 5 n_0_0_0_23_1_5)
      (c_0_0_0_23_1x6)))))))

theorem c_0_0_0_23_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 2])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_2x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 2])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_2x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 2])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_23_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 23, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_23_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 23, 2] 1 5 n_0_0_0_23_2_1)
      (any_drop_split _ _ 2 1 c_0_0_0_23_2x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 23, 2] 3 5 n_0_0_0_23_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 23, 2] 4 5 n_0_0_0_23_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 23, 2] 5 5 n_0_0_0_23_2_5)
      (c_0_0_0_23_2x6)))))))

theorem c_0_0_0_23_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 4])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_4x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 4])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_4x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 4])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_23_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 23, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 4] 5
    (any_drop_split _ _ 0 1 c_0_0_0_23_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 23, 4] 1 5 n_0_0_0_23_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 23, 4] 2 5 n_0_0_0_23_4_2)
      (any_drop_split _ _ 3 1 c_0_0_0_23_4x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 23, 4] 4 5 n_0_0_0_23_4_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 23, 4] 5 5 n_0_0_0_23_4_5)
      (c_0_0_0_23_4x6)))))))

theorem c_0_0_0_23_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_5x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 5])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_5x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_23_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 23, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 5] 5
    (any_drop_split _ _ 0 1 c_0_0_0_23_5x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 23, 5] 1 5 n_0_0_0_23_5_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 23, 5] 2 5 n_0_0_0_23_5_2)
      (any_drop_split _ _ 3 1 c_0_0_0_23_5x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 23, 5] 4 5 n_0_0_0_23_5_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 23, 5] 5 5 n_0_0_0_23_5_5)
      (c_0_0_0_23_5x6)))))))

theorem c_0_0_0_23_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 6])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_6x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 6])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_23_6x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 23, 6])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_23_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 23, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23, 6] 5
    (any_drop_split _ _ 0 1 c_0_0_0_23_6x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 23, 6] 1 5 n_0_0_0_23_6_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 23, 6] 2 5 n_0_0_0_23_6_2)
      (any_drop_split _ _ 3 1 c_0_0_0_23_6x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 23, 6] 4 5 n_0_0_0_23_6_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 23, 6] 5 5 n_0_0_0_23_6_5)
      (c_0_0_0_23_6x6)))))))

theorem c_0_0_0_26_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_26_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_26_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 26, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 26, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_26_0x0
      (c_0_0_0_26_0x1))

theorem c_0_0_0_26_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_26_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_26_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 26, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 26, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_26_1x0
      (c_0_0_0_26_1x1))

theorem c_0_0_0_26_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_26_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_26_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 26, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 26, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_26_2x0
      (c_0_0_0_26_2x1))

theorem c_0_0_0_26_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_26_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_26_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 26, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 26, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_0_26_3x0
      (c_0_0_0_26_3x1))

theorem c_0_0_0_26_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_26_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 26, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_26_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 26, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 26, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_0_26_4x0
      (c_0_0_0_26_4x1))

theorem c_0_0_0_29_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_29_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_29_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 29, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 29, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_29_0x0
      (c_0_0_0_29_0x1))

theorem c_0_0_0_29_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_29_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_29_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 29, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 29, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_29_1x0
      (c_0_0_0_29_1x1))

theorem c_0_0_0_29_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_29_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_29_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 29, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 29, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_29_2x0
      (c_0_0_0_29_2x1))

theorem c_0_0_0_29_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_29_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_29_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 29, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 29, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_0_29_3x0
      (c_0_0_0_29_3x1))

theorem c_0_0_0_29_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_29_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 29, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_29_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 29, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 29, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_0_29_4x0
      (c_0_0_0_29_4x1))

theorem c_0_0_0_32_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 1])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_1x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 1])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_1x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 1])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_32_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 32, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_32_1x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 32, 1] 1 5 n_0_0_0_32_1_1)
      (any_drop_split _ _ 2 1 c_0_0_0_32_1x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 32, 1] 3 5 n_0_0_0_32_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 32, 1] 4 5 n_0_0_0_32_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 32, 1] 5 5 n_0_0_0_32_1_5)
      (c_0_0_0_32_1x6)))))))

theorem c_0_0_0_32_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 2])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_2x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 2])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_2x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 2])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_32_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 32, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_32_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 32, 2] 1 5 n_0_0_0_32_2_1)
      (any_drop_split _ _ 2 1 c_0_0_0_32_2x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 32, 2] 3 5 n_0_0_0_32_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 32, 2] 4 5 n_0_0_0_32_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 32, 2] 5 5 n_0_0_0_32_2_5)
      (c_0_0_0_32_2x6)))))))

theorem c_0_0_0_32_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 4])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_4x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 4])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_4x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 4])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_32_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 32, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 4] 5
    (any_drop_split _ _ 0 1 c_0_0_0_32_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 32, 4] 1 5 n_0_0_0_32_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 32, 4] 2 5 n_0_0_0_32_4_2)
      (any_drop_split _ _ 3 1 c_0_0_0_32_4x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 32, 4] 4 5 n_0_0_0_32_4_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 32, 4] 5 5 n_0_0_0_32_4_5)
      (c_0_0_0_32_4x6)))))))

theorem c_0_0_0_32_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_5x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 5])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_5x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_32_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 32, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 5] 5
    (any_drop_split _ _ 0 1 c_0_0_0_32_5x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 32, 5] 1 5 n_0_0_0_32_5_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 32, 5] 2 5 n_0_0_0_32_5_2)
      (any_drop_split _ _ 3 1 c_0_0_0_32_5x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 32, 5] 4 5 n_0_0_0_32_5_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 32, 5] 5 5 n_0_0_0_32_5_5)
      (c_0_0_0_32_5x6)))))))

theorem c_0_0_0_32_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 6])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_6x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 6])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_32_6x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 32, 6])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_32_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 32, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32, 6] 5
    (any_drop_split _ _ 0 1 c_0_0_0_32_6x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 32, 6] 1 5 n_0_0_0_32_6_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 32, 6] 2 5 n_0_0_0_32_6_2)
      (any_drop_split _ _ 3 1 c_0_0_0_32_6x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 32, 6] 4 5 n_0_0_0_32_6_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 32, 6] 5 5 n_0_0_0_32_6_5)
      (c_0_0_0_32_6x6)))))))

theorem c_0_0_0_35_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 1])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_1x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 1])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_1x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 1])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_35_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 35, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_35_1x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 35, 1] 1 5 n_0_0_0_35_1_1)
      (any_drop_split _ _ 2 1 c_0_0_0_35_1x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 35, 1] 3 5 n_0_0_0_35_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 35, 1] 4 5 n_0_0_0_35_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 35, 1] 5 5 n_0_0_0_35_1_5)
      (c_0_0_0_35_1x6)))))))

theorem c_0_0_0_35_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 2])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_2x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 2])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_2x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 2])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_35_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 35, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_35_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 35, 2] 1 5 n_0_0_0_35_2_1)
      (any_drop_split _ _ 2 1 c_0_0_0_35_2x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 35, 2] 3 5 n_0_0_0_35_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 35, 2] 4 5 n_0_0_0_35_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 35, 2] 5 5 n_0_0_0_35_2_5)
      (c_0_0_0_35_2x6)))))))

theorem c_0_0_0_35_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 4])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_4x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 4])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_4x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 4])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_35_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 35, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 4] 5
    (any_drop_split _ _ 0 1 c_0_0_0_35_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 35, 4] 1 5 n_0_0_0_35_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 35, 4] 2 5 n_0_0_0_35_4_2)
      (any_drop_split _ _ 3 1 c_0_0_0_35_4x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 35, 4] 4 5 n_0_0_0_35_4_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 35, 4] 5 5 n_0_0_0_35_4_5)
      (c_0_0_0_35_4x6)))))))

theorem c_0_0_0_35_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_5x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 5])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_5x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_35_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 35, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 5] 5
    (any_drop_split _ _ 0 1 c_0_0_0_35_5x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 35, 5] 1 5 n_0_0_0_35_5_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 35, 5] 2 5 n_0_0_0_35_5_2)
      (any_drop_split _ _ 3 1 c_0_0_0_35_5x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 35, 5] 4 5 n_0_0_0_35_5_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 35, 5] 5 5 n_0_0_0_35_5_5)
      (c_0_0_0_35_5x6)))))))

theorem c_0_0_0_35_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 6])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_6x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 6])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_35_6x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 35, 6])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_35_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 35, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35, 6] 5
    (any_drop_split _ _ 0 1 c_0_0_0_35_6x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 35, 6] 1 5 n_0_0_0_35_6_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 35, 6] 2 5 n_0_0_0_35_6_2)
      (any_drop_split _ _ 3 1 c_0_0_0_35_6x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 35, 6] 4 5 n_0_0_0_35_6_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 35, 6] 5 5 n_0_0_0_35_6_5)
      (c_0_0_0_35_6x6)))))))

theorem c_0_0_0_38_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_38_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_38_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 38, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 38, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_38_0x0
      (c_0_0_0_38_0x1))

theorem c_0_0_0_38_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_38_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_38_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 38, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 38, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_38_1x0
      (c_0_0_0_38_1x1))

theorem c_0_0_0_38_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_38_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_38_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 38, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 38, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_38_2x0
      (c_0_0_0_38_2x1))

theorem c_0_0_0_38_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_38_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_38_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 38, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 38, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_0_38_3x0
      (c_0_0_0_38_3x1))

theorem c_0_0_0_38_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_38_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 38, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_38_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 38, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 38, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_0_38_4x0
      (c_0_0_0_38_4x1))

theorem c_0_0_0_3_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 3, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 3, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_0_3_0x0
      (c_0_0_0_3_0x1))

theorem c_0_0_0_3_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 2])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 2])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 3, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 3, 2] 5
    (any_drop_split _ _ 0 3 c_0_0_0_3_2x0
      (c_0_0_0_3_2x1))

theorem c_0_0_0_3_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 4])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 4])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 3, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 3, 4] 5
    (any_drop_split _ _ 0 4 c_0_0_0_3_4x0
      (c_0_0_0_3_4x1))

theorem c_0_0_0_3_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 5])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 5])).drop 3).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 3, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 3, 5] 5
    (any_drop_split _ _ 0 3 c_0_0_0_3_5x0
      (any_drop_split _ _ 3 3 c_0_0_0_3_5x1
      (c_0_0_0_3_5x2)))

theorem c_0_0_0_3_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 6])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 6])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 3, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 3, 6] 5
    (any_drop_split _ _ 0 3 c_0_0_0_3_6x0
      (c_0_0_0_3_6x1))

theorem c_0_0_0_3_7x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 7])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 3, 7])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_7 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 3, 7]) = false :=
  node_of_kids (spec9) [0, 0, 0, 3, 7] 5
    (any_drop_split _ _ 0 4 c_0_0_0_3_7x0
      (c_0_0_0_3_7x1))

theorem c_0_0_0_44_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_44_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_44_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 44, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 44, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_44_0x0
      (c_0_0_0_44_0x1))

theorem c_0_0_0_44_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_44_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_44_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 44, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 44, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_44_1x0
      (c_0_0_0_44_1x1))

theorem c_0_0_0_44_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_44_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_44_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 44, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 44, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_44_2x0
      (c_0_0_0_44_2x1))

theorem c_0_0_0_44_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_44_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_44_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 44, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 44, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_0_44_3x0
      (c_0_0_0_44_3x1))

theorem c_0_0_0_44_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_44_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 44, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_44_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 44, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 44, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_0_44_4x0
      (c_0_0_0_44_4x1))

theorem c_0_0_0_47_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 0])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_47_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 0])).drop 3).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_47_0x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 0])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_47_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 47, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 47, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_0_47_0x0
      (any_drop_split _ _ 3 3 c_0_0_0_47_0x1
      (c_0_0_0_47_0x2)))

theorem c_0_0_0_47_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 1])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_47_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 1])).drop 3).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_47_1x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 1])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_47_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 47, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 47, 1] 5
    (any_drop_split _ _ 0 3 c_0_0_0_47_1x0
      (any_drop_split _ _ 3 3 c_0_0_0_47_1x1
      (c_0_0_0_47_1x2)))

theorem c_0_0_0_47_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 2])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_47_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 2])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_47_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 47, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 47, 2] 5
    (any_drop_split _ _ 0 3 c_0_0_0_47_2x0
      (c_0_0_0_47_2x1))

theorem c_0_0_0_47_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 3])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_47_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 3])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_47_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 47, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 47, 3] 5
    (any_drop_split _ _ 0 3 c_0_0_0_47_3x0
      (c_0_0_0_47_3x1))

theorem c_0_0_0_47_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 4])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_47_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 4])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_47_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 47, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 47, 4] 5
    (any_drop_split _ _ 0 3 c_0_0_0_47_4x0
      (c_0_0_0_47_4x1))

theorem c_0_0_0_47_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 5])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_47_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 47, 5])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_47_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 47, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 47, 5] 5
    (any_drop_split _ _ 0 3 c_0_0_0_47_5x0
      (c_0_0_0_47_5x1))

theorem c_0_0_0_52_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_52_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_52_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 52, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 52, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_52_0x0
      (c_0_0_0_52_0x1))

theorem c_0_0_0_52_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_52_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_52_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 52, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 52, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_52_1x0
      (c_0_0_0_52_1x1))

theorem c_0_0_0_52_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_52_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_52_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 52, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 52, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_52_2x0
      (c_0_0_0_52_2x1))

theorem c_0_0_0_52_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_52_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_52_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 52, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 52, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_0_52_3x0
      (c_0_0_0_52_3x1))

theorem c_0_0_0_52_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_52_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 52, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_52_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 52, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 52, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_0_52_4x0
      (c_0_0_0_52_4x1))

theorem c_0_0_0_55_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_55_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_55_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 55, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 55, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_55_0x0
      (c_0_0_0_55_0x1))

theorem c_0_0_0_55_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_55_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_55_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 55, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 55, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_55_1x0
      (c_0_0_0_55_1x1))

theorem c_0_0_0_55_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_55_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_55_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 55, 2]) = false :=
  node_of_kids (spec9) [0, 0, 0, 55, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_55_2x0
      (c_0_0_0_55_2x1))

theorem c_0_0_0_55_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_55_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_55_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 55, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 55, 3] 5
    (any_drop_split _ _ 0 2 c_0_0_0_55_3x0
      (c_0_0_0_55_3x1))

theorem c_0_0_0_55_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_55_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 55, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_55_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 55, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 55, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_0_55_4x0
      (c_0_0_0_55_4x1))

theorem c_0_0_0_6_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_1x5 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 1])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 6, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_6_1x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 6, 1] 2 5 n_0_0_0_6_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 6, 1] 3 5 n_0_0_0_6_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 6, 1] 4 5 n_0_0_0_6_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 6, 1] 5 5 n_0_0_0_6_1_5)
      (c_0_0_0_6_1x5))))))

theorem c_0_0_0_6_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 3])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_3x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 3])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_3x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 3])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 6, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_6_3x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 6, 3] 1 5 n_0_0_0_6_3_1)
      (any_drop_split _ _ 2 1 c_0_0_0_6_3x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 6, 3] 3 5 n_0_0_0_6_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 6, 3] 4 5 n_0_0_0_6_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 6, 3] 5 5 n_0_0_0_6_3_5)
      (c_0_0_0_6_3x6)))))))

theorem c_0_0_0_6_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 4])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_4x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 4])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_4x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 4])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 6, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 4] 5
    (any_drop_split _ _ 0 1 c_0_0_0_6_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 6, 4] 1 5 n_0_0_0_6_4_1)
      (any_drop_split _ _ 2 1 c_0_0_0_6_4x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 6, 4] 3 5 n_0_0_0_6_4_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 6, 4] 4 5 n_0_0_0_6_4_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 6, 4] 5 5 n_0_0_0_6_4_5)
      (c_0_0_0_6_4x6)))))))

theorem c_0_0_0_6_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_5x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 5])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_5x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 6, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 5] 5
    (any_drop_split _ _ 0 1 c_0_0_0_6_5x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 6, 5] 1 5 n_0_0_0_6_5_1)
      (any_drop_split _ _ 2 1 c_0_0_0_6_5x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 6, 5] 3 5 n_0_0_0_6_5_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 6, 5] 4 5 n_0_0_0_6_5_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 6, 5] 5 5 n_0_0_0_6_5_5)
      (c_0_0_0_6_5x6)))))))

theorem c_0_0_0_6_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 6])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_6x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 6])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_6x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 6, 6])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 6, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6, 6] 5
    (any_drop_split _ _ 0 1 c_0_0_0_6_6x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 6, 6] 1 5 n_0_0_0_6_6_1)
      (any_drop_split _ _ 2 1 c_0_0_0_6_6x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 6, 6] 3 5 n_0_0_0_6_6_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 6, 6] 4 5 n_0_0_0_6_6_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 6, 6] 5 5 n_0_0_0_6_6_5)
      (c_0_0_0_6_6x6)))))))

theorem c_0_0_0_9_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_1x5 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 1])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_9_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 9, 1]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_9_1x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 9, 1] 2 5 n_0_0_0_9_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 9, 1] 3 5 n_0_0_0_9_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 9, 1] 4 5 n_0_0_0_9_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 9, 1] 5 5 n_0_0_0_9_1_5)
      (c_0_0_0_9_1x5))))))

theorem c_0_0_0_9_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 3])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_3x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 3])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_3x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 3])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_9_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 9, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_3x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 9, 3] 1 5 n_0_0_0_9_3_1)
      (any_drop_split _ _ 2 1 c_0_0_0_9_3x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 9, 3] 3 5 n_0_0_0_9_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 9, 3] 4 5 n_0_0_0_9_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 9, 3] 5 5 n_0_0_0_9_3_5)
      (c_0_0_0_9_3x6)))))))

theorem c_0_0_0_9_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 4])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_4x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 4])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_4x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 4])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_9_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 9, 4]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 4] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 9, 4] 1 5 n_0_0_0_9_4_1)
      (any_drop_split _ _ 2 1 c_0_0_0_9_4x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 9, 4] 3 5 n_0_0_0_9_4_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 9, 4] 4 5 n_0_0_0_9_4_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 9, 4] 5 5 n_0_0_0_9_4_5)
      (c_0_0_0_9_4x6)))))))

theorem c_0_0_0_9_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_5x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 5])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_5x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 5])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_9_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 9, 5]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 5] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_5x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 9, 5] 1 5 n_0_0_0_9_5_1)
      (any_drop_split _ _ 2 1 c_0_0_0_9_5x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 9, 5] 3 5 n_0_0_0_9_5_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 9, 5] 4 5 n_0_0_0_9_5_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 9, 5] 5 5 n_0_0_0_9_5_5)
      (c_0_0_0_9_5x6)))))))

theorem c_0_0_0_9_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 6])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_6x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 6])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_6x6 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 0, 9, 6])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_9_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 0, 9, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9, 6] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_6x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 9, 6] 1 5 n_0_0_0_9_6_1)
      (any_drop_split _ _ 2 1 c_0_0_0_9_6x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 9, 6] 3 5 n_0_0_0_9_6_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 9, 6] 4 5 n_0_0_0_9_6_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 9, 6] 5 5 n_0_0_0_9_6_5)
      (c_0_0_0_9_6x6)))))))

theorem c_0_0_0_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 0])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 0])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 0] 0 6 n_0_0_0_0_0)
      (any_drop_split _ _ 1 3 c_0_0_0_0x1
      (c_0_0_0_0x2)))

theorem c_0_0_0_12x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 12])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 12])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem t_0_0_0_12 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 12])).drop 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_12 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 12]) = false :=
  node_of_kids (spec9) [0, 0, 0, 12] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 12] 0 6 n_0_0_0_12_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 12] 1 6 n_0_0_0_12_1)
      (any_drop_split _ _ 2 1 c_0_0_0_12x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 12] 3 6 n_0_0_0_12_3)
      (any_drop_split _ _ 4 1 c_0_0_0_12x4
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 12] 5 6 n_0_0_0_12_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0, 12] 6 6 n_0_0_0_12_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 0, 0, 12] 7 6 n_0_0_0_12_7)
      (t_0_0_0_12)))))))))

theorem c_0_0_0_17x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 17])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_17x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 17])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_17x7 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 17])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_17 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 17]) = false :=
  node_of_kids (spec9) [0, 0, 0, 17] 6
    (any_drop_split _ _ 0 1 c_0_0_0_17x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 17] 1 6 n_0_0_0_17_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 17] 2 6 n_0_0_0_17_2)
      (any_drop_split _ _ 3 1 c_0_0_0_17x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 17] 4 6 n_0_0_0_17_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 17] 5 6 n_0_0_0_17_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0, 17] 6 6 n_0_0_0_17_6)
      (c_0_0_0_17x7))))))))

theorem c_0_0_0_23x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 23])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_23x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 23])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_23x7 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 23])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_23 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 23]) = false :=
  node_of_kids (spec9) [0, 0, 0, 23] 6
    (any_drop_split _ _ 0 1 c_0_0_0_23x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 23] 1 6 n_0_0_0_23_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 23] 2 6 n_0_0_0_23_2)
      (any_drop_split _ _ 3 1 c_0_0_0_23x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 23] 4 6 n_0_0_0_23_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 23] 5 6 n_0_0_0_23_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0, 23] 6 6 n_0_0_0_23_6)
      (c_0_0_0_23x7))))))))

theorem t_0_0_0_26 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 26])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_26 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 26]) = false :=
  node_of_kids (spec9) [0, 0, 0, 26] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 26] 0 6 n_0_0_0_26_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 26] 1 6 n_0_0_0_26_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 26] 2 6 n_0_0_0_26_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 26] 3 6 n_0_0_0_26_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 26] 4 6 n_0_0_0_26_4)
      (t_0_0_0_26))))))

theorem t_0_0_0_29 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 29])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_29 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 29]) = false :=
  node_of_kids (spec9) [0, 0, 0, 29] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 29] 0 6 n_0_0_0_29_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 29] 1 6 n_0_0_0_29_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 29] 2 6 n_0_0_0_29_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 29] 3 6 n_0_0_0_29_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 29] 4 6 n_0_0_0_29_4)
      (t_0_0_0_29))))))

theorem c_0_0_0_3x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 3])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 3])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem t_0_0_0_3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 3])).drop 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_3 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 3]) = false :=
  node_of_kids (spec9) [0, 0, 0, 3] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 3] 0 6 n_0_0_0_3_0)
      (any_drop_split _ _ 1 1 c_0_0_0_3x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 3] 2 6 n_0_0_0_3_2)
      (any_drop_split _ _ 3 1 c_0_0_0_3x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 3] 4 6 n_0_0_0_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 3] 5 6 n_0_0_0_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0, 3] 6 6 n_0_0_0_3_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 0, 0, 3] 7 6 n_0_0_0_3_7)
      (t_0_0_0_3)))))))))

theorem c_0_0_0_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 32])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_32x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 32])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_32x7 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 32])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 32]) = false :=
  node_of_kids (spec9) [0, 0, 0, 32] 6
    (any_drop_split _ _ 0 1 c_0_0_0_32x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 32] 1 6 n_0_0_0_32_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 32] 2 6 n_0_0_0_32_2)
      (any_drop_split _ _ 3 1 c_0_0_0_32x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 32] 4 6 n_0_0_0_32_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 32] 5 6 n_0_0_0_32_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0, 32] 6 6 n_0_0_0_32_6)
      (c_0_0_0_32x7))))))))

theorem c_0_0_0_35x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 35])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_35x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 35])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_35x7 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 35])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_35 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 35]) = false :=
  node_of_kids (spec9) [0, 0, 0, 35] 6
    (any_drop_split _ _ 0 1 c_0_0_0_35x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 35] 1 6 n_0_0_0_35_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 35] 2 6 n_0_0_0_35_2)
      (any_drop_split _ _ 3 1 c_0_0_0_35x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 35] 4 6 n_0_0_0_35_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 35] 5 6 n_0_0_0_35_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0, 35] 6 6 n_0_0_0_35_6)
      (c_0_0_0_35x7))))))))

theorem t_0_0_0_38 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 38])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_38 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 38]) = false :=
  node_of_kids (spec9) [0, 0, 0, 38] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 38] 0 6 n_0_0_0_38_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 38] 1 6 n_0_0_0_38_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 38] 2 6 n_0_0_0_38_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 38] 3 6 n_0_0_0_38_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 38] 4 6 n_0_0_0_38_4)
      (t_0_0_0_38))))))

theorem t_0_0_0_44 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 44])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_44 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 44]) = false :=
  node_of_kids (spec9) [0, 0, 0, 44] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 44] 0 6 n_0_0_0_44_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 44] 1 6 n_0_0_0_44_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 44] 2 6 n_0_0_0_44_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 44] 3 6 n_0_0_0_44_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 44] 4 6 n_0_0_0_44_4)
      (t_0_0_0_44))))))

theorem c_0_0_0_47x6 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 47])).drop 6).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_47x7 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 47])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_47 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 47]) = false :=
  node_of_kids (spec9) [0, 0, 0, 47] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 47] 0 6 n_0_0_0_47_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 47] 1 6 n_0_0_0_47_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 47] 2 6 n_0_0_0_47_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 47] 3 6 n_0_0_0_47_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 47] 4 6 n_0_0_0_47_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 47] 5 6 n_0_0_0_47_5)
      (any_drop_split _ _ 6 1 c_0_0_0_47x6
      (c_0_0_0_47x7))))))))

theorem t_0_0_0_52 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 52])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_52 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 52]) = false :=
  node_of_kids (spec9) [0, 0, 0, 52] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 52] 0 6 n_0_0_0_52_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 52] 1 6 n_0_0_0_52_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 52] 2 6 n_0_0_0_52_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 52] 3 6 n_0_0_0_52_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 52] 4 6 n_0_0_0_52_4)
      (t_0_0_0_52))))))

theorem t_0_0_0_55 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 55])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_55 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 55]) = false :=
  node_of_kids (spec9) [0, 0, 0, 55] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0, 55] 0 6 n_0_0_0_55_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 55] 1 6 n_0_0_0_55_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 0, 55] 2 6 n_0_0_0_55_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 55] 3 6 n_0_0_0_55_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 55] 4 6 n_0_0_0_55_4)
      (t_0_0_0_55))))))

theorem c_0_0_0_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 6])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 6])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x7 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 6])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 6]) = false :=
  node_of_kids (spec9) [0, 0, 0, 6] 6
    (any_drop_split _ _ 0 1 c_0_0_0_6x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 6] 1 6 n_0_0_0_6_1)
      (any_drop_split _ _ 2 1 c_0_0_0_6x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 6] 3 6 n_0_0_0_6_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 6] 4 6 n_0_0_0_6_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 6] 5 6 n_0_0_0_6_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0, 6] 6 6 n_0_0_0_6_6)
      (c_0_0_0_6x7))))))))

theorem c_0_0_0_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 9])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 9])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x7 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 0, 9])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 0, 9]) = false :=
  node_of_kids (spec9) [0, 0, 0, 9] 6
    (any_drop_split _ _ 0 1 c_0_0_0_9x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 0, 9] 1 6 n_0_0_0_9_1)
      (any_drop_split _ _ 2 1 c_0_0_0_9x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0, 9] 3 6 n_0_0_0_9_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 0, 9] 4 6 n_0_0_0_9_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 0, 9] 5 6 n_0_0_0_9_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0, 9] 6 6 n_0_0_0_9_6)
      (c_0_0_0_9x7))))))))

theorem c_0_0_0x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 1).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 4).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 7).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 10).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 13).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 18).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 22).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 24).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 27).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 30).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 33).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x22 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 36).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x24 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 39).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x25 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 41).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x27 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 45).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x29 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 48).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x31 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 53).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_0x33 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 0])).drop 56).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 0]) = false :=
  node_of_kids (spec9) [0, 0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 0] 0 7 n_0_0_0_0)
      (any_drop_split _ _ 1 2 c_0_0_0x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 0] 3 7 n_0_0_0_3)
      (any_drop_split _ _ 4 2 c_0_0_0x3
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 0] 6 7 n_0_0_0_6)
      (any_drop_split _ _ 7 2 c_0_0_0x5
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 0, 0] 9 7 n_0_0_0_9)
      (any_drop_split _ _ 10 2 c_0_0_0x7
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 0, 0] 12 7 n_0_0_0_12)
      (any_drop_split _ _ 13 4 c_0_0_0x9
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 0, 0] 17 7 n_0_0_0_17)
      (any_drop_split _ _ 18 4 c_0_0_0x11
      (any_drop_split _ _ 22 1 c_0_0_0x12
      (any_drop_split _ _ 23 1 (heavy_step (spec9) [0, 0, 0] 23 7 n_0_0_0_23)
      (any_drop_split _ _ 24 2 c_0_0_0x14
      (any_drop_split _ _ 26 1 (heavy_step (spec9) [0, 0, 0] 26 7 n_0_0_0_26)
      (any_drop_split _ _ 27 2 c_0_0_0x16
      (any_drop_split _ _ 29 1 (heavy_step (spec9) [0, 0, 0] 29 7 n_0_0_0_29)
      (any_drop_split _ _ 30 2 c_0_0_0x18
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 0, 0] 32 7 n_0_0_0_32)
      (any_drop_split _ _ 33 2 c_0_0_0x20
      (any_drop_split _ _ 35 1 (heavy_step (spec9) [0, 0, 0] 35 7 n_0_0_0_35)
      (any_drop_split _ _ 36 2 c_0_0_0x22
      (any_drop_split _ _ 38 1 (heavy_step (spec9) [0, 0, 0] 38 7 n_0_0_0_38)
      (any_drop_split _ _ 39 2 c_0_0_0x24
      (any_drop_split _ _ 41 3 c_0_0_0x25
      (any_drop_split _ _ 44 1 (heavy_step (spec9) [0, 0, 0] 44 7 n_0_0_0_44)
      (any_drop_split _ _ 45 2 c_0_0_0x27
      (any_drop_split _ _ 47 1 (heavy_step (spec9) [0, 0, 0] 47 7 n_0_0_0_47)
      (any_drop_split _ _ 48 4 c_0_0_0x29
      (any_drop_split _ _ 52 1 (heavy_step (spec9) [0, 0, 0] 52 7 n_0_0_0_52)
      (any_drop_split _ _ 53 2 c_0_0_0x31
      (any_drop_split _ _ 55 1 (heavy_step (spec9) [0, 0, 0] 55 7 n_0_0_0_55)
      (c_0_0_0x33))))))))))))))))))))))))))))))))))

end Cyclic

end NineGram

end Conway99
