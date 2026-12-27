module

public import Conway99.SevenSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Pattern034

open GramSearch

theorem c_0_0_0_10_0_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_0_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_0_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_0_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 0, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_0_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_0_0x1
      (c_0_0_0_10_0_0x2)))

theorem c_0_0_0_10_0_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 1])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_0_1x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_0_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 0, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_10_0_1x0
      (c_0_0_0_10_0_1x1))

theorem c_0_0_0_10_0_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_0_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_0_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_0_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 0, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_0_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_0_2x1
      (c_0_0_0_10_0_2x2)))

theorem c_0_0_0_10_0_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_0_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_0_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_0_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 0, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_0_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_0_3x1
      (c_0_0_0_10_0_3x2)))

theorem c_0_0_0_10_1_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_1_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_1_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_1_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 1, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_1_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_1_0x1
      (c_0_0_0_10_1_0x2)))

theorem c_0_0_0_10_1_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_1_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_1_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_1_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 1, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_1_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_1_1x1
      (c_0_0_0_10_1_1x2)))

theorem c_0_0_0_10_1_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_1_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_1_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_1_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 1, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_1_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_1_2x1
      (c_0_0_0_10_1_2x2)))

theorem c_0_0_0_10_1_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_1_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_1_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_1_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 1, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_1_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_1_3x1
      (c_0_0_0_10_1_3x2)))

theorem c_0_0_0_10_2_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_2_0x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_2_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 2, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_10_2_0x0
      (c_0_0_0_10_2_0x1))

theorem c_0_0_0_10_2_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_2_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_2_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_2_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 2, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_2_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_2_1x1
      (c_0_0_0_10_2_1x2)))

theorem c_0_0_0_10_2_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_2_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_2_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_2_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 2, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_2_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_2_2x1
      (c_0_0_0_10_2_2x2)))

theorem c_0_0_0_10_2_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_2_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_2_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_2_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 2, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_2_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_2_3x1
      (c_0_0_0_10_2_3x2)))

theorem c_0_0_0_10_3_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_3_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_3_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_3_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 3, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_3_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_3_0x1
      (c_0_0_0_10_3_0x2)))

theorem c_0_0_0_10_3_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_3_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_3_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_3_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 3, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_3_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_3_1x1
      (c_0_0_0_10_3_1x2)))

theorem c_0_0_0_10_3_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_3_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_3_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_3_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 3, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_3_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_3_2x1
      (c_0_0_0_10_3_2x2)))

theorem c_0_0_0_10_3_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_3_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_3_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_3_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 3, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_3_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_3_3x1
      (c_0_0_0_10_3_3x2)))

theorem c_0_0_0_10_4_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_4_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_4_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_4_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 4, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_4_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_4_0x1
      (c_0_0_0_10_4_0x2)))

theorem c_0_0_0_10_4_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_4_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_4_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_4_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 4, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_4_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_4_1x1
      (c_0_0_0_10_4_1x2)))

theorem c_0_0_0_10_4_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_4_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_4_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_4_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 4, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_4_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_4_2x1
      (c_0_0_0_10_4_2x2)))

theorem c_0_0_0_10_4_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_4_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_10_4_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_10_4_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 4, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_4_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_10_4_3x1
      (c_0_0_0_10_4_3x2)))

theorem c_0_0_0_8_0_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_0_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_0_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_0_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 0, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_0_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_0_0x1
      (c_0_0_0_8_0_0x2)))

theorem c_0_0_0_8_0_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_0_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_0_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_0_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 0, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_0_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_0_1x1
      (c_0_0_0_8_0_1x2)))

theorem c_0_0_0_8_0_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_0_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_0_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_0_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 0, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_0_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_0_2x1
      (c_0_0_0_8_0_2x2)))

theorem c_0_0_0_8_0_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_0_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_0_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_0_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 0, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_0_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_0_3x1
      (c_0_0_0_8_0_3x2)))

theorem c_0_0_0_8_1_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_1_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_1_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_1_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 1, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_1_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_1_0x1
      (c_0_0_0_8_1_0x2)))

theorem c_0_0_0_8_1_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_1_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_1_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_1_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 1, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_1_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_1_1x1
      (c_0_0_0_8_1_1x2)))

theorem c_0_0_0_8_1_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 2])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_1_2x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_1_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 1, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_8_1_2x0
      (c_0_0_0_8_1_2x1))

theorem c_0_0_0_8_1_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_1_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_1_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_1_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 1, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_1_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_1_3x1
      (c_0_0_0_8_1_3x2)))

theorem c_0_0_0_8_2_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_2_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_2_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_2_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 2, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_2_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_2_0x1
      (c_0_0_0_8_2_0x2)))

theorem c_0_0_0_8_2_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_2_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_2_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_2_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 2, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_2_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_2_1x1
      (c_0_0_0_8_2_1x2)))

theorem c_0_0_0_8_2_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_2_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_2_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_2_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 2, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_2_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_2_2x1
      (c_0_0_0_8_2_2x2)))

theorem c_0_0_0_8_2_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_2_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_2_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_2_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 2, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_2_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_2_3x1
      (c_0_0_0_8_2_3x2)))

theorem c_0_0_0_8_3_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_3_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_3_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_3_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 3, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_3_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_3_0x1
      (c_0_0_0_8_3_0x2)))

theorem c_0_0_0_8_3_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 1])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_3_1x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_3_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 3, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_0_8_3_1x0
      (c_0_0_0_8_3_1x1))

theorem c_0_0_0_8_3_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_3_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_3_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_3_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 3, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_3_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_3_2x1
      (c_0_0_0_8_3_2x2)))

theorem c_0_0_0_8_3_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_3_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_3_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_3_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 3, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_3_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_3_3x1
      (c_0_0_0_8_3_3x2)))

theorem c_0_0_0_8_4_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_4_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_4_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_4_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 4, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_4_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_4_0x1
      (c_0_0_0_8_4_0x2)))

theorem c_0_0_0_8_4_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_4_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_4_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_4_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 4, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_4_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_4_1x1
      (c_0_0_0_8_4_1x2)))

theorem c_0_0_0_8_4_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_4_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_4_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_4_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 4, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_4_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_4_2x1
      (c_0_0_0_8_4_2x2)))

theorem c_0_0_0_8_4_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_4_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_8_4_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_8_4_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 4, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_8_4_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_8_4_3x1
      (c_0_0_0_8_4_3x2)))

theorem c_0_0_0_9_0_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_0_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_0_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_0_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 0, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_0_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_0_0x1
      (c_0_0_0_9_0_0x2)))

theorem c_0_0_0_9_0_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_0_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_0_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_0_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 0, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_0_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_0_1x1
      (c_0_0_0_9_0_1x2)))

theorem c_0_0_0_9_0_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 2])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_0_2x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_0_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 0, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_9_0_2x0
      (c_0_0_0_9_0_2x1))

theorem c_0_0_0_9_0_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_0_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_0_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_0_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 0, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_0_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_0_3x1
      (c_0_0_0_9_0_3x2)))

theorem c_0_0_0_9_1_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_1_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 1, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_1_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_1_0x1
      (c_0_0_0_9_1_0x2)))

theorem c_0_0_0_9_1_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_1_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 1, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_1_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_1_1x1
      (c_0_0_0_9_1_1x2)))

theorem c_0_0_0_9_1_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_1_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 1, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_1_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_1_2x1
      (c_0_0_0_9_1_2x2)))

theorem c_0_0_0_9_1_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_1_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_1_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 1, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_1_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_1_3x1
      (c_0_0_0_9_1_3x2)))

theorem c_0_0_0_9_2_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_2_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_2_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_2_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 2, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_2_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_2_0x1
      (c_0_0_0_9_2_0x2)))

theorem c_0_0_0_9_2_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_2_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_2_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_2_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 2, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_2_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_2_1x1
      (c_0_0_0_9_2_1x2)))

theorem c_0_0_0_9_2_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_2_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_2_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_2_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 2, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_2_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_2_2x1
      (c_0_0_0_9_2_2x2)))

theorem c_0_0_0_9_2_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_2_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_2_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_2_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 2, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_2_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_2_3x1
      (c_0_0_0_9_2_3x2)))

theorem c_0_0_0_9_3_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_0x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_3_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 3, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_9_3_0x0
      (c_0_0_0_9_3_0x1))

theorem c_0_0_0_9_3_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_3_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 3, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_3_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_3_1x1
      (c_0_0_0_9_3_1x2)))

theorem c_0_0_0_9_3_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_3_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 3, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_3_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_3_2x1
      (c_0_0_0_9_3_2x2)))

theorem c_0_0_0_9_3_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_3_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_3_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 3, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_3_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_3_3x1
      (c_0_0_0_9_3_3x2)))

theorem c_0_0_0_9_4_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_0x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_0x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_4_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 4, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_4_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_4_0x1
      (c_0_0_0_9_4_0x2)))

theorem c_0_0_0_9_4_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_1x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_1x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_4_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 4, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_4_1x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_4_1x1
      (c_0_0_0_9_4_1x2)))

theorem c_0_0_0_9_4_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_2x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_2x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_4_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 4, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_4_2x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_4_2x1
      (c_0_0_0_9_4_2x2)))

theorem c_0_0_0_9_4_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_3x1 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_9_4_3x2 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_9_4_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 4, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_4_3x0
      (any_drop_split _ _ 1 1 c_0_0_0_9_4_3x1
      (c_0_0_0_9_4_3x2)))

theorem c_0_0_1_2_0_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 0])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_2_0_0x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_2_0_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 0, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_1_2_0_0x0
      (c_0_0_1_2_0_0x1))

theorem c_0_0_1_2_0_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 1])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_2_0_1x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_2_0_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 0, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_1_2_0_1x0
      (c_0_0_1_2_0_1x1))

theorem c_0_0_1_2_0_2x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 2])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_2_0_2x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 2])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_2_0_2 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 0, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_1_2_0_2x0
      (c_0_0_1_2_0_2x1))

theorem c_0_0_1_2_0_3x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 3])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_2_0_3x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 3])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_2_0_3 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 0, 3] 5
    (any_drop_split _ _ 0 4 c_0_0_1_2_0_3x0
      (c_0_0_1_2_0_3x1))

theorem c_0_0_2_4_2_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 0])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_4_2_0x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_4_2_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 2, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_2_4_2_0x0
      (c_0_0_2_4_2_0x1))

theorem c_0_0_2_4_2_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 1])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_4_2_1x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_4_2_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 2, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_2_4_2_1x0
      (c_0_0_2_4_2_1x1))

theorem c_0_0_2_4_2_4x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 4])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_4_2_4x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 4])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_4_2_4 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 2, 4] 5
    (any_drop_split _ _ 0 4 c_0_0_2_4_2_4x0
      (c_0_0_2_4_2_4x1))

theorem c_0_0_2_4_2_5x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 5])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_4_2_5x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 5])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_4_2_5 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2, 5]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 2, 5] 5
    (any_drop_split _ _ 0 4 c_0_0_2_4_2_5x0
      (c_0_0_2_4_2_5x1))

theorem c_0_1_0_5_2_0x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 0])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_1_0_5_2_0x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_1_0_5_2_0 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 2, 0] 5
    (any_drop_split _ _ 0 4 c_0_1_0_5_2_0x0
      (c_0_1_0_5_2_0x1))

theorem c_0_1_0_5_2_1x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 1])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_1_0_5_2_1x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_1_0_5_2_1 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 2, 1] 5
    (any_drop_split _ _ 0 4 c_0_1_0_5_2_1x0
      (c_0_1_0_5_2_1x1))

theorem c_0_1_0_5_2_4x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 4])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_1_0_5_2_4x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 4])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_1_0_5_2_4 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 2, 4] 5
    (any_drop_split _ _ 0 4 c_0_1_0_5_2_4x0
      (c_0_1_0_5_2_4x1))

theorem c_0_1_0_5_2_5x0 :
    (((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 5])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem c_0_1_0_5_2_5x1 :
    ((expand (spec2 0 3 4) 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 5])).drop 4).any (dfsOpt (spec2 0 3 4) 5 7) = false := by
  decide +kernel

theorem n_0_1_0_5_2_5 :
    dfsOpt (spec2 0 3 4) 6 6 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2, 5]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 2, 5] 5
    (any_drop_split _ _ 0 4 c_0_1_0_5_2_5x0
      (c_0_1_0_5_2_5x1))

theorem t_0_0_0_10_0 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_10_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 0] 0 6 n_0_0_0_10_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 0] 1 6 n_0_0_0_10_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 0] 2 6 n_0_0_0_10_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 0] 3 6 n_0_0_0_10_0_3)
      (t_0_0_0_10_0)))))

theorem t_0_0_0_10_1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_10_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 1] 0 6 n_0_0_0_10_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 1] 1 6 n_0_0_0_10_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 1] 2 6 n_0_0_0_10_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 1] 3 6 n_0_0_0_10_1_3)
      (t_0_0_0_10_1)))))

theorem t_0_0_0_10_2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_10_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 2] 0 6 n_0_0_0_10_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 2] 1 6 n_0_0_0_10_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 2] 2 6 n_0_0_0_10_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 2] 3 6 n_0_0_0_10_2_3)
      (t_0_0_0_10_2)))))

theorem t_0_0_0_10_3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_10_3 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 3] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 3] 0 6 n_0_0_0_10_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 3] 1 6 n_0_0_0_10_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 3] 2 6 n_0_0_0_10_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 3] 3 6 n_0_0_0_10_3_3)
      (t_0_0_0_10_3)))))

theorem t_0_0_0_10_4 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_10_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 10, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 4] 0 6 n_0_0_0_10_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 4] 1 6 n_0_0_0_10_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 4] 2 6 n_0_0_0_10_4_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10, 4] 3 6 n_0_0_0_10_4_3)
      (t_0_0_0_10_4)))))

theorem t_0_0_0_8_0 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_8_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 0] 0 6 n_0_0_0_8_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 0] 1 6 n_0_0_0_8_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 0] 2 6 n_0_0_0_8_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 0] 3 6 n_0_0_0_8_0_3)
      (t_0_0_0_8_0)))))

theorem t_0_0_0_8_1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_8_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 1] 0 6 n_0_0_0_8_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 1] 1 6 n_0_0_0_8_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 1] 2 6 n_0_0_0_8_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 1] 3 6 n_0_0_0_8_1_3)
      (t_0_0_0_8_1)))))

theorem t_0_0_0_8_2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_8_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 2] 0 6 n_0_0_0_8_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 2] 1 6 n_0_0_0_8_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 2] 2 6 n_0_0_0_8_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 2] 3 6 n_0_0_0_8_2_3)
      (t_0_0_0_8_2)))))

theorem t_0_0_0_8_3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_8_3 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 3] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 3] 0 6 n_0_0_0_8_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 3] 1 6 n_0_0_0_8_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 3] 2 6 n_0_0_0_8_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 3] 3 6 n_0_0_0_8_3_3)
      (t_0_0_0_8_3)))))

theorem t_0_0_0_8_4 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_8_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 8, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 4] 0 6 n_0_0_0_8_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 4] 1 6 n_0_0_0_8_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 4] 2 6 n_0_0_0_8_4_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8, 4] 3 6 n_0_0_0_8_4_3)
      (t_0_0_0_8_4)))))

theorem t_0_0_0_9_0 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_9_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 0] 0 6 n_0_0_0_9_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 0] 1 6 n_0_0_0_9_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 0] 2 6 n_0_0_0_9_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 0] 3 6 n_0_0_0_9_0_3)
      (t_0_0_0_9_0)))))

theorem t_0_0_0_9_1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_9_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 1] 0 6 n_0_0_0_9_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 1] 1 6 n_0_0_0_9_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 1] 2 6 n_0_0_0_9_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 1] 3 6 n_0_0_0_9_1_3)
      (t_0_0_0_9_1)))))

theorem t_0_0_0_9_2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_9_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 2] 0 6 n_0_0_0_9_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 2] 1 6 n_0_0_0_9_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 2] 2 6 n_0_0_0_9_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 2] 3 6 n_0_0_0_9_2_3)
      (t_0_0_0_9_2)))))

theorem t_0_0_0_9_3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_9_3 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 3] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 3] 0 6 n_0_0_0_9_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 3] 1 6 n_0_0_0_9_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 3] 2 6 n_0_0_0_9_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 3] 3 6 n_0_0_0_9_3_3)
      (t_0_0_0_9_3)))))

theorem t_0_0_0_9_4 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_9_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 0, 9, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 4] 0 6 n_0_0_0_9_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 4] 1 6 n_0_0_0_9_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 4] 2 6 n_0_0_0_9_4_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9, 4] 3 6 n_0_0_0_9_4_3)
      (t_0_0_0_9_4)))))

theorem c_0_0_1_2_0x4 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_2_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2, 0] 0 6 n_0_0_1_2_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2, 0] 1 6 n_0_0_1_2_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2, 0] 2 6 n_0_0_1_2_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2, 0] 3 6 n_0_0_1_2_0_3)
      (c_0_0_1_2_0x4)))))

theorem c_0_0_1_2_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_1x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 1])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_1x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 1])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_2_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_1_2_1x0
      (any_drop_split _ _ 1 1 c_0_0_1_2_1x1
      (any_drop_split _ _ 2 1 c_0_0_1_2_1x2
      (c_0_0_1_2_1x3))))

theorem c_0_0_1_2_2x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_2x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_2x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 2])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_2x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 2])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_2_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_1_2_2x0
      (any_drop_split _ _ 1 1 c_0_0_1_2_2x1
      (any_drop_split _ _ 2 1 c_0_0_1_2_2x2
      (c_0_0_1_2_2x3))))

theorem c_0_0_1_2_3x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_3x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_3x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 3])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_3x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 3])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_2_3 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 3] 6
    (any_drop_split _ _ 0 1 c_0_0_1_2_3x0
      (any_drop_split _ _ 1 1 c_0_0_1_2_3x1
      (any_drop_split _ _ 2 1 c_0_0_1_2_3x2
      (c_0_0_1_2_3x3))))

theorem c_0_0_1_2_4x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 4])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_4x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 4])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_4x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 4])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_4x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 4])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_2_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 2, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2, 4] 6
    (any_drop_split _ _ 0 1 c_0_0_1_2_4x0
      (any_drop_split _ _ 1 1 c_0_0_1_2_4x1
      (any_drop_split _ _ 2 1 c_0_0_1_2_4x2
      (c_0_0_1_2_4x3))))

theorem c_0_0_1_4_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_4_0x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_4_0x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_4_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 4, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_1_4_0x0
      (any_drop_split _ _ 1 1 c_0_0_1_4_0x1
      (c_0_0_1_4_0x2)))

theorem c_0_0_1_4_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_4_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 1])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_4_1x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 1])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_4_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 4, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_1_4_1x0
      (any_drop_split _ _ 1 2 c_0_0_1_4_1x1
      (c_0_0_1_4_1x2)))

theorem c_0_0_1_4_2x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_4_2x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_4_2x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_4_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 4, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 4, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_1_4_2x0
      (any_drop_split _ _ 1 1 c_0_0_1_4_2x1
      (c_0_0_1_4_2x2)))

theorem c_0_0_1_7_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_7_0x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 0])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_7_0x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 0])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_7_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 7, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_1_7_0x0
      (any_drop_split _ _ 1 2 c_0_0_1_7_0x1
      (c_0_0_1_7_0x2)))

theorem c_0_0_1_7_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_7_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_7_1x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_7_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 7, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_1_7_1x0
      (any_drop_split _ _ 1 1 c_0_0_1_7_1x1
      (c_0_0_1_7_1x2)))

theorem c_0_0_1_7_2x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_7_2x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_7_2x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_7_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 1, 7, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 7, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_1_7_2x0
      (any_drop_split _ _ 1 1 c_0_0_1_7_2x1
      (c_0_0_1_7_2x2)))

theorem c_0_0_2_2_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_2_0x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 0])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_2_0x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 0])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_2_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 2, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_2_2_0x0
      (any_drop_split _ _ 2 1 c_0_0_2_2_0x1
      (c_0_0_2_2_0x2)))

theorem c_0_0_2_2_3x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 3])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_2_3x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_2_3 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 2, 3] 6
    (any_drop_split _ _ 0 2 c_0_0_2_2_3x0
      (c_0_0_2_2_3x1))

theorem c_0_0_2_2_4x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 4])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_2_4x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 4])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_2_4x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 4])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_2_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 2, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 2, 4] 6
    (any_drop_split _ _ 0 1 c_0_0_2_2_4x0
      (any_drop_split _ _ 1 2 c_0_0_2_2_4x1
      (c_0_0_2_2_4x2)))

theorem c_0_0_2_4_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_0x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 0])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_0x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 0])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_0x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_4_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_2_4_0x0
      (any_drop_split _ _ 1 2 c_0_0_2_4_0x1
      (any_drop_split _ _ 3 1 c_0_0_2_4_0x2
      (c_0_0_2_4_0x3))))

theorem c_0_0_2_4_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 1])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_1x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 1])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_1x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_4_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_2_4_1x0
      (any_drop_split _ _ 1 2 c_0_0_2_4_1x1
      (any_drop_split _ _ 3 1 c_0_0_2_4_1x2
      (c_0_0_2_4_1x3))))

theorem c_0_0_2_4_2x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem t_0_0_2_4_2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2])).drop 6).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_4_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4, 2] 0 6 n_0_0_2_4_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4, 2] 1 6 n_0_0_2_4_2_1)
      (any_drop_split _ _ 2 2 c_0_0_2_4_2x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4, 2] 4 6 n_0_0_2_4_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4, 2] 5 6 n_0_0_2_4_2_5)
      (t_0_0_2_4_2))))))

theorem c_0_0_2_4_5x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 5])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_5x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 5])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_5x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 5])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_5x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 5])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_4_5 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 5]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 5] 6
    (any_drop_split _ _ 0 1 c_0_0_2_4_5x0
      (any_drop_split _ _ 1 1 c_0_0_2_4_5x1
      (any_drop_split _ _ 2 2 c_0_0_2_4_5x2
      (c_0_0_2_4_5x3))))

theorem c_0_0_2_4_6x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 6])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_6x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 6])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_6x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 6])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_4_6x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 6])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_4_6 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 4, 6]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4, 6] 6
    (any_drop_split _ _ 0 1 c_0_0_2_4_6x0
      (any_drop_split _ _ 1 1 c_0_0_2_4_6x1
      (any_drop_split _ _ 2 2 c_0_0_2_4_6x2
      (c_0_0_2_4_6x3))))

theorem c_0_0_2_8_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_8_0x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_8_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 8, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_2_8_0x0
      (c_0_0_2_8_0x1))

theorem c_0_0_2_8_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_8_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 1])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_8_1x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 1])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_8_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 8, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_2_8_1x0
      (any_drop_split _ _ 1 2 c_0_0_2_8_1x1
      (c_0_0_2_8_1x2)))

theorem c_0_0_2_8_4x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 4])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_8_4x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 4])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_8_4x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 4])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_8_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 2, 8, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 8, 4] 6
    (any_drop_split _ _ 0 1 c_0_0_2_8_4x0
      (any_drop_split _ _ 1 1 c_0_0_2_8_4x1
      (c_0_0_2_8_4x2)))

theorem c_0_0_3_0_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_0_0x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_0_0x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 0])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_0_0x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_0_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 0, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_3_0_0x0
      (any_drop_split _ _ 1 1 c_0_0_3_0_0x1
      (any_drop_split _ _ 2 2 c_0_0_3_0_0x2
      (c_0_0_3_0_0x3))))

theorem c_0_0_3_0_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 1])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_0_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 1])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_0_1x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_0_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 0, 1] 6
    (any_drop_split _ _ 0 2 c_0_0_3_0_1x0
      (any_drop_split _ _ 2 2 c_0_0_3_0_1x1
      (c_0_0_3_0_1x2)))

theorem c_0_0_3_0_2x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 2])).drop 0).take 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_0_2x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 2])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_0_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 0, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 0, 2] 6
    (any_drop_split _ _ 0 3 c_0_0_3_0_2x0
      (c_0_0_3_0_2x1))

theorem c_0_0_3_1_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 1, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_1_0x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 1, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_1_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 0, 3, 1, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 1, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_3_1_0x0
      (c_0_0_3_1_0x1))

theorem c_0_1_0_2_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_0x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 0])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_0x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 0])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_2_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 2, 0] 6
    (any_drop_split _ _ 0 2 c_0_1_0_2_0x0
      (any_drop_split _ _ 2 1 c_0_1_0_2_0x1
      (c_0_1_0_2_0x2)))

theorem c_0_1_0_2_3x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 3])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_3x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_2_3 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 2, 3] 6
    (any_drop_split _ _ 0 2 c_0_1_0_2_3x0
      (c_0_1_0_2_3x1))

theorem c_0_1_0_2_4x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 4])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_4x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 4])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_4x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 4])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_2_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 2, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 2, 4] 6
    (any_drop_split _ _ 0 1 c_0_1_0_2_4x0
      (any_drop_split _ _ 1 2 c_0_1_0_2_4x1
      (c_0_1_0_2_4x2)))

theorem c_0_1_0_5_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_0x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 0])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_0x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 0])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_0x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_5_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 0] 6
    (any_drop_split _ _ 0 1 c_0_1_0_5_0x0
      (any_drop_split _ _ 1 2 c_0_1_0_5_0x1
      (any_drop_split _ _ 3 1 c_0_1_0_5_0x2
      (c_0_1_0_5_0x3))))

theorem c_0_1_0_5_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 1])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_1x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 1])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_1x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_5_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 1] 6
    (any_drop_split _ _ 0 1 c_0_1_0_5_1x0
      (any_drop_split _ _ 1 2 c_0_1_0_5_1x1
      (any_drop_split _ _ 3 1 c_0_1_0_5_1x2
      (c_0_1_0_5_1x3))))

theorem c_0_1_0_5_2x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem t_0_1_0_5_2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2])).drop 6).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_5_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5, 2] 0 6 n_0_1_0_5_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5, 2] 1 6 n_0_1_0_5_2_1)
      (any_drop_split _ _ 2 2 c_0_1_0_5_2x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5, 2] 4 6 n_0_1_0_5_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5, 2] 5 6 n_0_1_0_5_2_5)
      (t_0_1_0_5_2))))))

theorem c_0_1_0_5_5x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 5])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_5x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 5])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_5x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 5])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_5x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 5])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_5_5 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 5]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 5] 6
    (any_drop_split _ _ 0 1 c_0_1_0_5_5x0
      (any_drop_split _ _ 1 1 c_0_1_0_5_5x1
      (any_drop_split _ _ 2 2 c_0_1_0_5_5x2
      (c_0_1_0_5_5x3))))

theorem c_0_1_0_5_6x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 6])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_6x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 6])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_6x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 6])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_6x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 6])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_5_6 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 5, 6]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5, 6] 6
    (any_drop_split _ _ 0 1 c_0_1_0_5_6x0
      (any_drop_split _ _ 1 1 c_0_1_0_5_6x1
      (any_drop_split _ _ 2 2 c_0_1_0_5_6x2
      (c_0_1_0_5_6x3))))

theorem c_0_1_0_8_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_8_0x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_8_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 8, 0] 6
    (any_drop_split _ _ 0 2 c_0_1_0_8_0x0
      (c_0_1_0_8_0x1))

theorem c_0_1_0_8_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_8_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 1])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_8_1x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 1])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_8_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 8, 1] 6
    (any_drop_split _ _ 0 1 c_0_1_0_8_1x0
      (any_drop_split _ _ 1 2 c_0_1_0_8_1x1
      (c_0_1_0_8_1x2)))

theorem c_0_1_0_8_4x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 4])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_8_4x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 4])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_8_4x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 4])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_8_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 0, 8, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 8, 4] 6
    (any_drop_split _ _ 0 1 c_0_1_0_8_4x0
      (any_drop_split _ _ 1 1 c_0_1_0_8_4x1
      (c_0_1_0_8_4x2)))

theorem c_0_1_1_0_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_0x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 0])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_0x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 0])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_0x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_0_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 0, 0] 6
    (any_drop_split _ _ 0 1 c_0_1_1_0_0x0
      (any_drop_split _ _ 1 1 c_0_1_1_0_0x1
      (any_drop_split _ _ 2 2 c_0_1_1_0_0x2
      (c_0_1_1_0_0x3))))

theorem c_0_1_1_0_1x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 1])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_1x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 1])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_1x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_0_1 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 0, 1] 6
    (any_drop_split _ _ 0 2 c_0_1_1_0_1x0
      (any_drop_split _ _ 2 2 c_0_1_1_0_1x1
      (c_0_1_1_0_1x2)))

theorem c_0_1_1_0_2x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 2])).drop 0).take 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_2x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 2])).drop 3).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_0_2 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 0, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 0, 2] 6
    (any_drop_split _ _ 0 3 c_0_1_1_0_2x0
      (c_0_1_1_0_2x1))

theorem c_0_1_1_2_0x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 2, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_0x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 2, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_0 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 1, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 2, 0] 6
    (any_drop_split _ _ 0 2 c_0_1_1_2_0x0
      (c_0_1_1_2_0x1))

theorem c_0_1_2_3_4x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 4])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_3_4x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 4])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_3_4x2 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 4])).drop 4).take 1).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_3_4x3 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 4])).drop 5).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_3_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 3, 4] 6
    (any_drop_split _ _ 0 2 c_0_1_2_3_4x0
      (any_drop_split _ _ 2 2 c_0_1_2_3_4x1
      (any_drop_split _ _ 4 1 c_0_1_2_3_4x2
      (c_0_1_2_3_4x3))))

theorem c_0_1_2_3_5x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 5])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_3_5x1 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 5])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_3_5x2 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 5])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_3_5 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 5]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 3, 5] 6
    (any_drop_split _ _ 0 2 c_0_1_2_3_5x0
      (any_drop_split _ _ 2 2 c_0_1_2_3_5x1
      (c_0_1_2_3_5x2)))

theorem c_0_1_2_3_6x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 6])).drop 0).take 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_3_6x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 6])).drop 4).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_3_6 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 3, 6]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 3, 6] 6
    (any_drop_split _ _ 0 4 c_0_1_2_3_6x0
      (c_0_1_2_3_6x1))

theorem c_0_1_2_7_4x0 :
    (((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 7, 4])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_7_4x1 :
    ((expand (spec2 0 3 4) 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 7, 4])).drop 2).any (dfsOpt (spec2 0 3 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_7_4 :
    dfsOpt (spec2 0 3 4) 7 5 (nodeAt (spec2 0 3 4) [0, 1, 2, 7, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 7, 4] 6
    (any_drop_split _ _ 0 2 c_0_1_2_7_4x0
      (c_0_1_2_7_4x1))

theorem t_0_0_0_10 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 0, 10])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_10 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 0, 10]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 10] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10] 0 7 n_0_0_0_10_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10] 1 7 n_0_0_0_10_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10] 2 7 n_0_0_0_10_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10] 3 7 n_0_0_0_10_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 10] 4 7 n_0_0_0_10_4)
      (t_0_0_0_10))))))

theorem t_0_0_0_8 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 0, 8])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_8 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 0, 8]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 8] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8] 0 7 n_0_0_0_8_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8] 1 7 n_0_0_0_8_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8] 2 7 n_0_0_0_8_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8] 3 7 n_0_0_0_8_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 8] 4 7 n_0_0_0_8_4)
      (t_0_0_0_8))))))

theorem t_0_0_0_9 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 0, 9])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_9 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 0, 9]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0, 9] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9] 0 7 n_0_0_0_9_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9] 1 7 n_0_0_0_9_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9] 2 7 n_0_0_0_9_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9] 3 7 n_0_0_0_9_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 0, 9] 4 7 n_0_0_0_9_4)
      (t_0_0_0_9))))))

theorem c_0_0_1_2x5 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 1, 2])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_2 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 1, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2] 0 7 n_0_0_1_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2] 1 7 n_0_0_1_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2] 2 7 n_0_0_1_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2] 3 7 n_0_0_1_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 2] 4 7 n_0_0_1_2_4)
      (c_0_0_1_2x5))))))

theorem c_0_0_1_4x3 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 1, 4])).drop 3).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_4 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 1, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 4] 0 7 n_0_0_1_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 4] 1 7 n_0_0_1_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 4] 2 7 n_0_0_1_4_2)
      (c_0_0_1_4x3))))

theorem c_0_0_1_7x3 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 1, 7])).drop 3).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_7 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 1, 7]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1, 7] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 7] 0 7 n_0_0_1_7_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 7] 1 7 n_0_0_1_7_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 1, 7] 2 7 n_0_0_1_7_2)
      (c_0_0_1_7x3))))

theorem c_0_0_2_2x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 2])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem t_0_0_2_2 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 2])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_2 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 2] 0 7 n_0_0_2_2_0)
      (any_drop_split _ _ 1 2 c_0_0_2_2x1
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 2] 3 7 n_0_0_2_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 2] 4 7 n_0_0_2_2_4)
      (t_0_0_2_2)))))

theorem c_0_0_2_4x3 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 4])).drop 3).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem t_0_0_2_4 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 4])).drop 7).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_4 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4] 0 7 n_0_0_2_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4] 1 7 n_0_0_2_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4] 2 7 n_0_0_2_4_2)
      (any_drop_split _ _ 3 2 c_0_0_2_4x3
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4] 5 7 n_0_0_2_4_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 4] 6 7 n_0_0_2_4_6)
      (t_0_0_2_4)))))))

theorem c_0_0_2_8x2 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 8])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem t_0_0_2_8 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 8])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_8 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 2, 8]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2, 8] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 8] 0 7 n_0_0_2_8_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 8] 1 7 n_0_0_2_8_1)
      (any_drop_split _ _ 2 2 c_0_0_2_8x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 2, 8] 4 7 n_0_0_2_8_4)
      (t_0_0_2_8)))))

theorem c_0_0_3_0x3 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 0])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_0x4 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 0])).drop 4).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_0x5 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 0])).drop 5).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_0x6 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 0])).drop 6).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_0 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 3, 0] 0 7 n_0_0_3_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 3, 0] 1 7 n_0_0_3_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 3, 0] 2 7 n_0_0_3_0_2)
      (any_drop_split _ _ 3 1 c_0_0_3_0x3
      (any_drop_split _ _ 4 1 c_0_0_3_0x4
      (any_drop_split _ _ 5 1 c_0_0_3_0x5
      (c_0_0_3_0x6)))))))

theorem c_0_0_3_1x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_1x2 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 1])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_1x3 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 1])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_1x4 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 1])).drop 4).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_1 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 3, 1] 0 7 n_0_0_3_1_0)
      (any_drop_split _ _ 1 1 c_0_0_3_1x1
      (any_drop_split _ _ 2 1 c_0_0_3_1x2
      (any_drop_split _ _ 3 1 c_0_0_3_1x3
      (c_0_0_3_1x4)))))

theorem c_0_0_3_2x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 2])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_2x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_2 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 2] 7
    (any_drop_split _ _ 0 2 c_0_0_3_2x0
      (c_0_0_3_2x1))

theorem c_0_0_3_3x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 3])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_3x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_3 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 3] 7
    (any_drop_split _ _ 0 2 c_0_0_3_3x0
      (c_0_0_3_3x1))

theorem c_0_0_3_4x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 4])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_4x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 4])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_4 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 4] 7
    (any_drop_split _ _ 0 2 c_0_0_3_4x0
      (c_0_0_3_4x1))

theorem c_0_0_3_6x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 6])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_6x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 6])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_6x2 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 6])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_6 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 6]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 6] 7
    (any_drop_split _ _ 0 1 c_0_0_3_6x0
      (any_drop_split _ _ 1 1 c_0_0_3_6x1
      (c_0_0_3_6x2)))

theorem c_0_0_3_7x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 7])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_7x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 7])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_7x2 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 7])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_7 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 0, 3, 7]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3, 7] 7
    (any_drop_split _ _ 0 1 c_0_0_3_7x0
      (any_drop_split _ _ 1 1 c_0_0_3_7x1
      (c_0_0_3_7x2)))

theorem c_0_1_0_2x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 2])).drop 1).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem t_0_1_0_2 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 2])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_2 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 2] 0 7 n_0_1_0_2_0)
      (any_drop_split _ _ 1 2 c_0_1_0_2x1
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 2] 3 7 n_0_1_0_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 2] 4 7 n_0_1_0_2_4)
      (t_0_1_0_2)))))

theorem c_0_1_0_5x3 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 5])).drop 3).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem t_0_1_0_5 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 5])).drop 7).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_5 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 5]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5] 0 7 n_0_1_0_5_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5] 1 7 n_0_1_0_5_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5] 2 7 n_0_1_0_5_2)
      (any_drop_split _ _ 3 2 c_0_1_0_5x3
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5] 5 7 n_0_1_0_5_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 5] 6 7 n_0_1_0_5_6)
      (t_0_1_0_5)))))))

theorem c_0_1_0_8x2 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 8])).drop 2).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem t_0_1_0_8 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 8])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_8 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 0, 8]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0, 8] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 8] 0 7 n_0_1_0_8_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 8] 1 7 n_0_1_0_8_1)
      (any_drop_split _ _ 2 2 c_0_1_0_8x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 1, 0, 8] 4 7 n_0_1_0_8_4)
      (t_0_1_0_8)))))

theorem c_0_1_1_0x3 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 0])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_0x4 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 0])).drop 4).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_0x5 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 0])).drop 5).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_0x6 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 0])).drop 6).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_0 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1, 1, 0] 0 7 n_0_1_1_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 1, 1, 0] 1 7 n_0_1_1_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 1, 1, 0] 2 7 n_0_1_1_0_2)
      (any_drop_split _ _ 3 1 c_0_1_1_0x3
      (any_drop_split _ _ 4 1 c_0_1_1_0x4
      (any_drop_split _ _ 5 1 c_0_1_1_0x5
      (c_0_1_1_0x6)))))))

theorem c_0_1_1_1x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 1])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_1x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_1 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 1] 7
    (any_drop_split _ _ 0 2 c_0_1_1_1x0
      (c_0_1_1_1x1))

theorem c_0_1_1_2x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_2x2 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 2])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_2x3 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 2])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_2x4 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 2])).drop 4).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_2 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1, 1, 2] 0 7 n_0_1_1_2_0)
      (any_drop_split _ _ 1 1 c_0_1_1_2x1
      (any_drop_split _ _ 2 1 c_0_1_1_2x2
      (any_drop_split _ _ 3 1 c_0_1_1_2x3
      (c_0_1_1_2x4)))))

theorem c_0_1_1_3x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 3])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_3x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 3])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_3 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 3] 7
    (any_drop_split _ _ 0 2 c_0_1_1_3x0
      (c_0_1_1_3x1))

theorem c_0_1_1_4x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 4])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_4x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 4])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_4x2 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 4])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_4 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 4] 7
    (any_drop_split _ _ 0 1 c_0_1_1_4x0
      (any_drop_split _ _ 1 1 c_0_1_1_4x1
      (c_0_1_1_4x2)))

theorem c_0_1_1_5x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 5])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_5x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 5])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_5 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 5]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 5] 7
    (any_drop_split _ _ 0 2 c_0_1_1_5x0
      (c_0_1_1_5x1))

theorem c_0_1_1_7x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 7])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_7x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 7])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_7x2 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 7])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_7 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 1, 7]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1, 7] 7
    (any_drop_split _ _ 0 1 c_0_1_1_7x0
      (any_drop_split _ _ 1 1 c_0_1_1_7x1
      (c_0_1_1_7x2)))

theorem c_0_1_2_0x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_0x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 0])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_0 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 0] 7
    (any_drop_split _ _ 0 2 c_0_1_2_0x0
      (c_0_1_2_0x1))

theorem c_0_1_2_1x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 1])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_1x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 1])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_1x2 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 1])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_1 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 1] 7
    (any_drop_split _ _ 0 1 c_0_1_2_1x0
      (any_drop_split _ _ 1 1 c_0_1_2_1x1
      (c_0_1_2_1x2)))

theorem c_0_1_2_2x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 2])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_2x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 2])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_2x2 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 2])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_2 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 2] 7
    (any_drop_split _ _ 0 1 c_0_1_2_2x0
      (any_drop_split _ _ 1 1 c_0_1_2_2x1
      (c_0_1_2_2x2)))

theorem c_0_1_2_3x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 3])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_3x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 3])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_3x2 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 3])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_3x3 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 3])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem t_0_1_2_3 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 3])).drop 7).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_3 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 3] 7
    (any_drop_split _ _ 0 1 c_0_1_2_3x0
      (any_drop_split _ _ 1 1 c_0_1_2_3x1
      (any_drop_split _ _ 2 1 c_0_1_2_3x2
      (any_drop_split _ _ 3 1 c_0_1_2_3x3
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 1, 2, 3] 4 7 n_0_1_2_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 3 4) [0, 1, 2, 3] 5 7 n_0_1_2_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 0 3 4) [0, 1, 2, 3] 6 7 n_0_1_2_3_6)
      (t_0_1_2_3))))))))

theorem c_0_1_2_4x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 4])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_4x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 4])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_4 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 4]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 4] 7
    (any_drop_split _ _ 0 2 c_0_1_2_4x0
      (c_0_1_2_4x1))

theorem c_0_1_2_5x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 5])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_5x1 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 5])).drop 2).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_5 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 5]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 5] 7
    (any_drop_split _ _ 0 2 c_0_1_2_5x0
      (c_0_1_2_5x1))

theorem c_0_1_2_7x0 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 7])).drop 0).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_7x1 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 7])).drop 1).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_7x2 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 7])).drop 2).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_7x3 :
    (((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 7])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem t_0_1_2_7 :
    ((expand (spec2 0 3 4) 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 7])).drop 5).any (dfsOpt (spec2 0 3 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_7 :
    dfsOpt (spec2 0 3 4) 8 4 (nodeAt (spec2 0 3 4) [0, 1, 2, 7]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2, 7] 7
    (any_drop_split _ _ 0 1 c_0_1_2_7x0
      (any_drop_split _ _ 1 1 c_0_1_2_7x1
      (any_drop_split _ _ 2 1 c_0_1_2_7x2
      (any_drop_split _ _ 3 1 c_0_1_2_7x3
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 1, 2, 7] 4 7 n_0_1_2_7_4)
      (t_0_1_2_7))))))

theorem c_0_0_0x0 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 0])).drop 0).take 8).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem t_0_0_0 :
    ((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 0])).drop 11).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec2 0 3 4) 9 3 (nodeAt (spec2 0 3 4) [0, 0, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 0] 8
    (any_drop_split _ _ 0 8 c_0_0_0x0
      (any_drop_split _ _ 8 1 (heavy_step (spec2 0 3 4) [0, 0, 0] 8 8 n_0_0_0_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec2 0 3 4) [0, 0, 0] 9 8 n_0_0_0_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec2 0 3 4) [0, 0, 0] 10 8 n_0_0_0_10)
      (t_0_0_0)))))

theorem c_0_0_1x0 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 1])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 1])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 1])).drop 5).take 2).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem c_0_0_1x6 :
    ((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 1])).drop 8).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec2 0 3 4) 9 3 (nodeAt (spec2 0 3 4) [0, 0, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 1] 8
    (any_drop_split _ _ 0 2 c_0_0_1x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 1] 2 8 n_0_0_1_2)
      (any_drop_split _ _ 3 1 c_0_0_1x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 1] 4 8 n_0_0_1_4)
      (any_drop_split _ _ 5 2 c_0_0_1x4
      (any_drop_split _ _ 7 1 (heavy_step (spec2 0 3 4) [0, 0, 1] 7 8 n_0_0_1_7)
      (c_0_0_1x6)))))))

theorem c_0_0_2x0 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 2])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 2])).drop 3).take 1).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem c_0_0_2x4 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 2])).drop 5).take 3).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem t_0_0_2 :
    ((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 2])).drop 9).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (spec2 0 3 4) 9 3 (nodeAt (spec2 0 3 4) [0, 0, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 2] 8
    (any_drop_split _ _ 0 2 c_0_0_2x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 2] 2 8 n_0_0_2_2)
      (any_drop_split _ _ 3 1 c_0_0_2x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 2] 4 8 n_0_0_2_4)
      (any_drop_split _ _ 5 3 c_0_0_2x4
      (any_drop_split _ _ 8 1 (heavy_step (spec2 0 3 4) [0, 0, 2] 8 8 n_0_0_2_8)
      (t_0_0_2)))))))

theorem c_0_0_3x5 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 3])).drop 5).take 1).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem t_0_0_3 :
    ((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 0, 3])).drop 8).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (spec2 0 3 4) 9 3 (nodeAt (spec2 0 3 4) [0, 0, 3]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0, 3] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0, 3] 0 8 n_0_0_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0, 3] 1 8 n_0_0_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0, 3] 2 8 n_0_0_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0, 3] 3 8 n_0_0_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 0, 3] 4 8 n_0_0_3_4)
      (any_drop_split _ _ 5 1 c_0_0_3x5
      (any_drop_split _ _ 6 1 (heavy_step (spec2 0 3 4) [0, 0, 3] 6 8 n_0_0_3_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec2 0 3 4) [0, 0, 3] 7 8 n_0_0_3_7)
      (t_0_0_3)))))))))

theorem c_0_1_0x0 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 1, 0])).drop 0).take 2).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 1, 0])).drop 3).take 2).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 1, 0])).drop 6).take 2).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem t_0_1_0 :
    ((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 1, 0])).drop 9).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (spec2 0 3 4) 9 3 (nodeAt (spec2 0 3 4) [0, 1, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 0] 8
    (any_drop_split _ _ 0 2 c_0_1_0x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 1, 0] 2 8 n_0_1_0_2)
      (any_drop_split _ _ 3 2 c_0_1_0x2
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 3 4) [0, 1, 0] 5 8 n_0_1_0_5)
      (any_drop_split _ _ 6 2 c_0_1_0x4
      (any_drop_split _ _ 8 1 (heavy_step (spec2 0 3 4) [0, 1, 0] 8 8 n_0_1_0_8)
      (t_0_1_0)))))))

theorem c_0_1_1x6 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 1, 1])).drop 6).take 1).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem t_0_1_1 :
    ((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 1, 1])).drop 8).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec2 0 3 4) 9 3 (nodeAt (spec2 0 3 4) [0, 1, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1, 1] 0 8 n_0_1_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 1, 1] 1 8 n_0_1_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 1, 1] 2 8 n_0_1_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 1, 1] 3 8 n_0_1_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 1, 1] 4 8 n_0_1_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 3 4) [0, 1, 1] 5 8 n_0_1_1_5)
      (any_drop_split _ _ 6 1 c_0_1_1x6
      (any_drop_split _ _ 7 1 (heavy_step (spec2 0 3 4) [0, 1, 1] 7 8 n_0_1_1_7)
      (t_0_1_1)))))))))

theorem c_0_1_2x6 :
    (((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 1, 2])).drop 6).take 1).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem t_0_1_2 :
    ((expand (spec2 0 3 4) 3 (nodeAt (spec2 0 3 4) [0, 1, 2])).drop 8).any (dfsOpt (spec2 0 3 4) 8 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (spec2 0 3 4) 9 3 (nodeAt (spec2 0 3 4) [0, 1, 2]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1, 2] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1, 2] 0 8 n_0_1_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 1, 2] 1 8 n_0_1_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 1, 2] 2 8 n_0_1_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 1, 2] 3 8 n_0_1_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 3 4) [0, 1, 2] 4 8 n_0_1_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 3 4) [0, 1, 2] 5 8 n_0_1_2_5)
      (any_drop_split _ _ 6 1 c_0_1_2x6
      (any_drop_split _ _ 7 1 (heavy_step (spec2 0 3 4) [0, 1, 2] 7 8 n_0_1_2_7)
      (t_0_1_2)))))))))

theorem t_0_0 :
    ((expand (spec2 0 3 4) 2 (nodeAt (spec2 0 3 4) [0, 0])).drop 4).any (dfsOpt (spec2 0 3 4) 9 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec2 0 3 4) 10 2 (nodeAt (spec2 0 3 4) [0, 0]) = false :=
  node_of_kids (spec2 0 3 4) [0, 0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 0] 0 9 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 0] 1 9 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 0] 2 9 n_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 3 4) [0, 0] 3 9 n_0_0_3)
      (t_0_0)))))

theorem t_0_1 :
    ((expand (spec2 0 3 4) 2 (nodeAt (spec2 0 3 4) [0, 1])).drop 3).any (dfsOpt (spec2 0 3 4) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec2 0 3 4) 10 2 (nodeAt (spec2 0 3 4) [0, 1]) = false :=
  node_of_kids (spec2 0 3 4) [0, 1] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0, 1] 0 9 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0, 1] 1 9 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 3 4) [0, 1] 2 9 n_0_1_2)
      (t_0_1))))

theorem t_0 :
    ((expand (spec2 0 3 4) 1 (nodeAt (spec2 0 3 4) [0])).drop 2).any (dfsOpt (spec2 0 3 4) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec2 0 3 4) 11 1 (nodeAt (spec2 0 3 4) [0]) = false :=
  node_of_kids (spec2 0 3 4) [0] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [0] 0 10 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 3 4) [0] 1 10 n_0_1)
      (t_0)))

theorem t :
    ((expand (spec2 0 3 4) 0 (nodeAt (spec2 0 3 4) [])).drop 1).any (dfsOpt (spec2 0 3 4) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec2 0 3 4) 12 0 (nodeAt (spec2 0 3 4) []) = false :=
  node_of_kids (spec2 0 3 4) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 3 4) [] 0 11 n_0)
      (t))

theorem search : dfs (spec2 0 3 4) 12 0 init = false :=
  dfs_of_root _ _ n

end Pattern034

end SevenGram

end Conway99
