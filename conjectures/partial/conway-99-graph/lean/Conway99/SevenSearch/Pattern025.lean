module

public import Conway99.SevenSearch.Pattern034

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Pattern025

open GramSearch

theorem c_0_0_0_0_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 0, 0])).drop 0).take 6).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 0, 0])).drop 6).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 0, 0, 0] 5
    (any_drop_split _ _ 0 6 c_0_0_0_0_0_0x0
      (c_0_0_0_0_0_0x1))

theorem c_0_0_0_0_1_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 1, 0])).drop 0).take 6).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 1, 0])).drop 6).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 0, 1, 0] 5
    (any_drop_split _ _ 0 6 c_0_0_0_0_1_0x0
      (c_0_0_0_0_1_0x1))

theorem c_0_0_0_1_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 1, 0, 0])).drop 0).take 6).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_1_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 1, 0, 0])).drop 6).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_1_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 1, 0, 0] 5
    (any_drop_split _ _ 0 6 c_0_0_0_1_0_0x0
      (c_0_0_0_1_0_0x1))

theorem c_0_0_1_0_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_0_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_0_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_1_0_0_0x0
      (c_0_0_1_0_0_0x1))

theorem c_0_0_1_0_1_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 1, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_0_1_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 1, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_0_1_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0, 1, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_1_0_1_0x0
      (c_0_0_1_0_1_0x1))

theorem c_0_0_1_2_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_2_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_2_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 2, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_1_2_0_0x0
      (c_0_0_1_2_0_0x1))

theorem c_0_0_1_2_2_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 2, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_2_2_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 2, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_2_2_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 2, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 2, 2, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_1_2_2_0x0
      (c_0_0_1_2_2_0x1))

theorem c_0_0_1_3_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_3_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_3_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 3, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_1_3_0_0x0
      (c_0_0_1_3_0_0x1))

theorem c_0_0_1_3_1_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 1, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_3_1_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 1, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_3_1_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 3, 1, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_1_3_1_0x0
      (c_0_0_1_3_1_0x1))

theorem c_0_0_2_0_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_0_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_0_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 0, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_2_0_0_0x0
      (c_0_0_2_0_0_0x1))

theorem c_0_0_2_0_2_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 2, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_0_2_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 2, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_0_2_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 2, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 0, 2, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_2_0_2_0x0
      (c_0_0_2_0_2_0x1))

theorem c_0_0_2_1_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_1_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_1_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 1, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_2_1_0_0x0
      (c_0_0_2_1_0_0x1))

theorem c_0_0_2_1_1_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 1, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_1_1_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 1, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_1_1_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 1, 1, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_2_1_1_0x0
      (c_0_0_2_1_1_0x1))

theorem c_0_0_2_3_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_3_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_3_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_2_3_0_0x0
      (c_0_0_2_3_0_0x1))

theorem c_0_0_2_3_1_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 1, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_3_1_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 1, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_3_1_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3, 1, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_2_3_1_0x0
      (c_0_0_2_3_1_0x1))

theorem c_0_0_3_0_0_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_0_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 0])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_0_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 0, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_0_0x0
      (c_0_0_3_0_0_0x1))

theorem c_0_0_3_0_0_1x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_0_1x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 1])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_0_1 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 0, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_0_1x0
      (c_0_0_3_0_0_1x1))

theorem c_0_0_3_0_0_2x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_0_2x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 2])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_0_2 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 0, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_0_2x0
      (c_0_0_3_0_0_2x1))

theorem c_0_0_3_0_1_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_1_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 0])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_1_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 1, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_1_0x0
      (c_0_0_3_0_1_0x1))

theorem c_0_0_3_0_1_1x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_1_1x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 1])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_1_1 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 1, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_1_1x0
      (c_0_0_3_0_1_1x1))

theorem c_0_0_3_0_1_2x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_1_2x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 2])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_1_2 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 1, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_1_2x0
      (c_0_0_3_0_1_2x1))

theorem c_0_0_3_0_2_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_2_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 0])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_2_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 2, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_2_0x0
      (c_0_0_3_0_2_0x1))

theorem c_0_0_3_0_2_1x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_2_1x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 1])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_2_1 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 2, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_2_1x0
      (c_0_0_3_0_2_1x1))

theorem c_0_0_3_0_2_2x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_2_2x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 2])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_2_2 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 2, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_2_2x0
      (c_0_0_3_0_2_2x1))

theorem c_0_0_3_0_3_0x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_3_0x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 0])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_3_0 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 3, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_3_0x0
      (c_0_0_3_0_3_0x1))

theorem c_0_0_3_0_3_1x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_3_1x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 1])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_3_1 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 3, 1] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_3_1x0
      (c_0_0_3_0_3_1x1))

theorem c_0_0_3_0_3_2x0 :
    (((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_3_2x1 :
    ((expand (spec2 0 2 5) 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 2])).drop 1).any (dfsOpt (spec2 0 2 5) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_3_2 :
    dfsOpt (spec2 0 2 5) 6 6 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 3, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_3_0_3_2x0
      (c_0_0_3_0_3_2x1))

theorem c_0_0_0_0_0x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 0])).drop 1).take 5).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 0])).drop 6).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 0, 0, 0] 0 6 n_0_0_0_0_0_0)
      (any_drop_split _ _ 1 5 c_0_0_0_0_0x1
      (c_0_0_0_0_0x2)))

theorem c_0_0_0_0_1x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 1])).drop 1).take 5).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 1])).drop 6).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 0, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 0, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 0, 0, 1] 0 6 n_0_0_0_0_1_0)
      (any_drop_split _ _ 1 5 c_0_0_0_0_1x1
      (c_0_0_0_0_1x2)))

theorem c_0_0_0_1_0x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 1, 0])).drop 1).take 5).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 1, 0])).drop 6).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 0, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 1, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 0, 1, 0] 0 6 n_0_0_0_1_0_0)
      (any_drop_split _ _ 1 5 c_0_0_0_1_0x1
      (c_0_0_0_1_0x2)))

theorem c_0_0_1_0_0x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 0])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_0x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 0, 0] 0 6 n_0_0_1_0_0_0)
      (any_drop_split _ _ 1 2 c_0_0_1_0_0x1
      (c_0_0_1_0_0x2)))

theorem c_0_0_1_0_1x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 1])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_1x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 1])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 0, 1] 0 6 n_0_0_1_0_1_0)
      (any_drop_split _ _ 1 2 c_0_0_1_0_1x1
      (c_0_0_1_0_1x2)))

theorem c_0_0_1_0_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 2])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_2x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 2])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0, 2] 6
    (any_drop_split _ _ 0 2 c_0_0_1_0_2x0
      (c_0_0_1_0_2x1))

theorem c_0_0_1_0_3x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 3])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_3x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 3])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0, 3] 6
    (any_drop_split _ _ 0 2 c_0_0_1_0_3x0
      (c_0_0_1_0_3x1))

theorem c_0_0_1_0_4x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 4])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_4x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 4])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_4 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 4]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0, 4] 6
    (any_drop_split _ _ 0 2 c_0_0_1_0_4x0
      (c_0_0_1_0_4x1))

theorem c_0_0_1_0_5x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 5])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_5x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 5])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_5 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 0, 5]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0, 5] 6
    (any_drop_split _ _ 0 2 c_0_0_1_0_5x0
      (c_0_0_1_0_5x1))

theorem c_0_0_1_2_0x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 0])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_0x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_2_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 2, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 2, 0] 0 6 n_0_0_1_2_0_0)
      (any_drop_split _ _ 1 2 c_0_0_1_2_0x1
      (c_0_0_1_2_0x2)))

theorem c_0_0_1_2_2x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 2])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_2x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 2])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_2_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 2, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 2, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 2, 2] 0 6 n_0_0_1_2_2_0)
      (any_drop_split _ _ 1 2 c_0_0_1_2_2x1
      (c_0_0_1_2_2x2)))

theorem c_0_0_1_3_0x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 0])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_0x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_3_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 3, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 3, 0] 0 6 n_0_0_1_3_0_0)
      (any_drop_split _ _ 1 2 c_0_0_1_3_0x1
      (c_0_0_1_3_0x2)))

theorem c_0_0_1_3_1x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 1])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_1x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 1])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_3_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 1, 3, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 3, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 3, 1] 0 6 n_0_0_1_3_1_0)
      (any_drop_split _ _ 1 2 c_0_0_1_3_1x1
      (c_0_0_1_3_1x2)))

theorem c_0_0_2_0_0x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 0])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_0_0x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_0_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 0, 0] 0 6 n_0_0_2_0_0_0)
      (any_drop_split _ _ 1 2 c_0_0_2_0_0x1
      (c_0_0_2_0_0x2)))

theorem c_0_0_2_0_2x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 2])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 2])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_0_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 0, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 0, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 0, 2] 0 6 n_0_0_2_0_2_0)
      (any_drop_split _ _ 1 2 c_0_0_2_0_2x1
      (c_0_0_2_0_2x2)))

theorem c_0_0_2_1_0x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 0])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_1_0x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_1_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 1, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 1, 0] 0 6 n_0_0_2_1_0_0)
      (any_drop_split _ _ 1 2 c_0_0_2_1_0x1
      (c_0_0_2_1_0x2)))

theorem c_0_0_2_1_1x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 1])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_1_1x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 1])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_1_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 1, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 1, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 1, 1] 0 6 n_0_0_2_1_1_0)
      (any_drop_split _ _ 1 2 c_0_0_2_1_1x1
      (c_0_0_2_1_1x2)))

theorem c_0_0_2_3_0x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 0])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_3_0x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_3_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 3, 0] 0 6 n_0_0_2_3_0_0)
      (any_drop_split _ _ 1 2 c_0_0_2_3_0x1
      (c_0_0_2_3_0x2)))

theorem c_0_0_2_3_1x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 1])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_3_1x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 1])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_3_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 3, 1] 0 6 n_0_0_2_3_1_0)
      (any_drop_split _ _ 1 2 c_0_0_2_3_1x1
      (c_0_0_2_3_1x2)))

theorem c_0_0_2_3_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 2])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_3_2x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 2])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_3_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3, 2] 6
    (any_drop_split _ _ 0 2 c_0_0_2_3_2x0
      (c_0_0_2_3_2x1))

theorem c_0_0_2_3_3x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 3])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_3_3x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 3])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_3_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3, 3] 6
    (any_drop_split _ _ 0 2 c_0_0_2_3_3x0
      (c_0_0_2_3_3x1))

theorem c_0_0_2_3_4x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 4])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_3_4x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 4])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_3_4 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 4]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3, 4] 6
    (any_drop_split _ _ 0 2 c_0_0_2_3_4x0
      (c_0_0_2_3_4x1))

theorem c_0_0_2_3_5x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 5])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_2_3_5x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 5])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_3_5 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 2, 3, 5]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3, 5] 6
    (any_drop_split _ _ 0 2 c_0_0_2_3_5x0
      (c_0_0_2_3_5x1))

theorem t_0_0_3_0_0 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_0_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 0] 0 6 n_0_0_3_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 0] 1 6 n_0_0_3_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 0] 2 6 n_0_0_3_0_0_2)
      (t_0_0_3_0_0))))

theorem t_0_0_3_0_1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_0_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 1] 0 6 n_0_0_3_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 1] 1 6 n_0_0_3_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 1] 2 6 n_0_0_3_0_1_2)
      (t_0_0_3_0_1))))

theorem t_0_0_3_0_2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_0_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 2] 0 6 n_0_0_3_0_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 2] 1 6 n_0_0_3_0_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 2] 2 6 n_0_0_3_0_2_2)
      (t_0_0_3_0_2))))

theorem t_0_0_3_0_3 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_0_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 0, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0, 3] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 3] 0 6 n_0_0_3_0_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 3] 1 6 n_0_0_3_0_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0, 3] 2 6 n_0_0_3_0_3_2)
      (t_0_0_3_0_3))))

theorem c_0_0_3_3_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_3_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 0])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_3_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 3, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_3_3_0x0
      (c_0_0_3_3_0x1))

theorem c_0_0_3_3_1x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_3_1x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 1])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_3_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 3, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_3_3_1x0
      (c_0_0_3_3_1x1))

theorem c_0_0_3_3_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_3_2x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 2])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_3_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 3, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 3, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_3_3_2x0
      (c_0_0_3_3_2x1))

theorem c_0_0_3_4_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_4_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 0])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_4_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 4, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_3_4_0x0
      (c_0_0_3_4_0x1))

theorem c_0_0_3_4_1x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_4_1x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 1])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_4_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 4, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_3_4_1x0
      (c_0_0_3_4_1x1))

theorem c_0_0_3_4_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_4_2x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 2])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_4_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 4, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 4, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_3_4_2x0
      (c_0_0_3_4_2x1))

theorem c_0_0_3_5_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_5_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 0])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_5_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 5, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_3_5_0x0
      (c_0_0_3_5_0x1))

theorem c_0_0_3_5_1x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_5_1x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 1])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_5_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 5, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_3_5_1x0
      (c_0_0_3_5_1x1))

theorem c_0_0_3_5_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_5_2x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 2])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_5_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 5, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 5, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_3_5_2x0
      (c_0_0_3_5_2x1))

theorem c_0_0_3_6_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_6_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 0])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_6_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 6, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_3_6_0x0
      (c_0_0_3_6_0x1))

theorem c_0_0_3_6_1x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_6_1x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 1])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_6_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 6, 1] 6
    (any_drop_split _ _ 0 1 c_0_0_3_6_1x0
      (c_0_0_3_6_1x1))

theorem c_0_0_3_6_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_6_2x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 2])).drop 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_6_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 0, 3, 6, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 6, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_3_6_2x0
      (c_0_0_3_6_2x1))

theorem c_0_1_0_0_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 0, 2])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_0_2x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 0, 2])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_0_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 0, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 0, 2] 6
    (any_drop_split _ _ 0 3 c_0_1_0_0_2x0
      (c_0_1_0_0_2x1))

theorem c_0_1_0_0_3x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 0, 3])).drop 0).take 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_0_3x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 0, 3])).drop 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_0_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 0, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 0, 3] 6
    (any_drop_split _ _ 0 4 c_0_1_0_0_3x0
      (c_0_1_0_0_3x1))

theorem c_0_1_0_5_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 5, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 5, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_5_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 5, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 5, 0] 6
    (any_drop_split _ _ 0 3 c_0_1_0_5_0x0
      (c_0_1_0_5_0x1))

theorem c_0_1_0_5_3x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 5, 3])).drop 0).take 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_5_3x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 5, 3])).drop 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_5_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 5, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 5, 3] 6
    (any_drop_split _ _ 0 4 c_0_1_0_5_3x0
      (c_0_1_0_5_3x1))

theorem c_0_1_0_6_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 6, 0])).drop 0).take 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_6_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 6, 0])).drop 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_6_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 6, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 6, 0] 6
    (any_drop_split _ _ 0 4 c_0_1_0_6_0x0
      (c_0_1_0_6_0x1))

theorem c_0_1_0_6_5x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 6, 5])).drop 0).take 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_6_5x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 6, 5])).drop 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_6_5 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 0, 6, 5]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 6, 5] 6
    (any_drop_split _ _ 0 4 c_0_1_0_6_5x0
      (c_0_1_0_6_5x1))

theorem c_0_1_2_1_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 1, 0])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_1_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 1, 0])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_1_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 1, 0] 6
    (any_drop_split _ _ 0 3 c_0_1_2_1_0x0
      (c_0_1_2_1_0x1))

theorem c_0_1_2_1_3x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 1, 3])).drop 0).take 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_1_3x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 1, 3])).drop 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_1_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 1, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 1, 3] 6
    (any_drop_split _ _ 0 4 c_0_1_2_1_3x0
      (c_0_1_2_1_3x1))

theorem c_0_1_2_2_1x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 2, 1])).drop 0).take 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_2_1x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 2, 1])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_2_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 2, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 2, 1] 6
    (any_drop_split _ _ 0 3 c_0_1_2_2_1x0
      (c_0_1_2_2_1x1))

theorem c_0_1_2_2_4x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 2, 4])).drop 0).take 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_2_4x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 2, 4])).drop 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_2_4 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 2, 4]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 2, 4] 6
    (any_drop_split _ _ 0 4 c_0_1_2_2_4x0
      (c_0_1_2_2_4x1))

theorem c_0_1_2_5_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 5, 0])).drop 0).take 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_5_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 5, 0])).drop 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_5_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 5, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 5, 0] 6
    (any_drop_split _ _ 0 4 c_0_1_2_5_0x0
      (c_0_1_2_5_0x1))

theorem c_0_1_2_5_1x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 5, 1])).drop 0).take 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_5_1x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 5, 1])).drop 4).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_5_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 2, 5, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 5, 1] 6
    (any_drop_split _ _ 0 4 c_0_1_2_5_1x0
      (c_0_1_2_5_1x1))

theorem c_0_1_3_2_0x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 0])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_0x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 0])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_2_0 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 2, 0] 6
    (any_drop_split _ _ 0 2 c_0_1_3_2_0x0
      (c_0_1_3_2_0x1))

theorem c_0_1_3_2_1x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 1])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_1x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 1])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_2_1 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 2, 1] 6
    (any_drop_split _ _ 0 2 c_0_1_3_2_1x0
      (c_0_1_3_2_1x1))

theorem c_0_1_3_2_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 2])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_2x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 2])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_2x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 2])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_2_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 2, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_3_2_2x0
      (any_drop_split _ _ 2 1 c_0_1_3_2_2x1
      (c_0_1_3_2_2x2)))

theorem c_0_1_3_2_3x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 3])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_3x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 3])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_3x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 3])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_2_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 2, 3] 6
    (any_drop_split _ _ 0 2 c_0_1_3_2_3x0
      (any_drop_split _ _ 2 1 c_0_1_3_2_3x1
      (c_0_1_3_2_3x2)))

theorem c_0_1_3_2_4x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 4])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_4x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 4])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_2_4 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 4]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 2, 4] 6
    (any_drop_split _ _ 0 2 c_0_1_3_2_4x0
      (c_0_1_3_2_4x1))

theorem c_0_1_3_2_5x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 5])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_5x1 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 5])).drop 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_2_5 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 2, 5]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 2, 5] 6
    (any_drop_split _ _ 0 2 c_0_1_3_2_5x0
      (c_0_1_3_2_5x1))

theorem c_0_1_3_3_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 3, 2])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_3_2x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 3, 2])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_3_2x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 3, 2])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_3_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 3, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 3, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_3_3_2x0
      (any_drop_split _ _ 2 1 c_0_1_3_3_2x1
      (c_0_1_3_3_2x2)))

theorem c_0_1_3_3_3x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 3, 3])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_3_3x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 3, 3])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_3_3x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 3, 3])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_3_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 3, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 3, 3] 6
    (any_drop_split _ _ 0 2 c_0_1_3_3_3x0
      (any_drop_split _ _ 2 1 c_0_1_3_3_3x1
      (c_0_1_3_3_3x2)))

theorem c_0_1_3_4_2x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 4, 2])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_4_2x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 4, 2])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_4_2x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 4, 2])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_4_2 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 4, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 4, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_3_4_2x0
      (any_drop_split _ _ 2 1 c_0_1_3_4_2x1
      (c_0_1_3_4_2x2)))

theorem c_0_1_3_4_3x0 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 4, 3])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_4_3x1 :
    (((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 4, 3])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_4_3x2 :
    ((expand (spec2 0 2 5) 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 4, 3])).drop 3).any (dfsOpt (spec2 0 2 5) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_4_3 :
    dfsOpt (spec2 0 2 5) 7 5 (nodeAt (spec2 0 2 5) [0, 1, 3, 4, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 4, 3] 6
    (any_drop_split _ _ 0 2 c_0_1_3_4_3x0
      (any_drop_split _ _ 2 1 c_0_1_3_4_3x1
      (c_0_1_3_4_3x2)))

theorem c_0_0_0_0x2 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 0])).drop 2).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_0x3 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 0])).drop 4).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_0x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 0])).drop 6).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_0x5 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 0])).drop 8).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_0 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 0, 0] 0 7 n_0_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 0, 0] 1 7 n_0_0_0_0_1)
      (any_drop_split _ _ 2 2 c_0_0_0_0x2
      (any_drop_split _ _ 4 2 c_0_0_0_0x3
      (any_drop_split _ _ 6 2 c_0_0_0_0x4
      (c_0_0_0_0x5))))))

theorem c_0_0_0_1x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 1])).drop 1).take 10).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_1x2 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 1])).drop 11).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_1 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 0, 1] 0 7 n_0_0_0_1_0)
      (any_drop_split _ _ 1 10 c_0_0_0_1x1
      (c_0_0_0_1x2)))

theorem c_0_0_0_10x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 10])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_10x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 10])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_10 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 10]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 10] 7
    (any_drop_split _ _ 0 2 c_0_0_0_10x0
      (c_0_0_0_10x1))

theorem c_0_0_0_11x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 11])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_11x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 11])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_11 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 11]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 11] 7
    (any_drop_split _ _ 0 2 c_0_0_0_11x0
      (c_0_0_0_11x1))

theorem c_0_0_0_12x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 12])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_12x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 12])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_12 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 12]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 12] 7
    (any_drop_split _ _ 0 2 c_0_0_0_12x0
      (c_0_0_0_12x1))

theorem c_0_0_0_9x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 9])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_9x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 9])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_9 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 0, 9]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0, 9] 7
    (any_drop_split _ _ 0 2 c_0_0_0_9x0
      (c_0_0_0_9x1))

theorem t_0_0_1_0 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 0])).drop 6).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 0] 0 7 n_0_0_1_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 0] 1 7 n_0_0_1_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 0] 2 7 n_0_0_1_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 0] 3 7 n_0_0_1_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 0] 4 7 n_0_0_1_0_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 0] 5 7 n_0_0_1_0_5)
      (t_0_0_1_0)))))))

theorem c_0_0_1_10x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 10])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_10x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 10])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_10 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 10]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 10] 7
    (any_drop_split _ _ 0 2 c_0_0_1_10x0
      (c_0_0_1_10x1))

theorem c_0_0_1_11x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 11])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_11x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 11])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_11 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 11]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 11] 7
    (any_drop_split _ _ 0 2 c_0_0_1_11x0
      (c_0_0_1_11x1))

theorem c_0_0_1_2x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 2])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_2x3 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 2])).drop 3).take 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_2x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 2])).drop 8).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_2x5 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 2])).drop 9).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_2x6 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 2])).drop 10).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_2 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 2] 0 7 n_0_0_1_2_0)
      (any_drop_split _ _ 1 1 c_0_0_1_2x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 2] 2 7 n_0_0_1_2_2)
      (any_drop_split _ _ 3 5 c_0_0_1_2x3
      (any_drop_split _ _ 8 1 c_0_0_1_2x4
      (any_drop_split _ _ 9 1 c_0_0_1_2x5
      (c_0_0_1_2x6)))))))

theorem c_0_0_1_3x2 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 3])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x3 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 3])).drop 3).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 3])).drop 4).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x5 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 3])).drop 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_3 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 3] 0 7 n_0_0_1_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 1, 3] 1 7 n_0_0_1_3_1)
      (any_drop_split _ _ 2 1 c_0_0_1_3x2
      (any_drop_split _ _ 3 1 c_0_0_1_3x3
      (any_drop_split _ _ 4 1 c_0_0_1_3x4
      (c_0_0_1_3x5))))))

theorem c_0_0_1_8x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 8])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_8x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 8])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_8 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 8]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 8] 7
    (any_drop_split _ _ 0 2 c_0_0_1_8x0
      (c_0_0_1_8x1))

theorem c_0_0_1_9x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 9])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_9x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 9])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_9 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 1, 9]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1, 9] 7
    (any_drop_split _ _ 0 2 c_0_0_1_9x0
      (c_0_0_1_9x1))

theorem c_0_0_2_0x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 0])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_0x3 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 0])).drop 3).take 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_0x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 0])).drop 8).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_0x5 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 0])).drop 9).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_0x6 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 0])).drop 10).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_0 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 0] 0 7 n_0_0_2_0_0)
      (any_drop_split _ _ 1 1 c_0_0_2_0x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 0] 2 7 n_0_0_2_0_2)
      (any_drop_split _ _ 3 5 c_0_0_2_0x3
      (any_drop_split _ _ 8 1 c_0_0_2_0x4
      (any_drop_split _ _ 9 1 c_0_0_2_0x5
      (c_0_0_2_0x6)))))))

theorem c_0_0_2_1x2 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 1])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_1x3 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 1])).drop 3).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_1x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 1])).drop 4).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_1x5 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 1])).drop 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_1 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 1] 0 7 n_0_0_2_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 1] 1 7 n_0_0_2_1_1)
      (any_drop_split _ _ 2 1 c_0_0_2_1x2
      (any_drop_split _ _ 3 1 c_0_0_2_1x3
      (any_drop_split _ _ 4 1 c_0_0_2_1x4
      (c_0_0_2_1x5))))))

theorem c_0_0_2_10x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 10])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_10x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 10])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_10 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 10]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 10] 7
    (any_drop_split _ _ 0 2 c_0_0_2_10x0
      (c_0_0_2_10x1))

theorem c_0_0_2_11x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 11])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_11x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 11])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_11 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 11]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 11] 7
    (any_drop_split _ _ 0 2 c_0_0_2_11x0
      (c_0_0_2_11x1))

theorem t_0_0_2_3 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 3])).drop 6).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_3 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 3] 0 7 n_0_0_2_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 3] 1 7 n_0_0_2_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 3] 2 7 n_0_0_2_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 3] 3 7 n_0_0_2_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 3] 4 7 n_0_0_2_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 2 5) [0, 0, 2, 3] 5 7 n_0_0_2_3_5)
      (t_0_0_2_3)))))))

theorem c_0_0_2_8x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 8])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_8x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 8])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_8 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 8]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 8] 7
    (any_drop_split _ _ 0 2 c_0_0_2_8x0
      (c_0_0_2_8x1))

theorem c_0_0_2_9x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 9])).drop 0).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_9x1 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 9])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_9 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 2, 9]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2, 9] 7
    (any_drop_split _ _ 0 2 c_0_0_2_9x0
      (c_0_0_2_9x1))

theorem t_0_0_3_0 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 0])).drop 4).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_0 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0] 0 7 n_0_0_3_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0] 1 7 n_0_0_3_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0] 2 7 n_0_0_3_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 0] 3 7 n_0_0_3_0_3)
      (t_0_0_3_0)))))

theorem t_0_0_3_3 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 3])).drop 3).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_3 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 3] 0 7 n_0_0_3_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 3] 1 7 n_0_0_3_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 3] 2 7 n_0_0_3_3_2)
      (t_0_0_3_3))))

theorem t_0_0_3_4 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 4])).drop 3).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_4 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 4]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 4] 0 7 n_0_0_3_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 4] 1 7 n_0_0_3_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 4] 2 7 n_0_0_3_4_2)
      (t_0_0_3_4))))

theorem t_0_0_3_5 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 5])).drop 3).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_5 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 5]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 5] 0 7 n_0_0_3_5_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 5] 1 7 n_0_0_3_5_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 5] 2 7 n_0_0_3_5_2)
      (t_0_0_3_5))))

theorem t_0_0_3_6 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 6])).drop 3).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_6 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 0, 3, 6]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3, 6] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 6] 0 7 n_0_0_3_6_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 6] 1 7 n_0_0_3_6_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 3, 6] 2 7 n_0_0_3_6_2)
      (t_0_0_3_6))))

theorem c_0_1_0_0x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_0x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 0])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_0x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 0])).drop 4).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_0x5 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 0])).drop 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_0 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 0] 7
    (any_drop_split _ _ 0 1 c_0_1_0_0x0
      (any_drop_split _ _ 1 1 c_0_1_0_0x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 1, 0, 0] 2 7 n_0_1_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 1, 0, 0] 3 7 n_0_1_0_0_3)
      (any_drop_split _ _ 4 1 c_0_1_0_0x4
      (c_0_1_0_0x5))))))

theorem c_0_1_0_5x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 5])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_5x3 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 5])).drop 4).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_5 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 5]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 1, 0, 5] 0 7 n_0_1_0_5_0)
      (any_drop_split _ _ 1 2 c_0_1_0_5x1
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 1, 0, 5] 3 7 n_0_1_0_5_3)
      (c_0_1_0_5x3))))

theorem c_0_1_0_6x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 6])).drop 1).take 4).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_6x3 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 6])).drop 6).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_6 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 0, 6]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0, 6] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 1, 0, 6] 0 7 n_0_1_0_6_0)
      (any_drop_split _ _ 1 4 c_0_1_0_6x1
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 2 5) [0, 1, 0, 6] 5 7 n_0_1_0_6_5)
      (c_0_1_0_6x3))))

theorem c_0_1_2_1x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 1])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_1x3 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 1])).drop 4).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_1 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 1, 2, 1] 0 7 n_0_1_2_1_0)
      (any_drop_split _ _ 1 2 c_0_1_2_1x1
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 1, 2, 1] 3 7 n_0_1_2_1_3)
      (c_0_1_2_1x3))))

theorem c_0_1_2_2x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_2x2 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 2])).drop 2).take 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_2x4 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 2])).drop 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_2 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 2] 7
    (any_drop_split _ _ 0 1 c_0_1_2_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 1, 2, 2] 1 7 n_0_1_2_2_1)
      (any_drop_split _ _ 2 2 c_0_1_2_2x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 2 5) [0, 1, 2, 2] 4 7 n_0_1_2_2_4)
      (c_0_1_2_2x4)))))

theorem c_0_1_2_5x2 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 5])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_5x3 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 5])).drop 3).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_5x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 5])).drop 4).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_5x5 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 5])).drop 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_5 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 2, 5]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 1, 2, 5] 0 7 n_0_1_2_5_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 1, 2, 5] 1 7 n_0_1_2_5_1)
      (any_drop_split _ _ 2 1 c_0_1_2_5x2
      (any_drop_split _ _ 3 1 c_0_1_2_5x3
      (any_drop_split _ _ 4 1 c_0_1_2_5x4
      (c_0_1_2_5x5))))))

theorem c_0_1_3_0x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 0])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_0x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 0])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_0x2 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 0])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_0 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 0] 7
    (any_drop_split _ _ 0 1 c_0_1_3_0x0
      (any_drop_split _ _ 1 1 c_0_1_3_0x1
      (c_0_1_3_0x2)))

theorem c_0_1_3_1x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 1])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_1x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 1])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_1x2 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 1])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_1 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 1] 7
    (any_drop_split _ _ 0 1 c_0_1_3_1x0
      (any_drop_split _ _ 1 1 c_0_1_3_1x1
      (c_0_1_3_1x2)))

theorem t_0_1_3_2 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 2])).drop 6).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_2 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 2] 0 7 n_0_1_3_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 2] 1 7 n_0_1_3_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 2] 2 7 n_0_1_3_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 2] 3 7 n_0_1_3_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 2] 4 7 n_0_1_3_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 2] 5 7 n_0_1_3_2_5)
      (t_0_1_3_2)))))))

theorem c_0_1_3_3x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 3])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_3x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 3])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_3x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 3])).drop 4).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_3x5 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 3])).drop 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_3 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 3] 7
    (any_drop_split _ _ 0 1 c_0_1_3_3x0
      (any_drop_split _ _ 1 1 c_0_1_3_3x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 3] 2 7 n_0_1_3_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 3] 3 7 n_0_1_3_3_3)
      (any_drop_split _ _ 4 1 c_0_1_3_3x4
      (c_0_1_3_3x5))))))

theorem c_0_1_3_4x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 4])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_4x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 4])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_4x4 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 4])).drop 4).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_4x5 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 4])).drop 5).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_4 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 4]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 4] 7
    (any_drop_split _ _ 0 1 c_0_1_3_4x0
      (any_drop_split _ _ 1 1 c_0_1_3_4x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 4] 2 7 n_0_1_3_4_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 1, 3, 4] 3 7 n_0_1_3_4_3)
      (any_drop_split _ _ 4 1 c_0_1_3_4x4
      (c_0_1_3_4x5))))))

theorem c_0_1_3_5x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 5])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_5x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 5])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_5x2 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 5])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_5 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 5]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 5] 7
    (any_drop_split _ _ 0 1 c_0_1_3_5x0
      (any_drop_split _ _ 1 1 c_0_1_3_5x1
      (c_0_1_3_5x2)))

theorem c_0_1_3_6x0 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 6])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_6x1 :
    (((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 6])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_6x2 :
    ((expand (spec2 0 2 5) 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 6])).drop 2).any (dfsOpt (spec2 0 2 5) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_6 :
    dfsOpt (spec2 0 2 5) 8 4 (nodeAt (spec2 0 2 5) [0, 1, 3, 6]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3, 6] 7
    (any_drop_split _ _ 0 1 c_0_1_3_6x0
      (any_drop_split _ _ 1 1 c_0_1_3_6x1
      (c_0_1_3_6x2)))

theorem c_0_0_0x2 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 0])).drop 2).take 7).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem t_0_0_0 :
    ((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 0])).drop 13).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec2 0 2 5) 9 3 (nodeAt (spec2 0 2 5) [0, 0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 0] 0 8 n_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 0] 1 8 n_0_0_0_1)
      (any_drop_split _ _ 2 7 c_0_0_0x2
      (any_drop_split _ _ 9 1 (heavy_step (spec2 0 2 5) [0, 0, 0] 9 8 n_0_0_0_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec2 0 2 5) [0, 0, 0] 10 8 n_0_0_0_10)
      (any_drop_split _ _ 11 1 (heavy_step (spec2 0 2 5) [0, 0, 0] 11 8 n_0_0_0_11)
      (any_drop_split _ _ 12 1 (heavy_step (spec2 0 2 5) [0, 0, 0] 12 8 n_0_0_0_12)
      (t_0_0_0))))))))

theorem c_0_0_1x1 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 1])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 1])).drop 4).take 4).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem t_0_0_1 :
    ((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 1])).drop 12).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec2 0 2 5) 9 3 (nodeAt (spec2 0 2 5) [0, 0, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 1] 0 8 n_0_0_1_0)
      (any_drop_split _ _ 1 1 c_0_0_1x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0, 1] 2 8 n_0_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 0, 1] 3 8 n_0_0_1_3)
      (any_drop_split _ _ 4 4 c_0_0_1x4
      (any_drop_split _ _ 8 1 (heavy_step (spec2 0 2 5) [0, 0, 1] 8 8 n_0_0_1_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec2 0 2 5) [0, 0, 1] 9 8 n_0_0_1_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec2 0 2 5) [0, 0, 1] 10 8 n_0_0_1_10)
      (any_drop_split _ _ 11 1 (heavy_step (spec2 0 2 5) [0, 0, 1] 11 8 n_0_0_1_11)
      (t_0_0_1))))))))))

theorem c_0_0_2x2 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 2])).drop 2).take 1).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_0_2x4 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 2])).drop 4).take 4).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem t_0_0_2 :
    ((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 2])).drop 12).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (spec2 0 2 5) 9 3 (nodeAt (spec2 0 2 5) [0, 0, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 2] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 2] 0 8 n_0_0_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0, 2] 1 8 n_0_0_2_1)
      (any_drop_split _ _ 2 1 c_0_0_2x2
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 0, 2] 3 8 n_0_0_2_3)
      (any_drop_split _ _ 4 4 c_0_0_2x4
      (any_drop_split _ _ 8 1 (heavy_step (spec2 0 2 5) [0, 0, 2] 8 8 n_0_0_2_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec2 0 2 5) [0, 0, 2] 9 8 n_0_0_2_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec2 0 2 5) [0, 0, 2] 10 8 n_0_0_2_10)
      (any_drop_split _ _ 11 1 (heavy_step (spec2 0 2 5) [0, 0, 2] 11 8 n_0_0_2_11)
      (t_0_0_2))))))))))

theorem c_0_0_3x1 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 3])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem t_0_0_3 :
    ((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 0, 3])).drop 7).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (spec2 0 2 5) 9 3 (nodeAt (spec2 0 2 5) [0, 0, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0, 3] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0, 3] 0 8 n_0_0_3_0)
      (any_drop_split _ _ 1 2 c_0_0_3x1
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 0, 3] 3 8 n_0_0_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 2 5) [0, 0, 3] 4 8 n_0_0_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 2 5) [0, 0, 3] 5 8 n_0_0_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 0 2 5) [0, 0, 3] 6 8 n_0_0_3_6)
      (t_0_0_3)))))))

theorem c_0_1_0x1 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 0])).drop 1).take 2).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 0])).drop 3).take 2).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_1_0x5 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 0])).drop 7).take 4).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_1_0x6 :
    ((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 0])).drop 11).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (spec2 0 2 5) 9 3 (nodeAt (spec2 0 2 5) [0, 1, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 1, 0] 0 8 n_0_1_0_0)
      (any_drop_split _ _ 1 2 c_0_1_0x1
      (any_drop_split _ _ 3 2 c_0_1_0x2
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 2 5) [0, 1, 0] 5 8 n_0_1_0_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 0 2 5) [0, 1, 0] 6 8 n_0_1_0_6)
      (any_drop_split _ _ 7 4 c_0_1_0x5
      (c_0_1_0x6)))))))

theorem c_0_1_2x0 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 2])).drop 0).take 1).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 2])).drop 3).take 1).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x4 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 2])).drop 4).take 1).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x6 :
    (((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 2])).drop 6).take 5).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x7 :
    ((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 2])).drop 11).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (spec2 0 2 5) 9 3 (nodeAt (spec2 0 2 5) [0, 1, 2]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 2] 8
    (any_drop_split _ _ 0 1 c_0_1_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 1, 2] 1 8 n_0_1_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 1, 2] 2 8 n_0_1_2_2)
      (any_drop_split _ _ 3 1 c_0_1_2x3
      (any_drop_split _ _ 4 1 c_0_1_2x4
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 2 5) [0, 1, 2] 5 8 n_0_1_2_5)
      (any_drop_split _ _ 6 5 c_0_1_2x6
      (c_0_1_2x7))))))))

theorem t_0_1_3 :
    ((expand (spec2 0 2 5) 3 (nodeAt (spec2 0 2 5) [0, 1, 3])).drop 7).any (dfsOpt (spec2 0 2 5) 8 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (spec2 0 2 5) 9 3 (nodeAt (spec2 0 2 5) [0, 1, 3]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1, 3] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 1, 3] 0 8 n_0_1_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 1, 3] 1 8 n_0_1_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 1, 3] 2 8 n_0_1_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 1, 3] 3 8 n_0_1_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 0 2 5) [0, 1, 3] 4 8 n_0_1_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 2 5) [0, 1, 3] 5 8 n_0_1_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 0 2 5) [0, 1, 3] 6 8 n_0_1_3_6)
      (t_0_1_3))))))))

theorem c_0_0x4 :
    ((expand (spec2 0 2 5) 2 (nodeAt (spec2 0 2 5) [0, 0])).drop 4).any (dfsOpt (spec2 0 2 5) 9 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec2 0 2 5) 10 2 (nodeAt (spec2 0 2 5) [0, 0]) = false :=
  node_of_kids (spec2 0 2 5) [0, 0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 0] 0 9 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0, 0] 1 9 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 0] 2 9 n_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 0] 3 9 n_0_0_3)
      (c_0_0x4)))))

theorem c_0_1x1 :
    (((expand (spec2 0 2 5) 2 (nodeAt (spec2 0 2 5) [0, 1])).drop 1).take 1).any (dfsOpt (spec2 0 2 5) 9 3) = false := by
  decide +kernel

theorem c_0_1x4 :
    ((expand (spec2 0 2 5) 2 (nodeAt (spec2 0 2 5) [0, 1])).drop 4).any (dfsOpt (spec2 0 2 5) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec2 0 2 5) 10 2 (nodeAt (spec2 0 2 5) [0, 1]) = false :=
  node_of_kids (spec2 0 2 5) [0, 1] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0, 1] 0 9 n_0_1_0)
      (any_drop_split _ _ 1 1 c_0_1x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 2 5) [0, 1] 2 9 n_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 2 5) [0, 1] 3 9 n_0_1_3)
      (c_0_1x4)))))

theorem t_0 :
    ((expand (spec2 0 2 5) 1 (nodeAt (spec2 0 2 5) [0])).drop 2).any (dfsOpt (spec2 0 2 5) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec2 0 2 5) 11 1 (nodeAt (spec2 0 2 5) [0]) = false :=
  node_of_kids (spec2 0 2 5) [0] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [0] 0 10 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 2 5) [0] 1 10 n_0_1)
      (t_0)))

theorem t :
    ((expand (spec2 0 2 5) 0 (nodeAt (spec2 0 2 5) [])).drop 1).any (dfsOpt (spec2 0 2 5) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec2 0 2 5) 12 0 (nodeAt (spec2 0 2 5) []) = false :=
  node_of_kids (spec2 0 2 5) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 2 5) [] 0 11 n_0)
      (t))

theorem search : dfs (spec2 0 2 5) 12 0 init = false :=
  dfs_of_root _ _ n

end Pattern025

end SevenGram

end Conway99
