module

public import Conway99.SevenSearch.Pattern115

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Pattern124

open GramSearch

theorem c_0_0_0_0_0_0x0 :
    (((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x1 :
    ((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0, 0])).drop 3).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0 :
    dfsOpt (spec2 1 2 4) 6 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 0, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0x0
      (c_0_0_0_0_0_0x1))

theorem c_0_0_0_0_0_1x0 :
    (((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0, 1])).drop 0).take 3).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x1 :
    ((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0, 1])).drop 3).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1 :
    dfsOpt (spec2 1 2 4) 6 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 0, 0, 1] 5
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_1x0
      (c_0_0_0_0_0_1x1))

theorem c_0_0_0_0_1_0x0 :
    (((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 1, 0])).drop 0).take 3).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x1 :
    ((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 1, 0])).drop 3).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_0 :
    dfsOpt (spec2 1 2 4) 6 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 1, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 0, 1, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_0_0_1_0x0
      (c_0_0_0_0_1_0x1))

theorem c_0_0_0_1_0_0x0 :
    (((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0, 0])).drop 0).take 4).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_1_0_0x1 :
    ((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0, 0])).drop 4).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_1_0_0 :
    dfsOpt (spec2 1 2 4) 6 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 1, 0, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_0_1_0_0x0
      (c_0_0_0_1_0_0x1))

theorem c_0_0_0_1_0_1x0 :
    (((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0, 1])).drop 0).take 4).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_1_0_1x1 :
    ((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0, 1])).drop 4).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_1_0_1 :
    dfsOpt (spec2 1 2 4) 6 6 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 1, 0, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_0_1_0_1x0
      (c_0_0_0_1_0_1x1))

theorem c_0_1_1_2_0_4x0 :
    (((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0, 4])).drop 0).take 4).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem c_0_1_1_2_0_4x1 :
    ((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0, 4])).drop 4).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem n_0_1_1_2_0_4 :
    dfsOpt (spec2 1 2 4) 6 6 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 0, 4] 5
    (any_drop_split _ _ 0 4 c_0_1_1_2_0_4x0
      (c_0_1_1_2_0_4x1))

theorem c_0_1_1_2_0_5x0 :
    (((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0, 5])).drop 0).take 4).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem c_0_1_1_2_0_5x1 :
    ((expand (spec2 1 2 4) 6 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0, 5])).drop 4).any (dfsOpt (spec2 1 2 4) 5 7) = false := by
  decide +kernel

theorem n_0_1_1_2_0_5 :
    dfsOpt (spec2 1 2 4) 6 6 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0, 5]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 0, 5] 5
    (any_drop_split _ _ 0 4 c_0_1_1_2_0_5x0
      (c_0_1_1_2_0_5x1))

theorem c_0_0_0_0_0x2 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0])).drop 2).take 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x3 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0])).drop 5).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_0 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 0, 0] 0 6 n_0_0_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 0, 0] 1 6 n_0_0_0_0_0_1)
      (any_drop_split _ _ 2 3 c_0_0_0_0_0x2
      (c_0_0_0_0_0x3))))

theorem c_0_0_0_0_1x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 1])).drop 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_1 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 0, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 0, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 0, 1] 0 6 n_0_0_0_0_1_0)
      (c_0_0_0_0_1x1))

theorem c_0_0_0_1_0x2 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x3 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0])).drop 3).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x4 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0])).drop 4).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_0 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 1, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 1, 0] 0 6 n_0_0_0_1_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 1, 0] 1 6 n_0_0_0_1_0_1)
      (any_drop_split _ _ 2 1 c_0_0_0_1_0x2
      (any_drop_split _ _ 3 1 c_0_0_0_1_0x3
      (c_0_0_0_1_0x4)))))

theorem c_0_0_0_1_2x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 2])).drop 0).take 4).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 2])).drop 4).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x2 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 2])).drop 6).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_2 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 1, 2] 6
    (any_drop_split _ _ 0 4 c_0_0_0_1_2x0
      (any_drop_split _ _ 4 2 c_0_0_0_1_2x1
      (c_0_0_0_1_2x2)))

theorem c_0_0_0_1_3x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 3])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 3])).drop 1).take 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x2 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 3])).drop 4).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_3 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 1, 3]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 1, 3] 6
    (any_drop_split _ _ 0 1 c_0_0_0_1_3x0
      (any_drop_split _ _ 1 3 c_0_0_0_1_3x1
      (c_0_0_0_1_3x2)))

theorem c_0_0_0_2_0x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 2, 0])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 2, 0])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_2_0 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 2, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 2, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_0_2_0x0
      (c_0_0_0_2_0x1))

theorem c_0_0_0_3_0x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 3, 0])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 3, 0])).drop 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_3_0 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 0, 3, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 3, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_0_3_0x0
      (c_0_0_0_3_0x1))

theorem c_0_0_1_0_0x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 0, 0])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_0x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 0, 0])).drop 2).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_0x2 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 0, 0])).drop 4).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_0 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1, 0, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_1_0_0x0
      (any_drop_split _ _ 2 2 c_0_0_1_0_0x1
      (c_0_0_1_0_0x2)))

theorem c_0_0_1_0_6x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 0, 6])).drop 0).take 4).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_6x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 0, 6])).drop 4).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_6 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 0, 6]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1, 0, 6] 6
    (any_drop_split _ _ 0 4 c_0_0_1_0_6x0
      (c_0_0_1_0_6x1))

theorem c_0_0_1_3_2x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 2])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_2x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 2])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_2x2 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 2])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_2x3 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 2])).drop 3).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_2x4 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 2])).drop 5).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_3_2 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1, 3, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_1_3_2x0
      (any_drop_split _ _ 1 1 c_0_0_1_3_2x1
      (any_drop_split _ _ 2 1 c_0_0_1_3_2x2
      (any_drop_split _ _ 3 2 c_0_0_1_3_2x3
      (c_0_0_1_3_2x4)))))

theorem c_0_0_1_3_3x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 3])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_3x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 3])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_3x2 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 3])).drop 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_3_3 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 3]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1, 3, 3] 6
    (any_drop_split _ _ 0 2 c_0_0_1_3_3x0
      (any_drop_split _ _ 2 1 c_0_0_1_3_3x1
      (c_0_0_1_3_3x2)))

theorem c_0_0_1_3_4x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 4])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_4x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 4])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_4x2 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 4])).drop 3).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_4x3 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 4])).drop 5).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_3_4 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 0, 1, 3, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1, 3, 4] 6
    (any_drop_split _ _ 0 2 c_0_0_1_3_4x0
      (any_drop_split _ _ 2 1 c_0_0_1_3_4x1
      (any_drop_split _ _ 3 2 c_0_0_1_3_4x2
      (c_0_0_1_3_4x3))))

theorem c_0_1_0_10_0x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 0])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_10_0x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 0])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_10_0 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0, 10, 0] 6
    (any_drop_split _ _ 0 2 c_0_1_0_10_0x0
      (c_0_1_0_10_0x1))

theorem c_0_1_0_10_1x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 1])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_10_1x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 1])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_10_1 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0, 10, 1] 6
    (any_drop_split _ _ 0 2 c_0_1_0_10_1x0
      (c_0_1_0_10_1x1))

theorem c_0_1_0_10_2x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 2])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_10_2x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 2])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_10_2 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0, 10, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_0_10_2x0
      (c_0_1_0_10_2x1))

theorem c_0_1_0_10_3x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 3])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_10_3x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 3])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_10_3 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 3]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0, 10, 3] 6
    (any_drop_split _ _ 0 2 c_0_1_0_10_3x0
      (c_0_1_0_10_3x1))

theorem c_0_1_0_10_4x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 4])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_10_4x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 4])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_10_4x2 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 4])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_10_4x3 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 4])).drop 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_10_4 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 0, 10, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0, 10, 4] 6
    (any_drop_split _ _ 0 1 c_0_1_0_10_4x0
      (any_drop_split _ _ 1 1 c_0_1_0_10_4x1
      (any_drop_split _ _ 2 1 c_0_1_0_10_4x2
      (c_0_1_0_10_4x3))))

theorem c_0_1_1_2_0x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_0x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_0x2 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_0x3 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0])).drop 3).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem t_0_1_1_2_0 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0])).drop 6).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_0 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 0] 6
    (any_drop_split _ _ 0 1 c_0_1_1_2_0x0
      (any_drop_split _ _ 1 1 c_0_1_1_2_0x1
      (any_drop_split _ _ 2 1 c_0_1_1_2_0x2
      (any_drop_split _ _ 3 1 c_0_1_1_2_0x3
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2, 0] 4 6 n_0_1_1_2_0_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2, 0] 5 6 n_0_1_1_2_0_5)
      (t_0_1_1_2_0)))))))

theorem c_0_1_1_2_1x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 1])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_1x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 1])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_1 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 1] 6
    (any_drop_split _ _ 0 2 c_0_1_1_2_1x0
      (c_0_1_1_2_1x1))

theorem c_0_1_1_2_2x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 2])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_2x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 2])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_2 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_1_2_2x0
      (c_0_1_1_2_2x1))

theorem c_0_1_1_2_3x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 3])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_3x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 3])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_3 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 3]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 3] 6
    (any_drop_split _ _ 0 2 c_0_1_1_2_3x0
      (c_0_1_1_2_3x1))

theorem c_0_1_1_2_4x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 4])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_4x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 4])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_4 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 4] 6
    (any_drop_split _ _ 0 2 c_0_1_1_2_4x0
      (c_0_1_1_2_4x1))

theorem c_0_1_1_2_5x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 5])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_5x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 5])).drop 2).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_5x2 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 5])).drop 4).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_5 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 5]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 5] 6
    (any_drop_split _ _ 0 2 c_0_1_1_2_5x0
      (any_drop_split _ _ 2 2 c_0_1_1_2_5x1
      (c_0_1_1_2_5x2)))

theorem c_0_1_1_2_6x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 6])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_6x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 6])).drop 2).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_6x2 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 6])).drop 4).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_6 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 2, 6]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2, 6] 6
    (any_drop_split _ _ 0 2 c_0_1_1_2_6x0
      (any_drop_split _ _ 2 2 c_0_1_1_2_6x1
      (c_0_1_1_2_6x2)))

theorem c_0_1_1_8_4x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 8, 4])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_8_4x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 8, 4])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_8_4 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 1, 8, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 8, 4] 6
    (any_drop_split _ _ 0 2 c_0_1_1_8_4x0
      (c_0_1_1_8_4x1))

theorem c_0_1_2_4_2x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 2])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_4_2x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 2])).drop 1).take 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_4_2x2 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 2])).drop 4).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_4_2x3 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 2])).drop 5).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_4_2 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 2, 4, 2] 6
    (any_drop_split _ _ 0 1 c_0_1_2_4_2x0
      (any_drop_split _ _ 1 3 c_0_1_2_4_2x1
      (any_drop_split _ _ 4 1 c_0_1_2_4_2x2
      (c_0_1_2_4_2x3))))

theorem c_0_1_2_4_5x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 5])).drop 0).take 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_4_5x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 5])).drop 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_4_5 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 5]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 2, 4, 5] 6
    (any_drop_split _ _ 0 3 c_0_1_2_4_5x0
      (c_0_1_2_4_5x1))

theorem c_0_1_2_4_6x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 6])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_4_6x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 6])).drop 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_4_6 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 4, 6]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 2, 4, 6] 6
    (any_drop_split _ _ 0 2 c_0_1_2_4_6x0
      (c_0_1_2_4_6x1))

theorem c_0_1_2_8_4x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 8, 4])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_8_4x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 8, 4])).drop 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_8_4 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 2, 8, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 2, 8, 4] 6
    (any_drop_split _ _ 0 1 c_0_1_2_8_4x0
      (c_0_1_2_8_4x1))

theorem c_0_1_3_0_0x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 3, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_0x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 3, 0, 0])).drop 1).take 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_0x2 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 3, 0, 0])).drop 4).take 1).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_0x3 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 1, 3, 0, 0])).drop 5).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_0_0 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 1, 3, 0, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 3, 0, 0] 6
    (any_drop_split _ _ 0 1 c_0_1_3_0_0x0
      (any_drop_split _ _ 1 3 c_0_1_3_0_0x1
      (any_drop_split _ _ 4 1 c_0_1_3_0_0x2
      (c_0_1_3_0_0x3))))

theorem c_0_2_0_3_4x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 3, 4])).drop 0).take 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_2_0_3_4x1 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 3, 4])).drop 3).take 2).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_2_0_3_4x2 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 3, 4])).drop 5).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_2_0_3_4 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 3, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2, 0, 3, 4] 6
    (any_drop_split _ _ 0 3 c_0_2_0_3_4x0
      (any_drop_split _ _ 3 2 c_0_2_0_3_4x1
      (c_0_2_0_3_4x2)))

theorem c_0_2_0_3_5x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 3, 5])).drop 0).take 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_2_0_3_5x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 3, 5])).drop 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_2_0_3_5 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 3, 5]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2, 0, 3, 5] 6
    (any_drop_split _ _ 0 3 c_0_2_0_3_5x0
      (c_0_2_0_3_5x1))

theorem c_0_2_0_7_4x0 :
    (((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 7, 4])).drop 0).take 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem c_0_2_0_7_4x1 :
    ((expand (spec2 1 2 4) 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 7, 4])).drop 3).any (dfsOpt (spec2 1 2 4) 6 6) = false := by
  decide +kernel

theorem n_0_2_0_7_4 :
    dfsOpt (spec2 1 2 4) 7 5 (nodeAt (spec2 1 2 4) [0, 2, 0, 7, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2, 0, 7, 4] 6
    (any_drop_split _ _ 0 3 c_0_2_0_7_4x0
      (c_0_2_0_7_4x1))

theorem c_0_0_0_0x2 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 0])).drop 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_0 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 0] 0 7 n_0_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 0] 1 7 n_0_0_0_0_1)
      (c_0_0_0_0x2)))

theorem c_0_0_0_1x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 1])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_1x4 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 1])).drop 4).take 5).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_1x5 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 1])).drop 9).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_1 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 1] 0 7 n_0_0_0_1_0)
      (any_drop_split _ _ 1 1 c_0_0_0_1x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 1] 2 7 n_0_0_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 1] 3 7 n_0_0_0_1_3)
      (any_drop_split _ _ 4 5 c_0_0_0_1x4
      (c_0_0_0_1x5))))))

theorem c_0_0_0_2x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 2])).drop 1).take 5).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_2x2 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 2])).drop 6).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_2 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 2] 0 7 n_0_0_0_2_0)
      (any_drop_split _ _ 1 5 c_0_0_0_2x1
      (c_0_0_0_2x2)))

theorem c_0_0_0_3x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 3])).drop 1).take 3).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_3x2 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 3])).drop 4).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_3 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 0, 0, 3]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 0, 3] 0 7 n_0_0_0_3_0)
      (any_drop_split _ _ 1 3 c_0_0_0_3x1
      (c_0_0_0_3x2)))

theorem c_0_0_1_0x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 0])).drop 1).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x2 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 0])).drop 3).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x3 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 0])).drop 5).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x5 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 0])).drop 7).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 1, 0] 0 7 n_0_0_1_0_0)
      (any_drop_split _ _ 1 2 c_0_0_1_0x1
      (any_drop_split _ _ 3 2 c_0_0_1_0x2
      (any_drop_split _ _ 5 1 c_0_0_1_0x3
      (any_drop_split _ _ 6 1 (heavy_step (spec2 1 2 4) [0, 0, 1, 0] 6 7 n_0_0_1_0_6)
      (c_0_0_1_0x5))))))

theorem c_0_0_1_2x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 2])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_2x1 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 2])).drop 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_2 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1, 2] 7
    (any_drop_split _ _ 0 2 c_0_0_1_2x0
      (c_0_0_1_2x1))

theorem c_0_0_1_3x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 3])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 3])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x5 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 3])).drop 5).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_3 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 0, 1, 3]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1, 3] 7
    (any_drop_split _ _ 0 1 c_0_0_1_3x0
      (any_drop_split _ _ 1 1 c_0_0_1_3x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 0, 1, 3] 2 7 n_0_0_1_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 2 4) [0, 0, 1, 3] 3 7 n_0_0_1_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 0, 1, 3] 4 7 n_0_0_1_3_4)
      (c_0_0_1_3x5))))))

theorem t_0_1_0_10 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 0, 10])).drop 5).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_10 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 0, 10]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0, 10] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 1, 0, 10] 0 7 n_0_1_0_10_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 1, 0, 10] 1 7 n_0_1_0_10_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 1, 0, 10] 2 7 n_0_1_0_10_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 2 4) [0, 1, 0, 10] 3 7 n_0_1_0_10_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 1, 0, 10] 4 7 n_0_1_0_10_4)
      (t_0_1_0_10))))))

theorem c_0_1_0_8x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 0, 8])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_8x1 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 0, 8])).drop 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_8 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 0, 8]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0, 8] 7
    (any_drop_split _ _ 0 2 c_0_1_0_8x0
      (c_0_1_0_8x1))

theorem c_0_1_0_9x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 0, 9])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_9x1 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 0, 9])).drop 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_9 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 0, 9]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0, 9] 7
    (any_drop_split _ _ 0 2 c_0_1_0_9x0
      (c_0_1_0_9x1))

theorem t_0_1_1_2 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 2])).drop 7).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_2 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2] 0 7 n_0_1_1_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2] 1 7 n_0_1_1_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2] 2 7 n_0_1_1_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2] 3 7 n_0_1_1_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2] 4 7 n_0_1_1_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2] 5 7 n_0_1_1_2_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 2] 6 7 n_0_1_1_2_6)
      (t_0_1_1_2))))))))

theorem c_0_1_1_4x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 4])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_4x1 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 4])).drop 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_4 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 4] 7
    (any_drop_split _ _ 0 2 c_0_1_1_4x0
      (c_0_1_1_4x1))

theorem c_0_1_1_7x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 7])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_7x1 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 7])).drop 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_7 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 7]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 7] 7
    (any_drop_split _ _ 0 2 c_0_1_1_7x0
      (c_0_1_1_7x1))

theorem c_0_1_1_8x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 8])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_8x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 8])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_8x2 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 8])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_8x3 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 8])).drop 3).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem t_0_1_1_8 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 8])).drop 5).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_8 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 1, 8]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1, 8] 7
    (any_drop_split _ _ 0 1 c_0_1_1_8x0
      (any_drop_split _ _ 1 1 c_0_1_1_8x1
      (any_drop_split _ _ 2 1 c_0_1_1_8x2
      (any_drop_split _ _ 3 1 c_0_1_1_8x3
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 1, 1, 8] 4 7 n_0_1_1_8_4)
      (t_0_1_1_8))))))

theorem c_0_1_2_4x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 4])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_4x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 4])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_4x3 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 4])).drop 3).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem t_0_1_2_4 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 4])).drop 7).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_4 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 4]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 2, 4] 7
    (any_drop_split _ _ 0 1 c_0_1_2_4x0
      (any_drop_split _ _ 1 1 c_0_1_2_4x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 1, 2, 4] 2 7 n_0_1_2_4_2)
      (any_drop_split _ _ 3 2 c_0_1_2_4x3
      (any_drop_split _ _ 5 1 (heavy_step (spec2 1 2 4) [0, 1, 2, 4] 5 7 n_0_1_2_4_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 1 2 4) [0, 1, 2, 4] 6 7 n_0_1_2_4_6)
      (t_0_1_2_4)))))))

theorem c_0_1_2_8x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 8])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_8x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 8])).drop 1).take 3).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem t_0_1_2_8 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 8])).drop 5).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_8 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 2, 8]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 2, 8] 7
    (any_drop_split _ _ 0 1 c_0_1_2_8x0
      (any_drop_split _ _ 1 3 c_0_1_2_8x1
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 1, 2, 8] 4 7 n_0_1_2_8_4)
      (t_0_1_2_8))))

theorem c_0_1_3_0x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 3, 0])).drop 1).take 3).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_0x2 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 3, 0])).drop 4).take 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_0x3 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 3, 0])).drop 6).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_0 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 3, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 3, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 1, 3, 0] 0 7 n_0_1_3_0_0)
      (any_drop_split _ _ 1 3 c_0_1_3_0x1
      (any_drop_split _ _ 4 2 c_0_1_3_0x2
      (c_0_1_3_0x3))))

theorem c_0_1_3_7x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 3, 7])).drop 0).take 4).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_7x1 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 1, 3, 7])).drop 4).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_7 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 1, 3, 7]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 3, 7] 7
    (any_drop_split _ _ 0 4 c_0_1_3_7x0
      (c_0_1_3_7x1))

theorem c_0_2_0_1x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 1])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_1x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 1])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_1x2 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 1])).drop 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_2_0_1 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2, 0, 1] 7
    (any_drop_split _ _ 0 1 c_0_2_0_1x0
      (any_drop_split _ _ 1 1 c_0_2_0_1x1
      (c_0_2_0_1x2)))

theorem c_0_2_0_2x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 2])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_2x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 2])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_2x2 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 2])).drop 2).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_2_0_2 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2, 0, 2] 7
    (any_drop_split _ _ 0 1 c_0_2_0_2x0
      (any_drop_split _ _ 1 1 c_0_2_0_2x1
      (c_0_2_0_2x2)))

theorem c_0_2_0_3x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 3])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_3x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 3])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_3x2 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 3])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_3x3 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 3])).drop 3).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_3x6 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 3])).drop 6).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_2_0_3 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 3]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2, 0, 3] 7
    (any_drop_split _ _ 0 1 c_0_2_0_3x0
      (any_drop_split _ _ 1 1 c_0_2_0_3x1
      (any_drop_split _ _ 2 1 c_0_2_0_3x2
      (any_drop_split _ _ 3 1 c_0_2_0_3x3
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 2, 0, 3] 4 7 n_0_2_0_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 1 2 4) [0, 2, 0, 3] 5 7 n_0_2_0_3_5)
      (c_0_2_0_3x6)))))))

theorem c_0_2_0_7x0 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 7])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_7x1 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 7])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_7x2 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 7])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem c_0_2_0_7x3 :
    (((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 7])).drop 3).take 1).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem t_0_2_0_7 :
    ((expand (spec2 1 2 4) 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 7])).drop 5).any (dfsOpt (spec2 1 2 4) 7 5) = false := by
  decide +kernel

theorem n_0_2_0_7 :
    dfsOpt (spec2 1 2 4) 8 4 (nodeAt (spec2 1 2 4) [0, 2, 0, 7]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2, 0, 7] 7
    (any_drop_split _ _ 0 1 c_0_2_0_7x0
      (any_drop_split _ _ 1 1 c_0_2_0_7x1
      (any_drop_split _ _ 2 1 c_0_2_0_7x2
      (any_drop_split _ _ 3 1 c_0_2_0_7x3
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 2, 0, 7] 4 7 n_0_2_0_7_4)
      (t_0_2_0_7))))))

theorem c_0_0_0x4 :
    ((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 0, 0])).drop 4).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec2 1 2 4) 9 3 (nodeAt (spec2 1 2 4) [0, 0, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 0] 0 8 n_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 0, 0] 1 8 n_0_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 0, 0] 2 8 n_0_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 2 4) [0, 0, 0] 3 8 n_0_0_0_3)
      (c_0_0_0x4)))))

theorem c_0_0_1x1 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 0, 1])).drop 1).take 1).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    ((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 0, 1])).drop 4).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec2 1 2 4) 9 3 (nodeAt (spec2 1 2 4) [0, 0, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0, 1] 0 8 n_0_0_1_0)
      (any_drop_split _ _ 1 1 c_0_0_1x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 0, 1] 2 8 n_0_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 2 4) [0, 0, 1] 3 8 n_0_0_1_3)
      (c_0_0_1x4)))))

theorem c_0_1_0x0 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 0])).drop 0).take 8).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem t_0_1_0 :
    ((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 0])).drop 11).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (spec2 1 2 4) 9 3 (nodeAt (spec2 1 2 4) [0, 1, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 0] 8
    (any_drop_split _ _ 0 8 c_0_1_0x0
      (any_drop_split _ _ 8 1 (heavy_step (spec2 1 2 4) [0, 1, 0] 8 8 n_0_1_0_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec2 1 2 4) [0, 1, 0] 9 8 n_0_1_0_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec2 1 2 4) [0, 1, 0] 10 8 n_0_1_0_10)
      (t_0_1_0)))))

theorem c_0_1_1x0 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 1])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 1])).drop 3).take 1).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem c_0_1_1x4 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 1])).drop 5).take 2).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem t_0_1_1 :
    ((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 1])).drop 9).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec2 1 2 4) 9 3 (nodeAt (spec2 1 2 4) [0, 1, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 1] 8
    (any_drop_split _ _ 0 2 c_0_1_1x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 1, 1] 2 8 n_0_1_1_2)
      (any_drop_split _ _ 3 1 c_0_1_1x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 1, 1] 4 8 n_0_1_1_4)
      (any_drop_split _ _ 5 2 c_0_1_1x4
      (any_drop_split _ _ 7 1 (heavy_step (spec2 1 2 4) [0, 1, 1] 7 8 n_0_1_1_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec2 1 2 4) [0, 1, 1] 8 8 n_0_1_1_8)
      (t_0_1_1))))))))

theorem c_0_1_2x0 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 2])).drop 0).take 2).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 2])).drop 2).take 1).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 2])).drop 3).take 1).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x4 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 2])).drop 5).take 3).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem t_0_1_2 :
    ((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 2])).drop 9).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (spec2 1 2 4) 9 3 (nodeAt (spec2 1 2 4) [0, 1, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 2] 8
    (any_drop_split _ _ 0 2 c_0_1_2x0
      (any_drop_split _ _ 2 1 c_0_1_2x1
      (any_drop_split _ _ 3 1 c_0_1_2x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 2 4) [0, 1, 2] 4 8 n_0_1_2_4)
      (any_drop_split _ _ 5 3 c_0_1_2x4
      (any_drop_split _ _ 8 1 (heavy_step (spec2 1 2 4) [0, 1, 2] 8 8 n_0_1_2_8)
      (t_0_1_2)))))))

theorem c_0_1_3x1 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 3])).drop 1).take 3).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem c_0_1_3x2 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 3])).drop 4).take 3).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem t_0_1_3 :
    ((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 1, 3])).drop 8).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (spec2 1 2 4) 9 3 (nodeAt (spec2 1 2 4) [0, 1, 3]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1, 3] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 1, 3] 0 8 n_0_1_3_0)
      (any_drop_split _ _ 1 3 c_0_1_3x1
      (any_drop_split _ _ 4 3 c_0_1_3x2
      (any_drop_split _ _ 7 1 (heavy_step (spec2 1 2 4) [0, 1, 3] 7 8 n_0_1_3_7)
      (t_0_1_3)))))

theorem c_0_2_0x0 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 2, 0])).drop 0).take 1).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem c_0_2_0x4 :
    (((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 2, 0])).drop 4).take 3).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem t_0_2_0 :
    ((expand (spec2 1 2 4) 3 (nodeAt (spec2 1 2 4) [0, 2, 0])).drop 8).any (dfsOpt (spec2 1 2 4) 8 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (spec2 1 2 4) 9 3 (nodeAt (spec2 1 2 4) [0, 2, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2, 0] 8
    (any_drop_split _ _ 0 1 c_0_2_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 2, 0] 1 8 n_0_2_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 2, 0] 2 8 n_0_2_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 2 4) [0, 2, 0] 3 8 n_0_2_0_3)
      (any_drop_split _ _ 4 3 c_0_2_0x4
      (any_drop_split _ _ 7 1 (heavy_step (spec2 1 2 4) [0, 2, 0] 7 8 n_0_2_0_7)
      (t_0_2_0)))))))

theorem t_0_0 :
    ((expand (spec2 1 2 4) 2 (nodeAt (spec2 1 2 4) [0, 0])).drop 2).any (dfsOpt (spec2 1 2 4) 9 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec2 1 2 4) 10 2 (nodeAt (spec2 1 2 4) [0, 0]) = false :=
  node_of_kids (spec2 1 2 4) [0, 0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 0] 0 9 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 0] 1 9 n_0_0_1)
      (t_0_0)))

theorem t_0_1 :
    ((expand (spec2 1 2 4) 2 (nodeAt (spec2 1 2 4) [0, 1])).drop 4).any (dfsOpt (spec2 1 2 4) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec2 1 2 4) 10 2 (nodeAt (spec2 1 2 4) [0, 1]) = false :=
  node_of_kids (spec2 1 2 4) [0, 1] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 1] 0 9 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0, 1] 1 9 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0, 1] 2 9 n_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 2 4) [0, 1] 3 9 n_0_1_3)
      (t_0_1)))))

theorem t_0_2 :
    ((expand (spec2 1 2 4) 2 (nodeAt (spec2 1 2 4) [0, 2])).drop 1).any (dfsOpt (spec2 1 2 4) 9 3) = false := by
  decide +kernel

theorem n_0_2 :
    dfsOpt (spec2 1 2 4) 10 2 (nodeAt (spec2 1 2 4) [0, 2]) = false :=
  node_of_kids (spec2 1 2 4) [0, 2] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0, 2] 0 9 n_0_2_0)
      (t_0_2))

theorem t_0 :
    ((expand (spec2 1 2 4) 1 (nodeAt (spec2 1 2 4) [0])).drop 3).any (dfsOpt (spec2 1 2 4) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec2 1 2 4) 11 1 (nodeAt (spec2 1 2 4) [0]) = false :=
  node_of_kids (spec2 1 2 4) [0] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [0] 0 10 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 2 4) [0] 1 10 n_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 2 4) [0] 2 10 n_0_2)
      (t_0))))

theorem t :
    ((expand (spec2 1 2 4) 0 (nodeAt (spec2 1 2 4) [])).drop 1).any (dfsOpt (spec2 1 2 4) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec2 1 2 4) 12 0 (nodeAt (spec2 1 2 4) []) = false :=
  node_of_kids (spec2 1 2 4) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 2 4) [] 0 11 n_0)
      (t))

theorem search : dfs (spec2 1 2 4) 12 0 init = false :=
  dfs_of_root _ _ n

end Pattern124

end SevenGram

end Conway99
