module

public import Conway99.SevenSearch.Traceless

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Pattern016

open GramSearch

theorem c_0_0_0_1_0x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 1, 0])).drop 0).take 7).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x1 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 1, 0])).drop 7).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_0 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 1, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 1, 0] 6
    (any_drop_split _ _ 0 7 c_0_0_0_1_0x0
      (c_0_0_0_1_0x1))

theorem c_0_0_0_2_0x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 2, 0])).drop 0).take 7).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x1 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 2, 0])).drop 7).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_2_0 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 2, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 2, 0] 6
    (any_drop_split _ _ 0 7 c_0_0_0_2_0x0
      (c_0_0_0_2_0x1))

theorem c_0_0_0_5_0x0 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 5, 0])).drop 0).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_5_0 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 5, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 5, 0] 6
    (c_0_0_0_5_0x0)

theorem c_0_0_0_5_1x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 5, 1])).drop 0).take 2).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_5_1x1 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 5, 1])).drop 2).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_5_1 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 5, 1]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 5, 1] 6
    (any_drop_split _ _ 0 2 c_0_0_0_5_1x0
      (c_0_0_0_5_1x1))

theorem c_0_0_0_5_2x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 5, 2])).drop 0).take 3).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_5_2x1 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 5, 2])).drop 3).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_5_2 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 5, 2]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 5, 2] 6
    (any_drop_split _ _ 0 3 c_0_0_0_5_2x0
      (c_0_0_0_5_2x1))

theorem c_0_0_0_6_0x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 6, 0])).drop 0).take 2).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_6_0x1 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 6, 0])).drop 2).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_6_0 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 6, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 6, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_0_6_0x0
      (c_0_0_0_6_0x1))

theorem c_0_0_0_6_1x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 6, 1])).drop 0).take 3).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_6_1x1 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 6, 1])).drop 3).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_6_1 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 6, 1]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 6, 1] 6
    (any_drop_split _ _ 0 3 c_0_0_0_6_1x0
      (c_0_0_0_6_1x1))

theorem c_0_0_0_6_2x0 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 6, 2])).drop 0).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_6_2 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 0, 6, 2]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 6, 2] 6
    (c_0_0_0_6_2x0)

theorem c_0_0_1_0_0x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 1, 0, 0])).drop 0).take 7).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_0x1 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 0, 1, 0, 0])).drop 7).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_0 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 1, 0, 0] 6
    (any_drop_split _ _ 0 7 c_0_0_1_0_0x0
      (c_0_0_1_0_0x1))

theorem c_0_1_0_1_0x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_0x1 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 1, 0])).drop 1).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_0x2 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 1, 0])).drop 2).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_0x3 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 1, 0])).drop 3).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_1_0 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 1, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 0, 1, 0] 6
    (any_drop_split _ _ 0 1 c_0_1_0_1_0x0
      (any_drop_split _ _ 1 1 c_0_1_0_1_0x1
      (any_drop_split _ _ 2 1 c_0_1_0_1_0x2
      (c_0_1_0_1_0x3))))

theorem c_0_1_0_2_0x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 2, 0])).drop 0).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_0x1 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 2, 0])).drop 1).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_0x2 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 2, 0])).drop 2).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_0x3 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 2, 0])).drop 3).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_2_0 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 1, 0, 2, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 0, 2, 0] 6
    (any_drop_split _ _ 0 1 c_0_1_0_2_0x0
      (any_drop_split _ _ 1 1 c_0_1_0_2_0x1
      (any_drop_split _ _ 2 1 c_0_1_0_2_0x2
      (c_0_1_0_2_0x3))))

theorem c_0_1_1_0_0x0 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 1, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_0x1 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 1, 0, 0])).drop 1).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_0x2 :
    (((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 1, 0, 0])).drop 2).take 1).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_0x3 :
    ((expand (spec2 0 1 6) 5 (nodeAt (spec2 0 1 6) [0, 1, 1, 0, 0])).drop 3).any (dfsOpt (spec2 0 1 6) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_0_0 :
    dfsOpt (spec2 0 1 6) 7 5 (nodeAt (spec2 0 1 6) [0, 1, 1, 0, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 1, 0, 0] 6
    (any_drop_split _ _ 0 1 c_0_1_1_0_0x0
      (any_drop_split _ _ 1 1 c_0_1_1_0_0x1
      (any_drop_split _ _ 2 1 c_0_1_1_0_0x2
      (c_0_1_1_0_0x3))))

theorem c_0_0_0_1x1 :
    ((expand (spec2 0 1 6) 4 (nodeAt (spec2 0 1 6) [0, 0, 0, 1])).drop 1).any (dfsOpt (spec2 0 1 6) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_1 :
    dfsOpt (spec2 0 1 6) 8 4 (nodeAt (spec2 0 1 6) [0, 0, 0, 1]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 0, 0, 1] 0 7 n_0_0_0_1_0)
      (c_0_0_0_1x1))

theorem c_0_0_0_2x1 :
    ((expand (spec2 0 1 6) 4 (nodeAt (spec2 0 1 6) [0, 0, 0, 2])).drop 1).any (dfsOpt (spec2 0 1 6) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_2 :
    dfsOpt (spec2 0 1 6) 8 4 (nodeAt (spec2 0 1 6) [0, 0, 0, 2]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 0, 0, 2] 0 7 n_0_0_0_2_0)
      (c_0_0_0_2x1))

theorem c_0_0_0_5x3 :
    ((expand (spec2 0 1 6) 4 (nodeAt (spec2 0 1 6) [0, 0, 0, 5])).drop 3).any (dfsOpt (spec2 0 1 6) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_5 :
    dfsOpt (spec2 0 1 6) 8 4 (nodeAt (spec2 0 1 6) [0, 0, 0, 5]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 0, 0, 5] 0 7 n_0_0_0_5_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 1 6) [0, 0, 0, 5] 1 7 n_0_0_0_5_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 1 6) [0, 0, 0, 5] 2 7 n_0_0_0_5_2)
      (c_0_0_0_5x3))))

theorem c_0_0_0_6x3 :
    ((expand (spec2 0 1 6) 4 (nodeAt (spec2 0 1 6) [0, 0, 0, 6])).drop 3).any (dfsOpt (spec2 0 1 6) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_6 :
    dfsOpt (spec2 0 1 6) 8 4 (nodeAt (spec2 0 1 6) [0, 0, 0, 6]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0, 6] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 0, 0, 6] 0 7 n_0_0_0_6_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 1 6) [0, 0, 0, 6] 1 7 n_0_0_0_6_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 1 6) [0, 0, 0, 6] 2 7 n_0_0_0_6_2)
      (c_0_0_0_6x3))))

theorem c_0_0_1_0x1 :
    ((expand (spec2 0 1 6) 4 (nodeAt (spec2 0 1 6) [0, 0, 1, 0])).drop 1).any (dfsOpt (spec2 0 1 6) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (spec2 0 1 6) 8 4 (nodeAt (spec2 0 1 6) [0, 0, 1, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 1, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 0, 1, 0] 0 7 n_0_0_1_0_0)
      (c_0_0_1_0x1))

theorem c_0_1_0_1x1 :
    ((expand (spec2 0 1 6) 4 (nodeAt (spec2 0 1 6) [0, 1, 0, 1])).drop 1).any (dfsOpt (spec2 0 1 6) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_1 :
    dfsOpt (spec2 0 1 6) 8 4 (nodeAt (spec2 0 1 6) [0, 1, 0, 1]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 1, 0, 1] 0 7 n_0_1_0_1_0)
      (c_0_1_0_1x1))

theorem c_0_1_0_2x1 :
    ((expand (spec2 0 1 6) 4 (nodeAt (spec2 0 1 6) [0, 1, 0, 2])).drop 1).any (dfsOpt (spec2 0 1 6) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_2 :
    dfsOpt (spec2 0 1 6) 8 4 (nodeAt (spec2 0 1 6) [0, 1, 0, 2]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 1, 0, 2] 0 7 n_0_1_0_2_0)
      (c_0_1_0_2x1))

theorem c_0_1_1_0x1 :
    ((expand (spec2 0 1 6) 4 (nodeAt (spec2 0 1 6) [0, 1, 1, 0])).drop 1).any (dfsOpt (spec2 0 1 6) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_0 :
    dfsOpt (spec2 0 1 6) 8 4 (nodeAt (spec2 0 1 6) [0, 1, 1, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 1, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 1, 1, 0] 0 7 n_0_1_1_0_0)
      (c_0_1_1_0x1))

theorem c_0_0_0x0 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 0])).drop 3).take 2).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_0_0x6 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 0])).drop 7).take 3).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_0_0x7 :
    ((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 0])).drop 10).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec2 0 1 6) 9 3 (nodeAt (spec2 0 1 6) [0, 0, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 0] 8
    (any_drop_split _ _ 0 1 c_0_0_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 1 6) [0, 0, 0] 1 8 n_0_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 1 6) [0, 0, 0] 2 8 n_0_0_0_2)
      (any_drop_split _ _ 3 2 c_0_0_0x3
      (any_drop_split _ _ 5 1 (heavy_step (spec2 0 1 6) [0, 0, 0] 5 8 n_0_0_0_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 0 1 6) [0, 0, 0] 6 8 n_0_0_0_6)
      (any_drop_split _ _ 7 3 c_0_0_0x6
      (c_0_0_0x7))))))))

theorem c_0_0_1x1 :
    ((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 1])).drop 1).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec2 0 1 6) 9 3 (nodeAt (spec2 0 1 6) [0, 0, 1]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 0, 1] 0 8 n_0_0_1_0)
      (c_0_0_1x1))

theorem c_0_0_2x0 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 2])).drop 0).take 2).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 2])).drop 2).take 2).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    ((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 2])).drop 4).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (spec2 0 1 6) 9 3 (nodeAt (spec2 0 1 6) [0, 0, 2]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 2] 8
    (any_drop_split _ _ 0 2 c_0_0_2x0
      (any_drop_split _ _ 2 2 c_0_0_2x1
      (c_0_0_2x2)))

theorem c_0_0_3x0 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 3])).drop 0).take 2).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 3])).drop 2).take 2).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 3])).drop 4).take 7).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_0_3x3 :
    ((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 0, 3])).drop 11).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (spec2 0 1 6) 9 3 (nodeAt (spec2 0 1 6) [0, 0, 3]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0, 3] 8
    (any_drop_split _ _ 0 2 c_0_0_3x0
      (any_drop_split _ _ 2 2 c_0_0_3x1
      (any_drop_split _ _ 4 7 c_0_0_3x2
      (c_0_0_3x3))))

theorem c_0_1_0x0 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 1, 0])).drop 3).take 2).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    ((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 1, 0])).drop 5).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (spec2 0 1 6) 9 3 (nodeAt (spec2 0 1 6) [0, 1, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 0] 8
    (any_drop_split _ _ 0 1 c_0_1_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 1 6) [0, 1, 0] 1 8 n_0_1_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 1 6) [0, 1, 0] 2 8 n_0_1_0_2)
      (any_drop_split _ _ 3 2 c_0_1_0x3
      (c_0_1_0x4)))))

theorem c_0_1_1x1 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 1, 1])).drop 1).take 5).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    ((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 1, 1])).drop 6).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec2 0 1 6) 9 3 (nodeAt (spec2 0 1 6) [0, 1, 1]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 1, 1] 0 8 n_0_1_1_0)
      (any_drop_split _ _ 1 5 c_0_1_1x1
      (c_0_1_1x2)))

theorem c_0_1_2x0 :
    (((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 1, 2])).drop 0).take 2).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    ((expand (spec2 0 1 6) 3 (nodeAt (spec2 0 1 6) [0, 1, 2])).drop 2).any (dfsOpt (spec2 0 1 6) 8 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (spec2 0 1 6) 9 3 (nodeAt (spec2 0 1 6) [0, 1, 2]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1, 2] 8
    (any_drop_split _ _ 0 2 c_0_1_2x0
      (c_0_1_2x1))

theorem c_0_0x4 :
    ((expand (spec2 0 1 6) 2 (nodeAt (spec2 0 1 6) [0, 0])).drop 4).any (dfsOpt (spec2 0 1 6) 9 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec2 0 1 6) 10 2 (nodeAt (spec2 0 1 6) [0, 0]) = false :=
  node_of_kids (spec2 0 1 6) [0, 0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 0] 0 9 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 1 6) [0, 0] 1 9 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 1 6) [0, 0] 2 9 n_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 0 1 6) [0, 0] 3 9 n_0_0_3)
      (c_0_0x4)))))

theorem c_0_1x3 :
    ((expand (spec2 0 1 6) 2 (nodeAt (spec2 0 1 6) [0, 1])).drop 3).any (dfsOpt (spec2 0 1 6) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec2 0 1 6) 10 2 (nodeAt (spec2 0 1 6) [0, 1]) = false :=
  node_of_kids (spec2 0 1 6) [0, 1] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0, 1] 0 9 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 1 6) [0, 1] 1 9 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 0 1 6) [0, 1] 2 9 n_0_1_2)
      (c_0_1x3))))

theorem c_0x2 :
    ((expand (spec2 0 1 6) 1 (nodeAt (spec2 0 1 6) [0])).drop 2).any (dfsOpt (spec2 0 1 6) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec2 0 1 6) 11 1 (nodeAt (spec2 0 1 6) [0]) = false :=
  node_of_kids (spec2 0 1 6) [0] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [0] 0 10 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 0 1 6) [0] 1 10 n_0_1)
      (c_0x2)))

theorem t :
    ((expand (spec2 0 1 6) 0 (nodeAt (spec2 0 1 6) [])).drop 1).any (dfsOpt (spec2 0 1 6) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec2 0 1 6) 12 0 (nodeAt (spec2 0 1 6) []) = false :=
  node_of_kids (spec2 0 1 6) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec2 0 1 6) [] 0 11 n_0)
      (t))

theorem search : dfs (spec2 0 1 6) 12 0 init = false :=
  dfs_of_root _ _ n

end Pattern016

end SevenGram

end Conway99
