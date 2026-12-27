module

public import Conway99.SevenSearch.Pattern124

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Pattern133

open GramSearch

theorem c_0_0_0_0_8x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 0, 8])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x1 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 0, 8])).drop 1).take 1).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x2 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 0, 8])).drop 2).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_8 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 0, 8]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 0, 8] 6
    (any_drop_split _ _ 0 1 c_0_0_0_0_8x0
      (any_drop_split _ _ 1 1 c_0_0_0_0_8x1
      (c_0_0_0_0_8x2)))

theorem c_0_0_0_0_9x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 0, 9])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x1 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 0, 9])).drop 1).take 1).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x2 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 0, 9])).drop 2).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_9 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 0, 9]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 0, 9] 6
    (any_drop_split _ _ 0 1 c_0_0_0_0_9x0
      (any_drop_split _ _ 1 1 c_0_0_0_0_9x1
      (c_0_0_0_0_9x2)))

theorem c_0_0_0_1_2x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 2])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x1 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 2])).drop 1).take 2).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x2 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 2])).drop 3).take 2).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x3 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 2])).drop 5).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_2 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 2]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 1, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_0_1_2x0
      (any_drop_split _ _ 1 2 c_0_0_0_1_2x1
      (any_drop_split _ _ 3 2 c_0_0_0_1_2x2
      (c_0_0_0_1_2x3))))

theorem c_0_0_0_1_4x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 4])).drop 0).take 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x1 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 4])).drop 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_4 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 4]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 1, 4] 6
    (any_drop_split _ _ 0 3 c_0_0_0_1_4x0
      (c_0_0_0_1_4x1))

theorem c_0_0_0_1_7x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 7])).drop 0).take 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x1 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 7])).drop 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_7 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 1, 7]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 1, 7] 6
    (any_drop_split _ _ 0 3 c_0_0_0_1_7x0
      (c_0_0_0_1_7x1))

theorem c_0_0_0_2_2x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 2, 2])).drop 0).take 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x1 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 2, 2])).drop 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_2_2 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 2, 2]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 2, 2] 6
    (any_drop_split _ _ 0 3 c_0_0_0_2_2x0
      (c_0_0_0_2_2x1))

theorem c_0_0_0_2_4x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 2, 4])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x1 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 2, 4])).drop 1).take 1).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x2 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 2, 4])).drop 2).take 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x3 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 2, 4])).drop 5).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_2_4 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 2, 4]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 2, 4] 6
    (any_drop_split _ _ 0 1 c_0_0_0_2_4x0
      (any_drop_split _ _ 1 1 c_0_0_0_2_4x1
      (any_drop_split _ _ 2 3 c_0_0_0_2_4x2
      (c_0_0_0_2_4x3))))

theorem c_0_0_0_3_0x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 3, 0])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x1 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 3, 0])).drop 1).take 2).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x2 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 3, 0])).drop 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_3_0 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 0, 3, 0]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 3, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_0_3_0x0
      (any_drop_split _ _ 1 2 c_0_0_0_3_0x1
      (c_0_0_0_3_0x2)))

theorem c_0_0_1_0_3x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 1, 0, 3])).drop 0).take 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_3x1 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 1, 0, 3])).drop 3).take 2).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_3x2 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 1, 0, 3])).drop 5).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_3 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 1, 0, 3]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 1, 0, 3] 6
    (any_drop_split _ _ 0 3 c_0_0_1_0_3x0
      (any_drop_split _ _ 3 2 c_0_0_1_0_3x1
      (c_0_0_1_0_3x2)))

theorem c_0_0_1_0_7x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 1, 0, 7])).drop 0).take 4).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_7x1 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 0, 1, 0, 7])).drop 4).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_7 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 0, 1, 0, 7]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 1, 0, 7] 6
    (any_drop_split _ _ 0 4 c_0_0_1_0_7x0
      (c_0_0_1_0_7x1))

theorem c_0_1_1_3_4x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 4])).drop 0).take 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_3_4x1 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 4])).drop 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_3_4 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 4]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 1, 3, 4] 6
    (any_drop_split _ _ 0 3 c_0_1_1_3_4x0
      (c_0_1_1_3_4x1))

theorem c_0_1_1_3_7x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 7])).drop 0).take 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_3_7x1 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 7])).drop 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_3_7 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 7]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 1, 3, 7] 6
    (any_drop_split _ _ 0 3 c_0_1_1_3_7x0
      (c_0_1_1_3_7x1))

theorem c_0_1_1_3_8x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 8])).drop 0).take 3).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_3_8x1 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 8])).drop 3).take 2).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_3_8x2 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 8])).drop 5).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_3_8 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 1, 1, 3, 8]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 1, 3, 8] 6
    (any_drop_split _ _ 0 3 c_0_1_1_3_8x0
      (any_drop_split _ _ 3 2 c_0_1_1_3_8x1
      (c_0_1_1_3_8x2)))

theorem c_0_1_3_1_6x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 3, 1, 6])).drop 0).take 4).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_1_6x1 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 3, 1, 6])).drop 4).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_1_6 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 1, 3, 1, 6]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 3, 1, 6] 6
    (any_drop_split _ _ 0 4 c_0_1_3_1_6x0
      (c_0_1_3_1_6x1))

theorem c_0_1_3_1_7x0 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 3, 1, 7])).drop 0).take 4).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_1_7x1 :
    (((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 3, 1, 7])).drop 4).take 2).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_1_7x2 :
    ((expand (spec2 1 3 3) 5 (nodeAt (spec2 1 3 3) [0, 1, 3, 1, 7])).drop 6).any (dfsOpt (spec2 1 3 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_1_7 :
    dfsOpt (spec2 1 3 3) 7 5 (nodeAt (spec2 1 3 3) [0, 1, 3, 1, 7]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 3, 1, 7] 6
    (any_drop_split _ _ 0 4 c_0_1_3_1_7x0
      (any_drop_split _ _ 4 2 c_0_1_3_1_7x1
      (c_0_1_3_1_7x2)))

theorem c_0_0_0_0x0 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 0])).drop 0).take 8).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_0x3 :
    ((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 0])).drop 10).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_0 :
    dfsOpt (spec2 1 3 3) 8 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 0]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 0] 7
    (any_drop_split _ _ 0 8 c_0_0_0_0x0
      (any_drop_split _ _ 8 1 (heavy_step (spec2 1 3 3) [0, 0, 0, 0] 8 7 n_0_0_0_0_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec2 1 3 3) [0, 0, 0, 0] 9 7 n_0_0_0_0_9)
      (c_0_0_0_0x3))))

theorem c_0_0_0_1x0 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 1])).drop 0).take 2).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_1x2 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 1])).drop 3).take 1).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_1x4 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 1])).drop 5).take 2).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_1x6 :
    ((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 1])).drop 8).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_1 :
    dfsOpt (spec2 1 3 3) 8 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 1]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 1] 7
    (any_drop_split _ _ 0 2 c_0_0_0_1x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 3 3) [0, 0, 0, 1] 2 7 n_0_0_0_1_2)
      (any_drop_split _ _ 3 1 c_0_0_0_1x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 3 3) [0, 0, 0, 1] 4 7 n_0_0_0_1_4)
      (any_drop_split _ _ 5 2 c_0_0_0_1x4
      (any_drop_split _ _ 7 1 (heavy_step (spec2 1 3 3) [0, 0, 0, 1] 7 7 n_0_0_0_1_7)
      (c_0_0_0_1x6)))))))

theorem c_0_0_0_2x0 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 2])).drop 0).take 2).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_2x2 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 2])).drop 3).take 1).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_2x4 :
    ((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 2])).drop 5).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_2 :
    dfsOpt (spec2 1 3 3) 8 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 2]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 2] 7
    (any_drop_split _ _ 0 2 c_0_0_0_2x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 3 3) [0, 0, 0, 2] 2 7 n_0_0_0_2_2)
      (any_drop_split _ _ 3 1 c_0_0_0_2x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 3 3) [0, 0, 0, 2] 4 7 n_0_0_0_2_4)
      (c_0_0_0_2x4)))))

theorem c_0_0_0_3x1 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 3])).drop 1).take 1).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_3x2 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 3])).drop 2).take 4).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_3x3 :
    ((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 3])).drop 6).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_3 :
    dfsOpt (spec2 1 3 3) 8 4 (nodeAt (spec2 1 3 3) [0, 0, 0, 3]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 3 3) [0, 0, 0, 3] 0 7 n_0_0_0_3_0)
      (any_drop_split _ _ 1 1 c_0_0_0_3x1
      (any_drop_split _ _ 2 4 c_0_0_0_3x2
      (c_0_0_0_3x3))))

theorem c_0_0_1_0x0 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x1 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 1, 0])).drop 1).take 1).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x2 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 1, 0])).drop 2).take 1).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x4 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 1, 0])).drop 4).take 3).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem t_0_0_1_0 :
    ((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 0, 1, 0])).drop 8).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (spec2 1 3 3) 8 4 (nodeAt (spec2 1 3 3) [0, 0, 1, 0]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 1, 0] 7
    (any_drop_split _ _ 0 1 c_0_0_1_0x0
      (any_drop_split _ _ 1 1 c_0_0_1_0x1
      (any_drop_split _ _ 2 1 c_0_0_1_0x2
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 3 3) [0, 0, 1, 0] 3 7 n_0_0_1_0_3)
      (any_drop_split _ _ 4 3 c_0_0_1_0x4
      (any_drop_split _ _ 7 1 (heavy_step (spec2 1 3 3) [0, 0, 1, 0] 7 7 n_0_0_1_0_7)
      (t_0_0_1_0)))))))

theorem c_0_1_1_3x0 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 1, 1, 3])).drop 0).take 4).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_3x2 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 1, 1, 3])).drop 5).take 2).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem t_0_1_1_3 :
    ((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 1, 1, 3])).drop 9).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_3 :
    dfsOpt (spec2 1 3 3) 8 4 (nodeAt (spec2 1 3 3) [0, 1, 1, 3]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 1, 3] 7
    (any_drop_split _ _ 0 4 c_0_1_1_3x0
      (any_drop_split _ _ 4 1 (heavy_step (spec2 1 3 3) [0, 1, 1, 3] 4 7 n_0_1_1_3_4)
      (any_drop_split _ _ 5 2 c_0_1_1_3x2
      (any_drop_split _ _ 7 1 (heavy_step (spec2 1 3 3) [0, 1, 1, 3] 7 7 n_0_1_1_3_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec2 1 3 3) [0, 1, 1, 3] 8 7 n_0_1_1_3_8)
      (t_0_1_1_3))))))

theorem c_0_1_3_1x0 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 1, 3, 1])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_1x1 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 1, 3, 1])).drop 1).take 2).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_1x2 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 1, 3, 1])).drop 3).take 2).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_1x3 :
    (((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 1, 3, 1])).drop 5).take 1).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem t_0_1_3_1 :
    ((expand (spec2 1 3 3) 4 (nodeAt (spec2 1 3 3) [0, 1, 3, 1])).drop 8).any (dfsOpt (spec2 1 3 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_1 :
    dfsOpt (spec2 1 3 3) 8 4 (nodeAt (spec2 1 3 3) [0, 1, 3, 1]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 3, 1] 7
    (any_drop_split _ _ 0 1 c_0_1_3_1x0
      (any_drop_split _ _ 1 2 c_0_1_3_1x1
      (any_drop_split _ _ 3 2 c_0_1_3_1x2
      (any_drop_split _ _ 5 1 c_0_1_3_1x3
      (any_drop_split _ _ 6 1 (heavy_step (spec2 1 3 3) [0, 1, 3, 1] 6 7 n_0_1_3_1_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec2 1 3 3) [0, 1, 3, 1] 7 7 n_0_1_3_1_7)
      (t_0_1_3_1)))))))

theorem t_0_0_0 :
    ((expand (spec2 1 3 3) 3 (nodeAt (spec2 1 3 3) [0, 0, 0])).drop 4).any (dfsOpt (spec2 1 3 3) 8 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec2 1 3 3) 9 3 (nodeAt (spec2 1 3 3) [0, 0, 0]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 3 3) [0, 0, 0] 0 8 n_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 3 3) [0, 0, 0] 1 8 n_0_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 1 3 3) [0, 0, 0] 2 8 n_0_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 3 3) [0, 0, 0] 3 8 n_0_0_0_3)
      (t_0_0_0)))))

theorem t_0_0_1 :
    ((expand (spec2 1 3 3) 3 (nodeAt (spec2 1 3 3) [0, 0, 1])).drop 1).any (dfsOpt (spec2 1 3 3) 8 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec2 1 3 3) 9 3 (nodeAt (spec2 1 3 3) [0, 0, 1]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 3 3) [0, 0, 1] 0 8 n_0_0_1_0)
      (t_0_0_1))

theorem c_0_1_1x0 :
    (((expand (spec2 1 3 3) 3 (nodeAt (spec2 1 3 3) [0, 1, 1])).drop 0).take 3).any (dfsOpt (spec2 1 3 3) 8 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    ((expand (spec2 1 3 3) 3 (nodeAt (spec2 1 3 3) [0, 1, 1])).drop 4).any (dfsOpt (spec2 1 3 3) 8 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec2 1 3 3) 9 3 (nodeAt (spec2 1 3 3) [0, 1, 1]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 1] 8
    (any_drop_split _ _ 0 3 c_0_1_1x0
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 3 3) [0, 1, 1] 3 8 n_0_1_1_3)
      (c_0_1_1x2)))

theorem c_0_1_3x0 :
    (((expand (spec2 1 3 3) 3 (nodeAt (spec2 1 3 3) [0, 1, 3])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 8 4) = false := by
  decide +kernel

theorem t_0_1_3 :
    ((expand (spec2 1 3 3) 3 (nodeAt (spec2 1 3 3) [0, 1, 3])).drop 2).any (dfsOpt (spec2 1 3 3) 8 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (spec2 1 3 3) 9 3 (nodeAt (spec2 1 3 3) [0, 1, 3]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1, 3] 8
    (any_drop_split _ _ 0 1 c_0_1_3x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 3 3) [0, 1, 3] 1 8 n_0_1_3_1)
      (t_0_1_3)))

theorem t_0_0 :
    ((expand (spec2 1 3 3) 2 (nodeAt (spec2 1 3 3) [0, 0])).drop 2).any (dfsOpt (spec2 1 3 3) 9 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec2 1 3 3) 10 2 (nodeAt (spec2 1 3 3) [0, 0]) = false :=
  node_of_kids (spec2 1 3 3) [0, 0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 3 3) [0, 0] 0 9 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 3 3) [0, 0] 1 9 n_0_0_1)
      (t_0_0)))

theorem c_0_1x0 :
    (((expand (spec2 1 3 3) 2 (nodeAt (spec2 1 3 3) [0, 1])).drop 0).take 1).any (dfsOpt (spec2 1 3 3) 9 3) = false := by
  decide +kernel

theorem c_0_1x2 :
    (((expand (spec2 1 3 3) 2 (nodeAt (spec2 1 3 3) [0, 1])).drop 2).take 1).any (dfsOpt (spec2 1 3 3) 9 3) = false := by
  decide +kernel

theorem t_0_1 :
    ((expand (spec2 1 3 3) 2 (nodeAt (spec2 1 3 3) [0, 1])).drop 4).any (dfsOpt (spec2 1 3 3) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec2 1 3 3) 10 2 (nodeAt (spec2 1 3 3) [0, 1]) = false :=
  node_of_kids (spec2 1 3 3) [0, 1] 9
    (any_drop_split _ _ 0 1 c_0_1x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 3 3) [0, 1] 1 9 n_0_1_1)
      (any_drop_split _ _ 2 1 c_0_1x2
      (any_drop_split _ _ 3 1 (heavy_step (spec2 1 3 3) [0, 1] 3 9 n_0_1_3)
      (t_0_1)))))

theorem c_0x2 :
    ((expand (spec2 1 3 3) 1 (nodeAt (spec2 1 3 3) [0])).drop 2).any (dfsOpt (spec2 1 3 3) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec2 1 3 3) 11 1 (nodeAt (spec2 1 3 3) [0]) = false :=
  node_of_kids (spec2 1 3 3) [0] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 3 3) [0] 0 10 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 1 3 3) [0] 1 10 n_0_1)
      (c_0x2)))

theorem t :
    ((expand (spec2 1 3 3) 0 (nodeAt (spec2 1 3 3) [])).drop 1).any (dfsOpt (spec2 1 3 3) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec2 1 3 3) 12 0 (nodeAt (spec2 1 3 3) []) = false :=
  node_of_kids (spec2 1 3 3) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec2 1 3 3) [] 0 11 n_0)
      (t))

theorem search : dfs (spec2 1 3 3) 12 0 init = false :=
  dfs_of_root _ _ n

end Pattern133

end SevenGram

end Conway99
