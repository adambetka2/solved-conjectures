module

public import Conway99.SevenSearch.Pattern133

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Pattern223

open GramSearch

theorem c_0_0_0_0_0x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 0])).drop 1).take 7).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 0])).drop 8).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_0 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 0, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_0_0_0x0
      (any_drop_split _ _ 1 7 c_0_0_0_0_0x1
      (c_0_0_0_0_0x2)))

theorem c_0_0_0_0_1x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 1])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 1])).drop 2).take 1).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x2 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 1])).drop 3).take 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_1x3 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 1])).drop 9).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_1 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 0, 1] 6
    (any_drop_split _ _ 0 2 c_0_0_0_0_1x0
      (any_drop_split _ _ 2 1 c_0_0_0_0_1x1
      (any_drop_split _ _ 3 6 c_0_0_0_0_1x2
      (c_0_0_0_0_1x3))))

theorem c_0_0_0_0_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 2])).drop 0).take 1).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 2])).drop 1).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x2 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 2])).drop 3).take 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x3 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 2])).drop 9).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 0, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 0, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_0_0_2x0
      (any_drop_split _ _ 1 2 c_0_0_0_0_2x1
      (any_drop_split _ _ 3 6 c_0_0_0_0_2x2
      (c_0_0_0_0_2x3))))

theorem c_0_0_0_2_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 2, 2])).drop 0).take 1).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 2, 2])).drop 1).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x2 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 2, 2])).drop 3).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_2_2x3 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 2, 2])).drop 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_2_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 2, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 2, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_0_2_2x0
      (any_drop_split _ _ 1 2 c_0_0_0_2_2x1
      (any_drop_split _ _ 3 2 c_0_0_0_2_2x2
      (c_0_0_0_2_2x3))))

theorem c_0_0_0_3_4x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 3, 4])).drop 0).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 3, 4])).drop 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_3_4 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 3, 4]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 3, 4] 6
    (any_drop_split _ _ 0 3 c_0_0_0_3_4x0
      (c_0_0_0_3_4x1))

theorem c_0_0_0_4_0x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 4, 0])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 4, 0])).drop 2).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 4, 0])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_4_0 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 0, 4, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 4, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_0_4_0x0
      (any_drop_split _ _ 2 4 c_0_0_0_4_0x1
      (c_0_0_0_4_0x2)))

theorem c_0_0_1_0_0x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 0])).drop 0).take 1).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_0x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 0])).drop 1).take 7).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_0x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 0])).drop 8).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_0 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 0, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_1_0_0x0
      (any_drop_split _ _ 1 7 c_0_0_1_0_0x1
      (c_0_0_1_0_0x2)))

theorem c_0_0_1_0_1x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 1])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_1x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 1])).drop 2).take 1).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_1x2 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 1])).drop 3).take 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_1x3 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 1])).drop 9).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_1 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 0, 1] 6
    (any_drop_split _ _ 0 2 c_0_0_1_0_1x0
      (any_drop_split _ _ 2 1 c_0_0_1_0_1x1
      (any_drop_split _ _ 3 6 c_0_0_1_0_1x2
      (c_0_0_1_0_1x3))))

theorem c_0_0_1_0_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 2])).drop 0).take 1).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_2x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 2])).drop 1).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_2x2 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 2])).drop 3).take 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_0_2x3 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 2])).drop 9).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 0, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 0, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_1_0_2x0
      (any_drop_split _ _ 1 2 c_0_0_1_0_2x1
      (any_drop_split _ _ 3 6 c_0_0_1_0_2x2
      (c_0_0_1_0_2x3))))

theorem c_0_0_1_2_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 2, 2])).drop 0).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_2_2x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 2, 2])).drop 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_2_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 2, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 2, 2] 6
    (any_drop_split _ _ 0 3 c_0_0_1_2_2x0
      (c_0_0_1_2_2x1))

theorem c_0_0_1_3_4x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 3, 4])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_4x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 3, 4])).drop 2).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_4x2 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 3, 4])).drop 4).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_3_4x3 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 3, 4])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_3_4 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 3, 4]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 3, 4] 6
    (any_drop_split _ _ 0 2 c_0_0_1_3_4x0
      (any_drop_split _ _ 2 2 c_0_0_1_3_4x1
      (any_drop_split _ _ 4 2 c_0_0_1_3_4x2
      (c_0_0_1_3_4x3))))

theorem c_0_0_1_4_0x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 4, 0])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_4_0x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 4, 0])).drop 2).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_1_4_0x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 4, 0])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_4_0 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 1, 4, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 4, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_1_4_0x0
      (any_drop_split _ _ 2 4 c_0_0_1_4_0x1
      (c_0_0_1_4_0x2)))

theorem c_0_0_3_1_7x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 3, 1, 7])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_1_7x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 3, 1, 7])).drop 4).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_1_7x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 3, 1, 7])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_1_7 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 3, 1, 7]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 3, 1, 7] 6
    (any_drop_split _ _ 0 4 c_0_0_3_1_7x0
      (any_drop_split _ _ 4 2 c_0_0_3_1_7x1
      (c_0_0_3_1_7x2)))

theorem c_0_0_3_1_8x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 3, 1, 8])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_1_8x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 3, 1, 8])).drop 4).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_3_1_8x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 3, 1, 8])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_1_8 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 3, 1, 8]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 3, 1, 8] 6
    (any_drop_split _ _ 0 4 c_0_0_3_1_8x0
      (any_drop_split _ _ 4 2 c_0_0_3_1_8x1
      (c_0_0_3_1_8x2)))

theorem c_0_0_4_0_7x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 4, 0, 7])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_4_0_7x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 4, 0, 7])).drop 4).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_4_0_7x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 4, 0, 7])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_4_0_7 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 4, 0, 7]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 4, 0, 7] 6
    (any_drop_split _ _ 0 4 c_0_0_4_0_7x0
      (any_drop_split _ _ 4 2 c_0_0_4_0_7x1
      (c_0_0_4_0_7x2)))

theorem c_0_0_4_0_8x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 4, 0, 8])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_4_0_8x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 4, 0, 8])).drop 4).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_4_0_8x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 4, 0, 8])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_4_0_8 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 4, 0, 8]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 4, 0, 8] 6
    (any_drop_split _ _ 0 4 c_0_0_4_0_8x0
      (any_drop_split _ _ 4 2 c_0_0_4_0_8x1
      (c_0_0_4_0_8x2)))

theorem c_0_0_5_0_6x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 5, 0, 6])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_5_0_6x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 5, 0, 6])).drop 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_5_0_6 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 5, 0, 6]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 5, 0, 6] 6
    (any_drop_split _ _ 0 4 c_0_0_5_0_6x0
      (c_0_0_5_0_6x1))

theorem c_0_0_5_0_7x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 5, 0, 7])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_0_5_0_7x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 0, 5, 0, 7])).drop 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_0_5_0_7 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 0, 5, 0, 7]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 5, 0, 7] 6
    (any_drop_split _ _ 0 4 c_0_0_5_0_7x0
      (c_0_0_5_0_7x1))

theorem c_0_1_0_0_0x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 0, 0])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_0_0x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 0, 0])).drop 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_0_0 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 0, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0, 0, 0] 6
    (any_drop_split _ _ 0 2 c_0_1_0_0_0x0
      (c_0_1_0_0_0x1))

theorem c_0_1_0_1_0x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 0])).drop 0).take 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_0x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 0])).drop 5).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_0x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 0])).drop 7).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_1_0 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0, 1, 0] 6
    (any_drop_split _ _ 0 5 c_0_1_0_1_0x0
      (any_drop_split _ _ 5 2 c_0_1_0_1_0x1
      (c_0_1_0_1_0x2)))

theorem c_0_1_0_1_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 2])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_2x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 2])).drop 2).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_2x2 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 2])).drop 5).take 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_2x3 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 2])).drop 11).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_1_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0, 1, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_0_1_2x0
      (any_drop_split _ _ 2 3 c_0_1_0_1_2x1
      (any_drop_split _ _ 5 6 c_0_1_0_1_2x2
      (c_0_1_0_1_2x3))))

theorem c_0_1_0_1_3x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 3])).drop 0).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_3x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 3])).drop 3).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_1_3x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 3])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_1_3 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 1, 3]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0, 1, 3] 6
    (any_drop_split _ _ 0 3 c_0_1_0_1_3x0
      (any_drop_split _ _ 3 3 c_0_1_0_1_3x1
      (c_0_1_0_1_3x2)))

theorem c_0_1_0_2_3x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 2, 3])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_3x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 2, 3])).drop 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_2_3 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 0, 2, 3]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0, 2, 3] 6
    (any_drop_split _ _ 0 4 c_0_1_0_2_3x0
      (c_0_1_0_2_3x1))

theorem c_0_1_1_0_2x0 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 0, 2])).drop 0).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_0_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 0, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 0, 2] 6
    (c_0_1_1_0_2x0)

theorem c_0_1_1_0_5x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 0, 5])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_0_5x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 0, 5])).drop 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_0_5 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 0, 5]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 0, 5] 6
    (any_drop_split _ _ 0 2 c_0_1_1_0_5x0
      (c_0_1_1_0_5x1))

theorem c_0_1_1_2_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 2, 2])).drop 0).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_2x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 2, 2])).drop 3).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_2x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 2, 2])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 2, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 2, 2] 6
    (any_drop_split _ _ 0 3 c_0_1_1_2_2x0
      (any_drop_split _ _ 3 3 c_0_1_1_2_2x1
      (c_0_1_1_2_2x2)))

theorem c_0_1_1_2_8x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 2, 8])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_8x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 2, 8])).drop 2).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_2_8x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 2, 8])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_2_8 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 2, 8]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 2, 8] 6
    (any_drop_split _ _ 0 2 c_0_1_1_2_8x0
      (any_drop_split _ _ 2 4 c_0_1_1_2_8x1
      (c_0_1_1_2_8x2)))

theorem c_0_1_1_5_5x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 5, 5])).drop 0).take 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_1_5_5x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 5, 5])).drop 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_5_5 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 5, 5]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 5, 5] 6
    (any_drop_split _ _ 0 5 c_0_1_1_5_5x0
      (c_0_1_1_5_5x1))

theorem c_0_1_1_5_8x0 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 5, 8])).drop 0).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_5_8 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 1, 5, 8]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 5, 8] 6
    (c_0_1_1_5_8x0)

theorem c_0_1_2_2_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 2, 2, 2])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_2_2x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 2, 2, 2])).drop 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_2_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 2, 2, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 2, 2, 2] 6
    (any_drop_split _ _ 0 4 c_0_1_2_2_2x0
      (c_0_1_2_2_2x1))

theorem c_0_1_2_2_7x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 2, 2, 7])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_2_2_7x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 2, 2, 7])).drop 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_2_7 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 2, 2, 7]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 2, 2, 7] 6
    (any_drop_split _ _ 0 4 c_0_1_2_2_7x0
      (c_0_1_2_2_7x1))

theorem c_0_1_3_0_0x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 0])).drop 0).take 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_0x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 0])).drop 5).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_0x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 0])).drop 7).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_0_0 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3, 0, 0] 6
    (any_drop_split _ _ 0 5 c_0_1_3_0_0x0
      (any_drop_split _ _ 5 2 c_0_1_3_0_0x1
      (c_0_1_3_0_0x2)))

theorem c_0_1_3_0_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 2])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_2x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 2])).drop 2).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_2x2 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 2])).drop 5).take 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_2x3 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 2])).drop 11).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_0_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3, 0, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_3_0_2x0
      (any_drop_split _ _ 2 3 c_0_1_3_0_2x1
      (any_drop_split _ _ 5 6 c_0_1_3_0_2x2
      (c_0_1_3_0_2x3))))

theorem c_0_1_3_0_3x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 3])).drop 0).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_3x1 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 3])).drop 3).take 3).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_0_3x2 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 3])).drop 6).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_0_3 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 0, 3]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3, 0, 3] 6
    (any_drop_split _ _ 0 3 c_0_1_3_0_3x0
      (any_drop_split _ _ 3 3 c_0_1_3_0_3x1
      (c_0_1_3_0_3x2)))

theorem c_0_1_3_1_0x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 1, 0])).drop 0).take 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_1_0x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 1, 0])).drop 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_1_0 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 1, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3, 1, 0] 6
    (any_drop_split _ _ 0 5 c_0_1_3_1_0x0
      (c_0_1_3_1_0x1))

theorem c_0_1_3_2_3x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 2, 3])).drop 0).take 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_3x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 2, 3])).drop 5).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_2_3 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 3, 2, 3]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3, 2, 3] 6
    (any_drop_split _ _ 0 5 c_0_1_3_2_3x0
      (c_0_1_3_2_3x1))

theorem c_0_1_4_1_2x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 4, 1, 2])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_4_1_2x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 4, 1, 2])).drop 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_4_1_2 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 4, 1, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 4, 1, 2] 6
    (any_drop_split _ _ 0 4 c_0_1_4_1_2x0
      (c_0_1_4_1_2x1))

theorem c_0_1_4_1_7x0 :
    (((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 4, 1, 7])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem c_0_1_4_1_7x1 :
    ((expand (spec2 2 2 3) 5 (nodeAt (spec2 2 2 3) [0, 1, 4, 1, 7])).drop 4).any (dfsOpt (spec2 2 2 3) 6 6) = false := by
  decide +kernel

theorem n_0_1_4_1_7 :
    dfsOpt (spec2 2 2 3) 7 5 (nodeAt (spec2 2 2 3) [0, 1, 4, 1, 7]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 4, 1, 7] 6
    (any_drop_split _ _ 0 4 c_0_1_4_1_7x0
      (c_0_1_4_1_7x1))

theorem c_0_0_0_0x3 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 0])).drop 3).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_0x4 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 0])).drop 4).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_0x5 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 0])).drop 5).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_0 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0, 0, 0] 0 7 n_0_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 0, 0, 0] 1 7 n_0_0_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 0, 0, 0] 2 7 n_0_0_0_0_2)
      (any_drop_split _ _ 3 1 c_0_0_0_0x3
      (any_drop_split _ _ 4 1 c_0_0_0_0x4
      (c_0_0_0_0x5))))))

theorem c_0_0_0_1x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 1])).drop 0).take 9).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_1x1 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 1])).drop 9).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_1 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 1] 7
    (any_drop_split _ _ 0 9 c_0_0_0_1x0
      (c_0_0_0_1x1))

theorem c_0_0_0_2x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 2])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_2x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 2])).drop 3).take 4).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_2x3 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 2])).drop 7).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_2 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 2] 7
    (any_drop_split _ _ 0 2 c_0_0_0_2x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 0, 0, 2] 2 7 n_0_0_0_2_2)
      (any_drop_split _ _ 3 4 c_0_0_0_2x2
      (c_0_0_0_2x3))))

theorem c_0_0_0_3x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 3])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_3x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 3])).drop 2).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_3x3 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 3])).drop 5).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_3 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 3]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 3] 7
    (any_drop_split _ _ 0 2 c_0_0_0_3x0
      (any_drop_split _ _ 2 2 c_0_0_0_3x1
      (any_drop_split _ _ 4 1 (heavy_step (spec2 2 2 3) [0, 0, 0, 3] 4 7 n_0_0_0_3_4)
      (c_0_0_0_3x3))))

theorem c_0_0_0_4x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 4])).drop 1).take 5).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_4x2 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 4])).drop 6).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_4 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 0, 4]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0, 0, 4] 0 7 n_0_0_0_4_0)
      (any_drop_split _ _ 1 5 c_0_0_0_4x1
      (c_0_0_0_4x2)))

theorem c_0_0_1_0x3 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 0])).drop 3).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x4 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 0])).drop 4).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x5 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 0])).drop 5).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0, 1, 0] 0 7 n_0_0_1_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 0, 1, 0] 1 7 n_0_0_1_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 0, 1, 0] 2 7 n_0_0_1_0_2)
      (any_drop_split _ _ 3 1 c_0_0_1_0x3
      (any_drop_split _ _ 4 1 c_0_0_1_0x4
      (c_0_0_1_0x5))))))

theorem c_0_0_1_1x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 1])).drop 0).take 10).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_1x1 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 1])).drop 10).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_1 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 1] 7
    (any_drop_split _ _ 0 10 c_0_0_1_1x0
      (c_0_0_1_1x1))

theorem c_0_0_1_2x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 2])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_2x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 2])).drop 3).take 5).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_2x3 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 2])).drop 8).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_2 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 2] 7
    (any_drop_split _ _ 0 2 c_0_0_1_2x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 0, 1, 2] 2 7 n_0_0_1_2_2)
      (any_drop_split _ _ 3 5 c_0_0_1_2x2
      (c_0_0_1_2x3))))

theorem c_0_0_1_3x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 3])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 3])).drop 2).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 3])).drop 3).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x4 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 3])).drop 5).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_3x5 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 3])).drop 8).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_3 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 3]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 3] 7
    (any_drop_split _ _ 0 2 c_0_0_1_3x0
      (any_drop_split _ _ 2 1 c_0_0_1_3x1
      (any_drop_split _ _ 3 1 c_0_0_1_3x2
      (any_drop_split _ _ 4 1 (heavy_step (spec2 2 2 3) [0, 0, 1, 3] 4 7 n_0_0_1_3_4)
      (any_drop_split _ _ 5 3 c_0_0_1_3x4
      (c_0_0_1_3x5))))))

theorem c_0_0_1_4x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 4])).drop 1).take 6).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_4x2 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 4])).drop 7).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_4 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 1, 4]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0, 1, 4] 0 7 n_0_0_1_4_0)
      (any_drop_split _ _ 1 6 c_0_0_1_4x1
      (c_0_0_1_4x2)))

theorem c_0_0_3_1x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 3, 1])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_1x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 3, 1])).drop 2).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_1x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 3, 1])).drop 3).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_3_1x3 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 3, 1])).drop 4).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem t_0_0_3_1 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 3, 1])).drop 9).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_1 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 3, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 3, 1] 7
    (any_drop_split _ _ 0 2 c_0_0_3_1x0
      (any_drop_split _ _ 2 1 c_0_0_3_1x1
      (any_drop_split _ _ 3 1 c_0_0_3_1x2
      (any_drop_split _ _ 4 3 c_0_0_3_1x3
      (any_drop_split _ _ 7 1 (heavy_step (spec2 2 2 3) [0, 0, 3, 1] 7 7 n_0_0_3_1_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec2 2 2 3) [0, 0, 3, 1] 8 7 n_0_0_3_1_8)
      (t_0_0_3_1)))))))

theorem c_0_0_4_0x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 4, 0])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_4_0x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 4, 0])).drop 2).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_4_0x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 4, 0])).drop 3).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_4_0x3 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 4, 0])).drop 4).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem t_0_0_4_0 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 4, 0])).drop 9).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_4_0 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 4, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 4, 0] 7
    (any_drop_split _ _ 0 2 c_0_0_4_0x0
      (any_drop_split _ _ 2 1 c_0_0_4_0x1
      (any_drop_split _ _ 3 1 c_0_0_4_0x2
      (any_drop_split _ _ 4 3 c_0_0_4_0x3
      (any_drop_split _ _ 7 1 (heavy_step (spec2 2 2 3) [0, 0, 4, 0] 7 7 n_0_0_4_0_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec2 2 2 3) [0, 0, 4, 0] 8 7 n_0_0_4_0_8)
      (t_0_0_4_0)))))))

theorem c_0_0_5_0x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 5, 0])).drop 0).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_5_0x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 5, 0])).drop 1).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_0_5_0x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 5, 0])).drop 4).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem t_0_0_5_0 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 0, 5, 0])).drop 8).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_0_5_0 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 0, 5, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 5, 0] 7
    (any_drop_split _ _ 0 1 c_0_0_5_0x0
      (any_drop_split _ _ 1 3 c_0_0_5_0x1
      (any_drop_split _ _ 4 2 c_0_0_5_0x2
      (any_drop_split _ _ 6 1 (heavy_step (spec2 2 2 3) [0, 0, 5, 0] 6 7 n_0_0_5_0_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec2 2 2 3) [0, 0, 5, 0] 7 7 n_0_0_5_0_7)
      (t_0_0_5_0))))))

theorem c_0_1_0_0x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 0])).drop 1).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_0x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 0])).drop 2).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_0x3 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 0])).drop 4).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_0 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 1, 0, 0] 0 7 n_0_1_0_0_0)
      (any_drop_split _ _ 1 1 c_0_1_0_0x1
      (any_drop_split _ _ 2 2 c_0_1_0_0x2
      (c_0_1_0_0x3))))

theorem c_0_1_0_1x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 1])).drop 1).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_1x4 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 1])).drop 4).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_1 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 1, 0, 1] 0 7 n_0_1_0_1_0)
      (any_drop_split _ _ 1 1 c_0_1_0_1x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 0, 1] 2 7 n_0_1_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 2 3) [0, 1, 0, 1] 3 7 n_0_1_0_1_3)
      (c_0_1_0_1x4)))))

theorem c_0_1_0_2x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 2])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_2x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 2])).drop 2).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_2x3 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 2])).drop 4).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_2 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 0, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0, 2] 7
    (any_drop_split _ _ 0 2 c_0_1_0_2x0
      (any_drop_split _ _ 2 1 c_0_1_0_2x1
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 2 3) [0, 1, 0, 2] 3 7 n_0_1_0_2_3)
      (c_0_1_0_2x3))))

theorem c_0_1_1_0x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 0])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_0x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 0])).drop 3).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_0x4 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 0])).drop 6).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_0 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 0] 7
    (any_drop_split _ _ 0 2 c_0_1_1_0x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 1, 0] 2 7 n_0_1_1_0_2)
      (any_drop_split _ _ 3 2 c_0_1_1_0x2
      (any_drop_split _ _ 5 1 (heavy_step (spec2 2 2 3) [0, 1, 1, 0] 5 7 n_0_1_1_0_5)
      (c_0_1_1_0x4)))))

theorem c_0_1_1_2x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 2])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_2x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 2])).drop 3).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_2x3 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 2])).drop 5).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem t_0_1_1_2 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 2])).drop 9).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_2 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 2] 7
    (any_drop_split _ _ 0 2 c_0_1_1_2x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 1, 2] 2 7 n_0_1_1_2_2)
      (any_drop_split _ _ 3 2 c_0_1_1_2x2
      (any_drop_split _ _ 5 3 c_0_1_1_2x3
      (any_drop_split _ _ 8 1 (heavy_step (spec2 2 2 3) [0, 1, 1, 2] 8 7 n_0_1_1_2_8)
      (t_0_1_1_2))))))

theorem c_0_1_1_5x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 5])).drop 0).take 4).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_5x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 5])).drop 4).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_5x3 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 5])).drop 6).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem t_0_1_1_5 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 5])).drop 9).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_5 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 1, 5]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1, 5] 7
    (any_drop_split _ _ 0 4 c_0_1_1_5x0
      (any_drop_split _ _ 4 1 c_0_1_1_5x1
      (any_drop_split _ _ 5 1 (heavy_step (spec2 2 2 3) [0, 1, 1, 5] 5 7 n_0_1_1_5_5)
      (any_drop_split _ _ 6 2 c_0_1_1_5x3
      (any_drop_split _ _ 8 1 (heavy_step (spec2 2 2 3) [0, 1, 1, 5] 8 7 n_0_1_1_5_8)
      (t_0_1_1_5))))))

theorem c_0_1_2_2x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 2, 2])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_2x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 2, 2])).drop 3).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_2x3 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 2, 2])).drop 6).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem t_0_1_2_2 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 2, 2])).drop 8).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_2 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 2, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 2, 2] 7
    (any_drop_split _ _ 0 2 c_0_1_2_2x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 2, 2] 2 7 n_0_1_2_2_2)
      (any_drop_split _ _ 3 3 c_0_1_2_2x2
      (any_drop_split _ _ 6 1 c_0_1_2_2x3
      (any_drop_split _ _ 7 1 (heavy_step (spec2 2 2 3) [0, 1, 2, 2] 7 7 n_0_1_2_2_7)
      (t_0_1_2_2))))))

theorem c_0_1_3_0x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 0])).drop 1).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_0x4 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 0])).drop 4).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_0 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 1, 3, 0] 0 7 n_0_1_3_0_0)
      (any_drop_split _ _ 1 1 c_0_1_3_0x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 3, 0] 2 7 n_0_1_3_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 2 3) [0, 1, 3, 0] 3 7 n_0_1_3_0_3)
      (c_0_1_3_0x4)))))

theorem c_0_1_3_1x1 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 1])).drop 1).take 6).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_1x2 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 1])).drop 7).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_1 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 1, 3, 1] 0 7 n_0_1_3_1_0)
      (any_drop_split _ _ 1 6 c_0_1_3_1x1
      (c_0_1_3_1x2)))

theorem c_0_1_3_2x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 2])).drop 0).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_2x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 2])).drop 4).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_2x3 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 2])).drop 7).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_2 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 3, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3, 2] 7
    (any_drop_split _ _ 0 3 c_0_1_3_2x0
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 2 3) [0, 1, 3, 2] 3 7 n_0_1_3_2_3)
      (any_drop_split _ _ 4 3 c_0_1_3_2x2
      (c_0_1_3_2x3))))

theorem c_0_1_4_1x0 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 4, 1])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_4_1x2 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 4, 1])).drop 3).take 3).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem c_0_1_4_1x3 :
    (((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 4, 1])).drop 6).take 1).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem t_0_1_4_1 :
    ((expand (spec2 2 2 3) 4 (nodeAt (spec2 2 2 3) [0, 1, 4, 1])).drop 8).any (dfsOpt (spec2 2 2 3) 7 5) = false := by
  decide +kernel

theorem n_0_1_4_1 :
    dfsOpt (spec2 2 2 3) 8 4 (nodeAt (spec2 2 2 3) [0, 1, 4, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 4, 1] 7
    (any_drop_split _ _ 0 2 c_0_1_4_1x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 4, 1] 2 7 n_0_1_4_1_2)
      (any_drop_split _ _ 3 3 c_0_1_4_1x2
      (any_drop_split _ _ 6 1 c_0_1_4_1x3
      (any_drop_split _ _ 7 1 (heavy_step (spec2 2 2 3) [0, 1, 4, 1] 7 7 n_0_1_4_1_7)
      (t_0_1_4_1))))))

theorem t_0_0_0 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 0, 0])).drop 5).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 0, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0, 0] 0 8 n_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 0, 0] 1 8 n_0_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 0, 0] 2 8 n_0_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 2 3) [0, 0, 0] 3 8 n_0_0_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 2 2 3) [0, 0, 0] 4 8 n_0_0_0_4)
      (t_0_0_0))))))

theorem t_0_0_1 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 0, 1])).drop 5).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 0, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0, 1] 0 8 n_0_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 0, 1] 1 8 n_0_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 0, 1] 2 8 n_0_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 2 3) [0, 0, 1] 3 8 n_0_0_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 2 2 3) [0, 0, 1] 4 8 n_0_0_1_4)
      (t_0_0_1))))))

theorem c_0_0_3x0 :
    (((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 0, 3])).drop 0).take 1).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 0, 3])).drop 2).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 0, 3]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 3] 8
    (any_drop_split _ _ 0 1 c_0_0_3x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 0, 3] 1 8 n_0_0_3_1)
      (c_0_0_3x2)))

theorem c_0_0_4x1 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 0, 4])).drop 1).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 0, 4]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 4] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0, 4] 0 8 n_0_0_4_0)
      (c_0_0_4x1))

theorem t_0_0_5 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 0, 5])).drop 1).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 0, 5]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0, 5] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0, 5] 0 8 n_0_0_5_0)
      (t_0_0_5))

theorem t_0_1_0 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 0])).drop 3).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 1, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 1, 0] 0 8 n_0_1_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 1, 0] 1 8 n_0_1_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 0] 2 8 n_0_1_0_2)
      (t_0_1_0))))

theorem c_0_1_1x1 :
    (((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 1])).drop 1).take 1).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    (((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 1])).drop 3).take 2).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem c_0_1_1x5 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 1])).drop 6).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 1, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 1, 1] 0 8 n_0_1_1_0)
      (any_drop_split _ _ 1 1 c_0_1_1x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 1] 2 8 n_0_1_1_2)
      (any_drop_split _ _ 3 2 c_0_1_1x3
      (any_drop_split _ _ 5 1 (heavy_step (spec2 2 2 3) [0, 1, 1] 5 8 n_0_1_1_5)
      (c_0_1_1x5))))))

theorem c_0_1_2x0 :
    (((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 2])).drop 0).take 2).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem t_0_1_2 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 2])).drop 3).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 1, 2]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 2] 8
    (any_drop_split _ _ 0 2 c_0_1_2x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 2] 2 8 n_0_1_2_2)
      (t_0_1_2)))

theorem t_0_1_3 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 3])).drop 3).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 1, 3]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 3] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 1, 3] 0 8 n_0_1_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 1, 3] 1 8 n_0_1_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1, 3] 2 8 n_0_1_3_2)
      (t_0_1_3))))

theorem c_0_1_4x0 :
    (((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 4])).drop 0).take 1).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    ((expand (spec2 2 2 3) 3 (nodeAt (spec2 2 2 3) [0, 1, 4])).drop 2).any (dfsOpt (spec2 2 2 3) 8 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (spec2 2 2 3) 9 3 (nodeAt (spec2 2 2 3) [0, 1, 4]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1, 4] 8
    (any_drop_split _ _ 0 1 c_0_1_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 1, 4] 1 8 n_0_1_4_1)
      (c_0_1_4x2)))

theorem c_0_0x2 :
    (((expand (spec2 2 2 3) 2 (nodeAt (spec2 2 2 3) [0, 0])).drop 2).take 1).any (dfsOpt (spec2 2 2 3) 9 3) = false := by
  decide +kernel

theorem t_0_0 :
    ((expand (spec2 2 2 3) 2 (nodeAt (spec2 2 2 3) [0, 0])).drop 6).any (dfsOpt (spec2 2 2 3) 9 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec2 2 2 3) 10 2 (nodeAt (spec2 2 2 3) [0, 0]) = false :=
  node_of_kids (spec2 2 2 3) [0, 0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 0] 0 9 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 0] 1 9 n_0_0_1)
      (any_drop_split _ _ 2 1 c_0_0x2
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 2 3) [0, 0] 3 9 n_0_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 2 2 3) [0, 0] 4 9 n_0_0_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec2 2 2 3) [0, 0] 5 9 n_0_0_5)
      (t_0_0)))))))

theorem t_0_1 :
    ((expand (spec2 2 2 3) 2 (nodeAt (spec2 2 2 3) [0, 1])).drop 5).any (dfsOpt (spec2 2 2 3) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec2 2 2 3) 10 2 (nodeAt (spec2 2 2 3) [0, 1]) = false :=
  node_of_kids (spec2 2 2 3) [0, 1] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0, 1] 0 9 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0, 1] 1 9 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 2 3) [0, 1] 2 9 n_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 2 3) [0, 1] 3 9 n_0_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec2 2 2 3) [0, 1] 4 9 n_0_1_4)
      (t_0_1))))))

theorem t_0 :
    ((expand (spec2 2 2 3) 1 (nodeAt (spec2 2 2 3) [0])).drop 2).any (dfsOpt (spec2 2 2 3) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec2 2 2 3) 11 1 (nodeAt (spec2 2 2 3) [0]) = false :=
  node_of_kids (spec2 2 2 3) [0] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [0] 0 10 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 2 3) [0] 1 10 n_0_1)
      (t_0)))

theorem t :
    ((expand (spec2 2 2 3) 0 (nodeAt (spec2 2 2 3) [])).drop 1).any (dfsOpt (spec2 2 2 3) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec2 2 2 3) 12 0 (nodeAt (spec2 2 2 3) []) = false :=
  node_of_kids (spec2 2 2 3) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 2 3) [] 0 11 n_0)
      (t))

theorem search : dfs (spec2 2 2 3) 12 0 init = false :=
  dfs_of_root _ _ n

end Pattern223

end SevenGram

end Conway99
