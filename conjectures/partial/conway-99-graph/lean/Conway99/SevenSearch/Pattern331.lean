module

public import Conway99.SevenSearch.Pattern232

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Pattern331

open GramSearch

theorem c_0_0_0_0_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 0, 0])).drop 0).take 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 0, 0])).drop 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 0, 0, 0] 5
    (any_drop_split _ _ 0 10 c_0_0_0_0_0_0x0
      (c_0_0_0_0_0_0x1))

theorem c_0_0_0_0_1_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 1, 0])).drop 0).take 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 1, 0])).drop 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 0, 1, 0] 5
    (any_drop_split _ _ 0 10 c_0_0_0_0_1_0x0
      (c_0_0_0_0_1_0x1))

theorem c_0_0_0_1_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 0, 0])).drop 0).take 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_1_0_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 0, 0])).drop 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_1_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 1, 0, 0] 5
    (any_drop_split _ _ 0 10 c_0_0_0_1_0_0x0
      (c_0_0_0_1_0_0x1))

theorem c_0_0_0_1_1_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 1, 0])).drop 0).take 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_1_1_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 1, 0])).drop 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_1_1_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 1, 1, 0] 5
    (any_drop_split _ _ 0 10 c_0_0_0_1_1_0x0
      (c_0_0_0_1_1_0x1))

theorem c_0_0_0_2_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 0, 0])).drop 0).take 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_2_0_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 0, 0])).drop 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_2_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 2, 0, 0] 5
    (any_drop_split _ _ 0 10 c_0_0_0_2_0_0x0
      (c_0_0_0_2_0_0x1))

theorem c_0_0_0_2_1_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 1, 0])).drop 0).take 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_0_2_1_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 1, 0])).drop 10).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_0_2_1_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 2, 1, 0] 5
    (any_drop_split _ _ 0 10 c_0_0_0_2_1_0x0
      (c_0_0_0_2_1_0x1))

theorem c_0_0_1_0_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 0, 0])).drop 0).take 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_0_0_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 0, 0])).drop 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_0_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 1, 0, 0, 0] 5
    (any_drop_split _ _ 0 5 c_0_0_1_0_0_0x0
      (c_0_0_1_0_0_0x1))

theorem c_0_0_1_0_3_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 3, 0])).drop 0).take 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_1_0_3_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 3, 0])).drop 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_1_0_3_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 3, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 1, 0, 3, 0] 5
    (any_drop_split _ _ 0 5 c_0_0_1_0_3_0x0
      (c_0_0_1_0_3_0x1))

theorem c_0_0_2_1_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 0, 0])).drop 0).take 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_1_0_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 0, 0])).drop 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_1_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 2, 1, 0, 0] 5
    (any_drop_split _ _ 0 5 c_0_0_2_1_0_0x0
      (c_0_0_2_1_0_0x1))

theorem c_0_0_2_1_5_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 5, 0])).drop 0).take 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_2_1_5_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 5, 0])).drop 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_2_1_5_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 5, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 2, 1, 5, 0] 5
    (any_drop_split _ _ 0 5 c_0_0_2_1_5_0x0
      (c_0_0_2_1_5_0x1))

theorem c_0_0_3_0_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 0, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_0_0x1 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 0, 0, 0])).drop 3).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_0_0x2 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 0, 0, 0])).drop 4).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_0_0_0x3 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 0, 0, 0])).drop 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_0_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 0, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 3, 0, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_3_0_0_0x0
      (any_drop_split _ _ 3 1 c_0_0_3_0_0_0x1
      (any_drop_split _ _ 4 1 c_0_0_3_0_0_0x2
      (c_0_0_3_0_0_0x3))))

theorem c_0_0_3_1_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 1, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_1_0_0x1 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 1, 0, 0])).drop 3).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_1_0_0x2 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 1, 0, 0])).drop 4).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_0_3_1_0_0x3 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 1, 0, 0])).drop 5).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_0_3_1_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 0, 3, 1, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 3, 1, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_0_3_1_0_0x0
      (any_drop_split _ _ 3 1 c_0_0_3_1_0_0x1
      (any_drop_split _ _ 4 1 c_0_0_3_1_0_0x2
      (c_0_0_3_1_0_0x3))))

theorem c_0_1_0_1_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 0, 0])).drop 0).take 4).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_0_1_0_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 0, 0])).drop 4).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_1_0_1_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 0, 1, 0, 0] 5
    (any_drop_split _ _ 0 4 c_0_1_0_1_0_0x0
      (c_0_1_0_1_0_0x1))

theorem c_0_1_0_1_5_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 5, 0])).drop 0).take 4).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_0_1_5_0x1 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 5, 0])).drop 4).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_1_0_1_5_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 5, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 0, 1, 5, 0] 5
    (any_drop_split _ _ 0 4 c_0_1_0_1_5_0x0
      (c_0_1_0_1_5_0x1))

theorem c_0_1_1_0_1_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 0, 1, 0])).drop 0).take 3).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_1_0_1_0x1 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 0, 1, 0])).drop 3).take 2).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_1_0_1_0x2 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 0, 1, 0])).drop 5).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_1_0_1_0x3 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 0, 1, 0])).drop 6).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_1_1_0_1_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 0, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 1, 0, 1, 0] 5
    (any_drop_split _ _ 0 3 c_0_1_1_0_1_0x0
      (any_drop_split _ _ 3 2 c_0_1_1_0_1_0x1
      (any_drop_split _ _ 5 1 c_0_1_1_0_1_0x2
      (c_0_1_1_0_1_0x3))))

theorem c_0_1_1_3_0_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 3, 0, 0])).drop 0).take 3).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_1_3_0_0x1 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 3, 0, 0])).drop 3).take 2).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_1_3_0_0x2 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 3, 0, 0])).drop 5).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_1_3_0_0x3 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 3, 0, 0])).drop 6).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_1_1_3_0_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 1, 1, 3, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 1, 3, 0, 0] 5
    (any_drop_split _ _ 0 3 c_0_1_1_3_0_0x0
      (any_drop_split _ _ 3 2 c_0_1_1_3_0_0x1
      (any_drop_split _ _ 5 1 c_0_1_1_3_0_0x2
      (c_0_1_1_3_0_0x3))))

theorem c_0_1_2_5_4_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 5, 4, 0])).drop 0).take 4).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_2_5_4_0x1 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 5, 4, 0])).drop 4).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_2_5_4_0x2 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 5, 4, 0])).drop 5).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_2_5_4_0x3 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 5, 4, 0])).drop 6).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_1_2_5_4_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 5, 4, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 2, 5, 4, 0] 5
    (any_drop_split _ _ 0 4 c_0_1_2_5_4_0x0
      (any_drop_split _ _ 4 1 c_0_1_2_5_4_0x1
      (any_drop_split _ _ 5 1 c_0_1_2_5_4_0x2
      (c_0_1_2_5_4_0x3))))

theorem c_0_1_2_6_4_0x0 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 6, 4, 0])).drop 0).take 4).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_2_6_4_0x1 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 6, 4, 0])).drop 4).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_2_6_4_0x2 :
    (((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 6, 4, 0])).drop 5).take 1).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem c_0_1_2_6_4_0x3 :
    ((expand (spec2 3 3 1) 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 6, 4, 0])).drop 6).any (dfsOpt (spec2 3 3 1) 5 7) = false := by
  decide +kernel

theorem n_0_1_2_6_4_0 :
    dfsOpt (spec2 3 3 1) 6 6 (nodeAt (spec2 3 3 1) [0, 1, 2, 6, 4, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 2, 6, 4, 0] 5
    (any_drop_split _ _ 0 4 c_0_1_2_6_4_0x0
      (any_drop_split _ _ 4 1 c_0_1_2_6_4_0x1
      (any_drop_split _ _ 5 1 c_0_1_2_6_4_0x2
      (c_0_1_2_6_4_0x3))))

theorem t_0_0_0_0_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 0, 0] 0 6 n_0_0_0_0_0_0)
      (t_0_0_0_0_0))

theorem t_0_0_0_0_1 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 1])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_0_1 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 0, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 0, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 0, 1] 0 6 n_0_0_0_0_1_0)
      (t_0_0_0_0_1))

theorem t_0_0_0_1_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 1, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 1, 0] 0 6 n_0_0_0_1_0_0)
      (t_0_0_0_1_0))

theorem t_0_0_0_1_1 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 1])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_1_1 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 1, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 1, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 1, 1] 0 6 n_0_0_0_1_1_0)
      (t_0_0_0_1_1))

theorem t_0_0_0_2_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_2_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 2, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 2, 0] 0 6 n_0_0_0_2_0_0)
      (t_0_0_0_2_0))

theorem t_0_0_0_2_1 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 1])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_0_2_1 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 0, 2, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 2, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 2, 1] 0 6 n_0_0_0_2_1_0)
      (t_0_0_0_2_1))

theorem t_0_0_1_0_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 1, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 1, 0, 0] 0 6 n_0_0_1_0_0_0)
      (t_0_0_1_0_0))

theorem t_0_0_1_0_3 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 3])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_1_0_3 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 1, 0, 3]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 1, 0, 3] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 1, 0, 3] 0 6 n_0_0_1_0_3_0)
      (t_0_0_1_0_3))

theorem t_0_0_2_1_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_1_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 2, 1, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 2, 1, 0] 0 6 n_0_0_2_1_0_0)
      (t_0_0_2_1_0))

theorem t_0_0_2_1_5 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 5])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_2_1_5 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 2, 1, 5]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 2, 1, 5] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 2, 1, 5] 0 6 n_0_0_2_1_5_0)
      (t_0_0_2_1_5))

theorem t_0_0_3_0_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 3, 0, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_0_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 3, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 3, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 3, 0, 0] 0 6 n_0_0_3_0_0_0)
      (t_0_0_3_0_0))

theorem t_0_0_3_1_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 0, 3, 1, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_0_3_1_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 0, 3, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 3, 1, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 3, 1, 0] 0 6 n_0_0_3_1_0_0)
      (t_0_0_3_1_0))

theorem t_0_1_0_1_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_1_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 0, 1, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 0, 1, 0] 0 6 n_0_1_0_1_0_0)
      (t_0_1_0_1_0))

theorem t_0_1_0_1_5 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 5])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_1_5 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 1, 0, 1, 5]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 0, 1, 5] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 0, 1, 5] 0 6 n_0_1_0_1_5_0)
      (t_0_1_0_1_5))

theorem t_0_1_1_0_1 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 1, 1, 0, 1])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_0_1 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 1, 1, 0, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 1, 0, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 1, 0, 1] 0 6 n_0_1_1_0_1_0)
      (t_0_1_1_0_1))

theorem t_0_1_1_3_0 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 1, 1, 3, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_1_1_3_0 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 1, 1, 3, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 1, 3, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 1, 3, 0] 0 6 n_0_1_1_3_0_0)
      (t_0_1_1_3_0))

theorem t_0_1_2_5_4 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 1, 2, 5, 4])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_5_4 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 1, 2, 5, 4]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 2, 5, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 2, 5, 4] 0 6 n_0_1_2_5_4_0)
      (t_0_1_2_5_4))

theorem t_0_1_2_6_4 :
    ((expand (spec2 3 3 1) 5 (nodeAt (spec2 3 3 1) [0, 1, 2, 6, 4])).drop 1).any (dfsOpt (spec2 3 3 1) 6 6) = false := by
  decide +kernel

theorem n_0_1_2_6_4 :
    dfsOpt (spec2 3 3 1) 7 5 (nodeAt (spec2 3 3 1) [0, 1, 2, 6, 4]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 2, 6, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 2, 6, 4] 0 6 n_0_1_2_6_4_0)
      (t_0_1_2_6_4))

theorem c_0_0_0_0x2 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 0, 0])).drop 2).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_0 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 0, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 0] 0 7 n_0_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 0] 1 7 n_0_0_0_0_1)
      (c_0_0_0_0x2)))

theorem c_0_0_0_1x2 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 0, 1])).drop 2).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_1 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 0, 0, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 1] 0 7 n_0_0_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 1] 1 7 n_0_0_0_1_1)
      (c_0_0_0_1x2)))

theorem c_0_0_0_2x2 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 0, 2])).drop 2).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_2 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 0, 0, 2]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 2] 0 7 n_0_0_0_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 0, 0, 2] 1 7 n_0_0_0_2_1)
      (c_0_0_0_2x2)))

theorem c_0_0_1_0x1 :
    (((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 1, 0])).drop 1).take 2).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x3 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 1, 0])).drop 4).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 0, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 1, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 1, 0] 0 7 n_0_0_1_0_0)
      (any_drop_split _ _ 1 2 c_0_0_1_0x1
      (any_drop_split _ _ 3 1 (heavy_step (spec2 3 3 1) [0, 0, 1, 0] 3 7 n_0_0_1_0_3)
      (c_0_0_1_0x3))))

theorem c_0_0_2_1x1 :
    (((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 2, 1])).drop 1).take 4).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem c_0_0_2_1x3 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 2, 1])).drop 6).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_0_2_1 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 0, 2, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 2, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 2, 1] 0 7 n_0_0_2_1_0)
      (any_drop_split _ _ 1 4 c_0_0_2_1x1
      (any_drop_split _ _ 5 1 (heavy_step (spec2 3 3 1) [0, 0, 2, 1] 5 7 n_0_0_2_1_5)
      (c_0_0_2_1x3))))

theorem c_0_0_3_0x1 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 3, 0])).drop 1).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_0 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 0, 3, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 3, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 3, 0] 0 7 n_0_0_3_0_0)
      (c_0_0_3_0x1))

theorem c_0_0_3_1x1 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 0, 3, 1])).drop 1).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_0_3_1 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 0, 3, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 3, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 3, 1] 0 7 n_0_0_3_1_0)
      (c_0_0_3_1x1))

theorem c_0_1_0_1x1 :
    (((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 0, 1])).drop 1).take 4).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_1x3 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 0, 1])).drop 6).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_1 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 1, 0, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 0, 1] 0 7 n_0_1_0_1_0)
      (any_drop_split _ _ 1 4 c_0_1_0_1x1
      (any_drop_split _ _ 5 1 (heavy_step (spec2 3 3 1) [0, 1, 0, 1] 5 7 n_0_1_0_1_5)
      (c_0_1_0_1x3))))

theorem c_0_1_1_0x0 :
    (((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_0x2 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 1, 0])).drop 2).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_0 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 1, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 1, 0] 7
    (any_drop_split _ _ 0 1 c_0_1_1_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 1, 1, 0] 1 7 n_0_1_1_0_1)
      (c_0_1_1_0x2)))

theorem c_0_1_1_3x1 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 1, 3])).drop 1).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_3 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 1, 1, 3]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 1, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 1, 3] 0 7 n_0_1_1_3_0)
      (c_0_1_1_3x1))

theorem c_0_1_2_5x0 :
    (((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 2, 5])).drop 0).take 4).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_5x2 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 2, 5])).drop 5).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_5 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 1, 2, 5]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 2, 5] 7
    (any_drop_split _ _ 0 4 c_0_1_2_5x0
      (any_drop_split _ _ 4 1 (heavy_step (spec2 3 3 1) [0, 1, 2, 5] 4 7 n_0_1_2_5_4)
      (c_0_1_2_5x2)))

theorem c_0_1_2_6x0 :
    (((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 2, 6])).drop 0).take 4).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_6x2 :
    ((expand (spec2 3 3 1) 4 (nodeAt (spec2 3 3 1) [0, 1, 2, 6])).drop 5).any (dfsOpt (spec2 3 3 1) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_6 :
    dfsOpt (spec2 3 3 1) 8 4 (nodeAt (spec2 3 3 1) [0, 1, 2, 6]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 2, 6] 7
    (any_drop_split _ _ 0 4 c_0_1_2_6x0
      (any_drop_split _ _ 4 1 (heavy_step (spec2 3 3 1) [0, 1, 2, 6] 4 7 n_0_1_2_6_4)
      (c_0_1_2_6x2)))

theorem c_0_0_0x3 :
    ((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 0, 0])).drop 3).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec2 3 3 1) 9 3 (nodeAt (spec2 3 3 1) [0, 0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 0] 0 8 n_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 0, 0] 1 8 n_0_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 3 3 1) [0, 0, 0] 2 8 n_0_0_0_2)
      (c_0_0_0x3))))

theorem c_0_0_1x1 :
    ((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 0, 1])).drop 1).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec2 3 3 1) 9 3 (nodeAt (spec2 3 3 1) [0, 0, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 1] 0 8 n_0_0_1_0)
      (c_0_0_1x1))

theorem c_0_0_2x0 :
    (((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 0, 2])).drop 0).take 1).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    ((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 0, 2])).drop 2).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (spec2 3 3 1) 9 3 (nodeAt (spec2 3 3 1) [0, 0, 2]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 2] 8
    (any_drop_split _ _ 0 1 c_0_0_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 0, 2] 1 8 n_0_0_2_1)
      (c_0_0_2x2)))

theorem c_0_0_3x2 :
    ((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 0, 3])).drop 2).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (spec2 3 3 1) 9 3 (nodeAt (spec2 3 3 1) [0, 0, 3]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0, 3] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0, 3] 0 8 n_0_0_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 0, 3] 1 8 n_0_0_3_1)
      (c_0_0_3x2)))

theorem c_0_1_0x0 :
    (((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 1, 0])).drop 0).take 1).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    ((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 1, 0])).drop 2).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (spec2 3 3 1) 9 3 (nodeAt (spec2 3 3 1) [0, 1, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 0] 8
    (any_drop_split _ _ 0 1 c_0_1_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 1, 0] 1 8 n_0_1_0_1)
      (c_0_1_0x2)))

theorem c_0_1_1x1 :
    (((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 1, 1])).drop 1).take 2).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    ((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 1, 1])).drop 4).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec2 3 3 1) 9 3 (nodeAt (spec2 3 3 1) [0, 1, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1, 1] 0 8 n_0_1_1_0)
      (any_drop_split _ _ 1 2 c_0_1_1x1
      (any_drop_split _ _ 3 1 (heavy_step (spec2 3 3 1) [0, 1, 1] 3 8 n_0_1_1_3)
      (c_0_1_1x3))))

theorem c_0_1_2x0 :
    (((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 1, 2])).drop 0).take 5).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    ((expand (spec2 3 3 1) 3 (nodeAt (spec2 3 3 1) [0, 1, 2])).drop 7).any (dfsOpt (spec2 3 3 1) 8 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (spec2 3 3 1) 9 3 (nodeAt (spec2 3 3 1) [0, 1, 2]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1, 2] 8
    (any_drop_split _ _ 0 5 c_0_1_2x0
      (any_drop_split _ _ 5 1 (heavy_step (spec2 3 3 1) [0, 1, 2] 5 8 n_0_1_2_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec2 3 3 1) [0, 1, 2] 6 8 n_0_1_2_6)
      (c_0_1_2x3))))

theorem t_0_0 :
    ((expand (spec2 3 3 1) 2 (nodeAt (spec2 3 3 1) [0, 0])).drop 4).any (dfsOpt (spec2 3 3 1) 9 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec2 3 3 1) 10 2 (nodeAt (spec2 3 3 1) [0, 0]) = false :=
  node_of_kids (spec2 3 3 1) [0, 0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 0] 0 9 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 0] 1 9 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 3 3 1) [0, 0] 2 9 n_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec2 3 3 1) [0, 0] 3 9 n_0_0_3)
      (t_0_0)))))

theorem t_0_1 :
    ((expand (spec2 3 3 1) 2 (nodeAt (spec2 3 3 1) [0, 1])).drop 3).any (dfsOpt (spec2 3 3 1) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec2 3 3 1) 10 2 (nodeAt (spec2 3 3 1) [0, 1]) = false :=
  node_of_kids (spec2 3 3 1) [0, 1] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0, 1] 0 9 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0, 1] 1 9 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 3 3 1) [0, 1] 2 9 n_0_1_2)
      (t_0_1))))

theorem t_0 :
    ((expand (spec2 3 3 1) 1 (nodeAt (spec2 3 3 1) [0])).drop 2).any (dfsOpt (spec2 3 3 1) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec2 3 3 1) 11 1 (nodeAt (spec2 3 3 1) [0]) = false :=
  node_of_kids (spec2 3 3 1) [0] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [0] 0 10 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 3 3 1) [0] 1 10 n_0_1)
      (t_0)))

theorem t :
    ((expand (spec2 3 3 1) 0 (nodeAt (spec2 3 3 1) [])).drop 1).any (dfsOpt (spec2 3 3 1) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec2 3 3 1) 12 0 (nodeAt (spec2 3 3 1) []) = false :=
  node_of_kids (spec2 3 3 1) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec2 3 3 1) [] 0 11 n_0)
      (t))

theorem search : dfs (spec2 3 3 1) 12 0 init = false :=
  dfs_of_root _ _ n

end Pattern331

end SevenGram

end Conway99
