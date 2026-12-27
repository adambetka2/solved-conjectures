module

public import Conway99.PlaneSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem c_0_0_0_10_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 1])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_1x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 1])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_10_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10, 1] 5
    (any_drop_split _ _ 0 5 c_0_0_0_10_1x0
      (c_0_0_0_10_1x1))

theorem c_0_0_0_10_10x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 1).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 3).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 6).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 7).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 10).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x7 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 11).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x8 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 15).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x9 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 18).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x10 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 24).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x11 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 30).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x12 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 32).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x13 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 34).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x14 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 37).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_10x15 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10])).drop 45).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_10_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10, 10] 5
    (any_drop_split _ _ 0 1 c_0_0_0_10_10x0
      (any_drop_split _ _ 1 2 c_0_0_0_10_10x1
      (any_drop_split _ _ 3 1 c_0_0_0_10_10x2
      (any_drop_split _ _ 4 2 c_0_0_0_10_10x3
      (any_drop_split _ _ 6 1 c_0_0_0_10_10x4
      (any_drop_split _ _ 7 3 c_0_0_0_10_10x5
      (any_drop_split _ _ 10 1 c_0_0_0_10_10x6
      (any_drop_split _ _ 11 4 c_0_0_0_10_10x7
      (any_drop_split _ _ 15 3 c_0_0_0_10_10x8
      (any_drop_split _ _ 18 6 c_0_0_0_10_10x9
      (any_drop_split _ _ 24 6 c_0_0_0_10_10x10
      (any_drop_split _ _ 30 2 c_0_0_0_10_10x11
      (any_drop_split _ _ 32 2 c_0_0_0_10_10x12
      (any_drop_split _ _ 34 3 c_0_0_0_10_10x13
      (any_drop_split _ _ 37 8 c_0_0_0_10_10x14
      (c_0_0_0_10_10x15))))))))))))))))

theorem c_0_0_0_10_21x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 21])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_21x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 21])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_10_21 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10, 21] 5
    (any_drop_split _ _ 0 2 c_0_0_0_10_21x0
      (c_0_0_0_10_21x1))

theorem c_0_0_0_10_33x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 33])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_33x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 33])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_10_33 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 33]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10, 33] 5
    (any_drop_split _ _ 0 3 c_0_0_0_10_33x0
      (c_0_0_0_10_33x1))

theorem c_0_0_0_10_45x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 45])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_45x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 45])).drop 2).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_45x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 45])).drop 10).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_45x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 45])).drop 13).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_45x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 45])).drop 21).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_45x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 45])).drop 30).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_45x6 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 45])).drop 32).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_10_45 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 45]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10, 45] 5
    (any_drop_split _ _ 0 2 c_0_0_0_10_45x0
      (any_drop_split _ _ 2 8 c_0_0_0_10_45x1
      (any_drop_split _ _ 10 3 c_0_0_0_10_45x2
      (any_drop_split _ _ 13 8 c_0_0_0_10_45x3
      (any_drop_split _ _ 21 9 c_0_0_0_10_45x4
      (any_drop_split _ _ 30 2 c_0_0_0_10_45x5
      (c_0_0_0_10_45x6)))))))

theorem c_0_0_0_10_47x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 47])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_47x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 47])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_47x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 47])).drop 5).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_47x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 47])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_10_47 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 47]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10, 47] 5
    (any_drop_split _ _ 0 4 c_0_0_0_10_47x0
      (any_drop_split _ _ 4 1 c_0_0_0_10_47x1
      (any_drop_split _ _ 5 2 c_0_0_0_10_47x2
      (c_0_0_0_10_47x3))))

theorem c_0_0_0_10_53x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 53])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_53x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 53])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_10_53 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 53]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10, 53] 5
    (any_drop_split _ _ 0 5 c_0_0_0_10_53x0
      (c_0_0_0_10_53x1))

theorem c_0_0_0_10_7x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 7])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_7x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 7])).drop 2).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_10_7x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 7])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_10_7 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 10, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10, 7] 5
    (any_drop_split _ _ 0 2 c_0_0_0_10_7x0
      (any_drop_split _ _ 2 3 c_0_0_0_10_7x1
      (c_0_0_0_10_7x2)))

theorem c_0_0_0_1_10x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 10])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 10])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 1, 10] 5
    (any_drop_split _ _ 0 4 c_0_0_0_1_10x0
      (c_0_0_0_1_10x1))

theorem c_0_0_0_1_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 2])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 2])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 1, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_0_1_2x0
      (c_0_0_0_1_2x1))

theorem c_0_0_0_1_25x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 25])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_25x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 25])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_25 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 25]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 1, 25] 5
    (any_drop_split _ _ 0 3 c_0_0_0_1_25x0
      (c_0_0_0_1_25x1))

theorem c_0_0_0_1_37x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 37])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_37x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 37])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_37 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 37]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 1, 37] 5
    (any_drop_split _ _ 0 3 c_0_0_0_1_37x0
      (c_0_0_0_1_37x1))

theorem c_0_0_0_1_46x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 46])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_46x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 46])).drop 2).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_46x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 46])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_46 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 46]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 1, 46] 5
    (any_drop_split _ _ 0 2 c_0_0_0_1_46x0
      (any_drop_split _ _ 2 3 c_0_0_0_1_46x1
      (c_0_0_0_1_46x2)))

theorem c_0_0_0_1_54x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 54])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_54x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 54])).drop 2).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_54x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 54])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_54 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 54]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 1, 54] 5
    (any_drop_split _ _ 0 2 c_0_0_0_1_54x0
      (any_drop_split _ _ 2 3 c_0_0_0_1_54x1
      (c_0_0_0_1_54x2)))

theorem c_0_0_0_1_82x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 82])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_82x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 82])).drop 7).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_82x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 82])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_82 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 1, 82]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 1, 82] 5
    (any_drop_split _ _ 0 7 c_0_0_0_1_82x0
      (any_drop_split _ _ 7 7 c_0_0_0_1_82x1
      (c_0_0_0_1_82x2)))

theorem c_0_0_1_10_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 0])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_10_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 0])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_10_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 10, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_1_10_0x0
      (c_0_0_1_10_0x1))

theorem c_0_0_1_10_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 2])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_10_2x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 2])).drop 1).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_10_2x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 2])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_10_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 10, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_1_10_2x0
      (any_drop_split _ _ 1 5 c_0_0_1_10_2x1
      (c_0_0_1_10_2x2)))

theorem c_0_0_1_10_48x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 48])).drop 0).take 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_10_48x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 48])).drop 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_10_48 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 48]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 10, 48] 5
    (any_drop_split _ _ 0 10 c_0_0_1_10_48x0
      (c_0_0_1_10_48x1))

theorem c_0_0_1_10_54x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 54])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_10_54x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 54])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_10_54 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 54]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 10, 54] 5
    (any_drop_split _ _ 0 3 c_0_0_1_10_54x0
      (c_0_0_1_10_54x1))

theorem c_0_0_1_10_56x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 56])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_10_56x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 56])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_10_56 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 56]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 10, 56] 5
    (any_drop_split _ _ 0 3 c_0_0_1_10_56x0
      (c_0_0_1_10_56x1))

theorem c_0_0_1_10_73x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 73])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_10_73 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 10, 73]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 10, 73] 5
    (c_0_0_1_10_73x0)

theorem c_0_0_1_11_23x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 23])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_11_23x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 23])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_11_23 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 23]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 11, 23] 5
    (any_drop_split _ _ 0 4 c_0_0_1_11_23x0
      (c_0_0_1_11_23x1))

theorem c_0_0_1_11_33x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 33])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_11_33x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 33])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_11_33x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 33])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_11_33x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 33])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_11_33 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 33]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 11, 33] 5
    (any_drop_split _ _ 0 2 c_0_0_1_11_33x0
      (any_drop_split _ _ 2 2 c_0_0_1_11_33x1
      (any_drop_split _ _ 4 2 c_0_0_1_11_33x2
      (c_0_0_1_11_33x3))))

theorem c_0_0_1_11_52x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 52])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_11_52x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 52])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_11_52 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 52]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 11, 52] 5
    (any_drop_split _ _ 0 5 c_0_0_1_11_52x0
      (c_0_0_1_11_52x1))

theorem c_0_0_1_11_72x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 72])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_11_72x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 72])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_11_72 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 11, 72]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 11, 72] 5
    (any_drop_split _ _ 0 4 c_0_0_1_11_72x0
      (c_0_0_1_11_72x1))

theorem c_0_0_1_19_11x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 19, 11])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_19_11x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 19, 11])).drop 1).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_19_11x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 19, 11])).drop 5).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_19_11x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 19, 11])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_19_11 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 19, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 19, 11] 5
    (any_drop_split _ _ 0 1 c_0_0_1_19_11x0
      (any_drop_split _ _ 1 4 c_0_0_1_19_11x1
      (any_drop_split _ _ 5 4 c_0_0_1_19_11x2
      (c_0_0_1_19_11x3))))

theorem c_0_0_1_19_25x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 19, 25])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_19_25x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 19, 25])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_19_25 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 19, 25]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 19, 25] 5
    (any_drop_split _ _ 0 2 c_0_0_1_19_25x0
      (c_0_0_1_19_25x1))

theorem c_0_0_1_21_28x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 28])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_21_28x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 28])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_21_28 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 28]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 21, 28] 5
    (any_drop_split _ _ 0 3 c_0_0_1_21_28x0
      (c_0_0_1_21_28x1))

theorem c_0_0_1_21_41x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_21_41x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41])).drop 4).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_21_41x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41])).drop 7).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_21_41x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41])).drop 8).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_21_41x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41])).drop 10).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_21_41x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41])).drop 11).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_21_41x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41])).drop 14).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_21_41x7 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_21_41 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 21, 41]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 21, 41] 5
    (any_drop_split _ _ 0 4 c_0_0_1_21_41x0
      (any_drop_split _ _ 4 3 c_0_0_1_21_41x1
      (any_drop_split _ _ 7 1 c_0_0_1_21_41x2
      (any_drop_split _ _ 8 2 c_0_0_1_21_41x3
      (any_drop_split _ _ 10 1 c_0_0_1_21_41x4
      (any_drop_split _ _ 11 3 c_0_0_1_21_41x5
      (any_drop_split _ _ 14 3 c_0_0_1_21_41x6
      (c_0_0_1_21_41x7))))))))

theorem c_0_0_1_9_36x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 36])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_9_36x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 36])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_9_36 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 36]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 9, 36] 5
    (any_drop_split _ _ 0 2 c_0_0_1_9_36x0
      (c_0_0_1_9_36x1))

theorem c_0_0_1_9_38x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 38])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_9_38x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 38])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_9_38 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 38]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 9, 38] 5
    (any_drop_split _ _ 0 2 c_0_0_1_9_38x0
      (c_0_0_1_9_38x1))

theorem c_0_0_1_9_40x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 40])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_9_40x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 40])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_9_40 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 40]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 9, 40] 5
    (any_drop_split _ _ 0 3 c_0_0_1_9_40x0
      (c_0_0_1_9_40x1))

theorem c_0_0_1_9_42x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 42])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_9_42x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 42])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_9_42 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 9, 42]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 9, 42] 5
    (any_drop_split _ _ 0 3 c_0_0_1_9_42x0
      (c_0_0_1_9_42x1))

theorem c_0_0_2_16_58x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 16, 58])).drop 0).take 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_16_58x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 16, 58])).drop 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_16_58 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 16, 58]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 16, 58] 5
    (any_drop_split _ _ 0 19 c_0_0_2_16_58x0
      (c_0_0_2_16_58x1))

theorem c_0_0_3_0_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 0])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_0_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 0])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_0_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 0, 0] 5
    (any_drop_split _ _ 0 8 c_0_0_3_0_0x0
      (c_0_0_3_0_0x1))

theorem c_0_0_3_0_22x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 22])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_0_22x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 22])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_0_22 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 22]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 0, 22] 5
    (any_drop_split _ _ 0 8 c_0_0_3_0_22x0
      (c_0_0_3_0_22x1))

theorem c_0_0_3_0_3x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 3])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_0_3x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 3])).drop 5).take 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_0_3x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 3])).drop 22).take 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_0_3x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 3])).drop 37).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_0_3 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 0, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 0, 3] 5
    (any_drop_split _ _ 0 5 c_0_0_3_0_3x0
      (any_drop_split _ _ 5 17 c_0_0_3_0_3x1
      (any_drop_split _ _ 22 15 c_0_0_3_0_3x2
      (c_0_0_3_0_3x3))))

theorem c_0_0_3_11_18x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 11, 18])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_11_18 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 11, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 11, 18] 5
    (c_0_0_3_11_18x0)

theorem c_0_0_3_11_4x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 11, 4])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_11_4 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 11, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 11, 4] 5
    (c_0_0_3_11_4x0)

theorem c_0_0_0_1x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 3).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 11).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 19).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 26).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 31).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 38).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 42).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 47).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 55).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 63).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 72).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 83).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_1x20 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 1])).drop 88).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_1 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 1] 6
    (any_drop_split _ _ 0 2 c_0_0_0_1x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 0, 1] 2 6 n_0_0_0_1_2)
      (any_drop_split _ _ 3 7 c_0_0_0_1x2
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 0, 1] 10 6 n_0_0_0_1_10)
      (any_drop_split _ _ 11 8 c_0_0_0_1x4
      (any_drop_split _ _ 19 6 c_0_0_0_1x5
      (any_drop_split _ _ 25 1 (heavy_step (specP 1 4) [0, 0, 0, 1] 25 6 n_0_0_0_1_25)
      (any_drop_split _ _ 26 5 c_0_0_0_1x7
      (any_drop_split _ _ 31 6 c_0_0_0_1x8
      (any_drop_split _ _ 37 1 (heavy_step (specP 1 4) [0, 0, 0, 1] 37 6 n_0_0_0_1_37)
      (any_drop_split _ _ 38 4 c_0_0_0_1x10
      (any_drop_split _ _ 42 4 c_0_0_0_1x11
      (any_drop_split _ _ 46 1 (heavy_step (specP 1 4) [0, 0, 0, 1] 46 6 n_0_0_0_1_46)
      (any_drop_split _ _ 47 7 c_0_0_0_1x13
      (any_drop_split _ _ 54 1 (heavy_step (specP 1 4) [0, 0, 0, 1] 54 6 n_0_0_0_1_54)
      (any_drop_split _ _ 55 8 c_0_0_0_1x15
      (any_drop_split _ _ 63 9 c_0_0_0_1x16
      (any_drop_split _ _ 72 10 c_0_0_0_1x17
      (any_drop_split _ _ 82 1 (heavy_step (specP 1 4) [0, 0, 0, 1] 82 6 n_0_0_0_1_82)
      (any_drop_split _ _ 83 5 c_0_0_0_1x19
      (c_0_0_0_1x20)))))))))))))))))))))

theorem c_0_0_0_10x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 2).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 8).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 11).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 22).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 34).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 42).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 46).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 48).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 54).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 63).take 17).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 80).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 83).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_10x21 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 10])).drop 86).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_10 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 10] 6
    (any_drop_split _ _ 0 1 c_0_0_0_10x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 0, 10] 1 6 n_0_0_0_10_1)
      (any_drop_split _ _ 2 5 c_0_0_0_10x2
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 0, 10] 7 6 n_0_0_0_10_7)
      (any_drop_split _ _ 8 2 c_0_0_0_10x4
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 0, 10] 10 6 n_0_0_0_10_10)
      (any_drop_split _ _ 11 10 c_0_0_0_10x6
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 0, 10] 21 6 n_0_0_0_10_21)
      (any_drop_split _ _ 22 11 c_0_0_0_10x8
      (any_drop_split _ _ 33 1 (heavy_step (specP 1 4) [0, 0, 0, 10] 33 6 n_0_0_0_10_33)
      (any_drop_split _ _ 34 8 c_0_0_0_10x10
      (any_drop_split _ _ 42 3 c_0_0_0_10x11
      (any_drop_split _ _ 45 1 (heavy_step (specP 1 4) [0, 0, 0, 10] 45 6 n_0_0_0_10_45)
      (any_drop_split _ _ 46 1 c_0_0_0_10x13
      (any_drop_split _ _ 47 1 (heavy_step (specP 1 4) [0, 0, 0, 10] 47 6 n_0_0_0_10_47)
      (any_drop_split _ _ 48 5 c_0_0_0_10x15
      (any_drop_split _ _ 53 1 (heavy_step (specP 1 4) [0, 0, 0, 10] 53 6 n_0_0_0_10_53)
      (any_drop_split _ _ 54 9 c_0_0_0_10x17
      (any_drop_split _ _ 63 17 c_0_0_0_10x18
      (any_drop_split _ _ 80 3 c_0_0_0_10x19
      (any_drop_split _ _ 83 3 c_0_0_0_10x20
      (c_0_0_0_10x21))))))))))))))))))))))

theorem c_0_0_0_14x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 14])).drop 0).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_14x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 14])).drop 7).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_14x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 14])).drop 10).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_14x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 14])).drop 18).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_14x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 14])).drop 23).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_14x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 14])).drop 31).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_14x6 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 14])).drop 39).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_14 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 14]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 14] 6
    (any_drop_split _ _ 0 7 c_0_0_0_14x0
      (any_drop_split _ _ 7 3 c_0_0_0_14x1
      (any_drop_split _ _ 10 8 c_0_0_0_14x2
      (any_drop_split _ _ 18 5 c_0_0_0_14x3
      (any_drop_split _ _ 23 8 c_0_0_0_14x4
      (any_drop_split _ _ 31 8 c_0_0_0_14x5
      (c_0_0_0_14x6)))))))

theorem c_0_0_1_10x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 1).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 3).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 11).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 14).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 26).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 31).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 40).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 45).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 49).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 55).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 57).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 64).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 71).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 74).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 77).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 84).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 88).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_10x23 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 10])).drop 89).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_10 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 10] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 1, 10] 0 6 n_0_0_1_10_0)
      (any_drop_split _ _ 1 1 c_0_0_1_10x1
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 1, 10] 2 6 n_0_0_1_10_2)
      (any_drop_split _ _ 3 8 c_0_0_1_10x3
      (any_drop_split _ _ 11 3 c_0_0_1_10x4
      (any_drop_split _ _ 14 12 c_0_0_1_10x5
      (any_drop_split _ _ 26 5 c_0_0_1_10x6
      (any_drop_split _ _ 31 9 c_0_0_1_10x7
      (any_drop_split _ _ 40 5 c_0_0_1_10x8
      (any_drop_split _ _ 45 3 c_0_0_1_10x9
      (any_drop_split _ _ 48 1 (heavy_step (specP 1 4) [0, 0, 1, 10] 48 6 n_0_0_1_10_48)
      (any_drop_split _ _ 49 5 c_0_0_1_10x11
      (any_drop_split _ _ 54 1 (heavy_step (specP 1 4) [0, 0, 1, 10] 54 6 n_0_0_1_10_54)
      (any_drop_split _ _ 55 1 c_0_0_1_10x13
      (any_drop_split _ _ 56 1 (heavy_step (specP 1 4) [0, 0, 1, 10] 56 6 n_0_0_1_10_56)
      (any_drop_split _ _ 57 7 c_0_0_1_10x15
      (any_drop_split _ _ 64 7 c_0_0_1_10x16
      (any_drop_split _ _ 71 2 c_0_0_1_10x17
      (any_drop_split _ _ 73 1 (heavy_step (specP 1 4) [0, 0, 1, 10] 73 6 n_0_0_1_10_73)
      (any_drop_split _ _ 74 3 c_0_0_1_10x19
      (any_drop_split _ _ 77 7 c_0_0_1_10x20
      (any_drop_split _ _ 84 4 c_0_0_1_10x21
      (any_drop_split _ _ 88 1 c_0_0_1_10x22
      (c_0_0_1_10x23))))))))))))))))))))))))

theorem c_0_0_1_11x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 0).take 18).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_11x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 18).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_11x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 24).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_11x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 34).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_11x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 43).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_11x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 53).take 17).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_11x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 70).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_11x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 73).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_11x12 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 11])).drop 85).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_11 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 11] 6
    (any_drop_split _ _ 0 18 c_0_0_1_11x0
      (any_drop_split _ _ 18 5 c_0_0_1_11x1
      (any_drop_split _ _ 23 1 (heavy_step (specP 1 4) [0, 0, 1, 11] 23 6 n_0_0_1_11_23)
      (any_drop_split _ _ 24 9 c_0_0_1_11x3
      (any_drop_split _ _ 33 1 (heavy_step (specP 1 4) [0, 0, 1, 11] 33 6 n_0_0_1_11_33)
      (any_drop_split _ _ 34 9 c_0_0_1_11x5
      (any_drop_split _ _ 43 9 c_0_0_1_11x6
      (any_drop_split _ _ 52 1 (heavy_step (specP 1 4) [0, 0, 1, 11] 52 6 n_0_0_1_11_52)
      (any_drop_split _ _ 53 17 c_0_0_1_11x8
      (any_drop_split _ _ 70 2 c_0_0_1_11x9
      (any_drop_split _ _ 72 1 (heavy_step (specP 1 4) [0, 0, 1, 11] 72 6 n_0_0_1_11_72)
      (any_drop_split _ _ 73 12 c_0_0_1_11x11
      (c_0_0_1_11x12)))))))))))))

theorem c_0_0_1_19x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_19x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 2).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_19x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 6).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_19x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 12).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_19x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 17).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_19x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 22).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_19x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 26).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_19x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 31).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_19x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 19])).drop 35).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_19 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 19]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 19] 6
    (any_drop_split _ _ 0 2 c_0_0_1_19x0
      (any_drop_split _ _ 2 4 c_0_0_1_19x1
      (any_drop_split _ _ 6 5 c_0_0_1_19x2
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 1, 19] 11 6 n_0_0_1_19_11)
      (any_drop_split _ _ 12 5 c_0_0_1_19x4
      (any_drop_split _ _ 17 5 c_0_0_1_19x5
      (any_drop_split _ _ 22 3 c_0_0_1_19x6
      (any_drop_split _ _ 25 1 (heavy_step (specP 1 4) [0, 0, 1, 19] 25 6 n_0_0_1_19_25)
      (any_drop_split _ _ 26 5 c_0_0_1_19x8
      (any_drop_split _ _ 31 4 c_0_0_1_19x9
      (c_0_0_1_19x10)))))))))))

theorem c_0_0_1_21x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 4).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 8).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 15).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 20).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 27).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 29).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 30).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 33).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_21x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 39).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_1_21 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 21])).drop 42).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_21 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 21] 6
    (any_drop_split _ _ 0 4 c_0_0_1_21x0
      (any_drop_split _ _ 4 4 c_0_0_1_21x1
      (any_drop_split _ _ 8 7 c_0_0_1_21x2
      (any_drop_split _ _ 15 5 c_0_0_1_21x3
      (any_drop_split _ _ 20 7 c_0_0_1_21x4
      (any_drop_split _ _ 27 1 c_0_0_1_21x5
      (any_drop_split _ _ 28 1 (heavy_step (specP 1 4) [0, 0, 1, 21] 28 6 n_0_0_1_21_28)
      (any_drop_split _ _ 29 1 c_0_0_1_21x7
      (any_drop_split _ _ 30 3 c_0_0_1_21x8
      (any_drop_split _ _ 33 6 c_0_0_1_21x9
      (any_drop_split _ _ 39 2 c_0_0_1_21x10
      (any_drop_split _ _ 41 1 (heavy_step (specP 1 4) [0, 0, 1, 21] 41 6 n_0_0_1_21_41)
      (t_0_0_1_21)))))))))))))

theorem c_0_0_1_9x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 9])).drop 0).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_9x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 9])).drop 10).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_9x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 9])).drop 19).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_9x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 9])).drop 29).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_9x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 9])).drop 37).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_9x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 9])).drop 39).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_9x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 9])).drop 41).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_1_9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 9])).drop 43).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_9 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 9]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 9] 6
    (any_drop_split _ _ 0 10 c_0_0_1_9x0
      (any_drop_split _ _ 10 9 c_0_0_1_9x1
      (any_drop_split _ _ 19 10 c_0_0_1_9x2
      (any_drop_split _ _ 29 7 c_0_0_1_9x3
      (any_drop_split _ _ 36 1 (heavy_step (specP 1 4) [0, 0, 1, 9] 36 6 n_0_0_1_9_36)
      (any_drop_split _ _ 37 1 c_0_0_1_9x5
      (any_drop_split _ _ 38 1 (heavy_step (specP 1 4) [0, 0, 1, 9] 38 6 n_0_0_1_9_38)
      (any_drop_split _ _ 39 1 c_0_0_1_9x7
      (any_drop_split _ _ 40 1 (heavy_step (specP 1 4) [0, 0, 1, 9] 40 6 n_0_0_1_9_40)
      (any_drop_split _ _ 41 1 c_0_0_1_9x9
      (any_drop_split _ _ 42 1 (heavy_step (specP 1 4) [0, 0, 1, 9] 42 6 n_0_0_1_9_42)
      (t_0_0_1_9))))))))))))

theorem c_0_0_2_16x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 0).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 13).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 20).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 21).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 24).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 35).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 41).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 45).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 46).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_16x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 16])).drop 59).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_16 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 16]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 16] 6
    (any_drop_split _ _ 0 13 c_0_0_2_16x0
      (any_drop_split _ _ 13 7 c_0_0_2_16x1
      (any_drop_split _ _ 20 1 c_0_0_2_16x2
      (any_drop_split _ _ 21 3 c_0_0_2_16x3
      (any_drop_split _ _ 24 11 c_0_0_2_16x4
      (any_drop_split _ _ 35 6 c_0_0_2_16x5
      (any_drop_split _ _ 41 4 c_0_0_2_16x6
      (any_drop_split _ _ 45 1 c_0_0_2_16x7
      (any_drop_split _ _ 46 12 c_0_0_2_16x8
      (any_drop_split _ _ 58 1 (heavy_step (specP 1 4) [0, 0, 2, 16] 58 6 n_0_0_2_16_58)
      (c_0_0_2_16x10)))))))))))

theorem c_0_0_2_19x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 19])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_19x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 19])).drop 4).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_19x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 19])).drop 12).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_19x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 19])).drop 16).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_19x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 19])).drop 22).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_19x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 19])).drop 30).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_19x6 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 19])).drop 36).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_19 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 19]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 19] 6
    (any_drop_split _ _ 0 4 c_0_0_2_19x0
      (any_drop_split _ _ 4 8 c_0_0_2_19x1
      (any_drop_split _ _ 12 4 c_0_0_2_19x2
      (any_drop_split _ _ 16 6 c_0_0_2_19x3
      (any_drop_split _ _ 22 8 c_0_0_2_19x4
      (any_drop_split _ _ 30 6 c_0_0_2_19x5
      (c_0_0_2_19x6)))))))

theorem c_0_0_3_0x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 1).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 4).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 16).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 23).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 38).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 47).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 49).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 56).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 0])).drop 64).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_0 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 3, 0] 0 6 n_0_0_3_0_0)
      (any_drop_split _ _ 1 2 c_0_0_3_0x1
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 3, 0] 3 6 n_0_0_3_0_3)
      (any_drop_split _ _ 4 12 c_0_0_3_0x3
      (any_drop_split _ _ 16 6 c_0_0_3_0x4
      (any_drop_split _ _ 22 1 (heavy_step (specP 1 4) [0, 0, 3, 0] 22 6 n_0_0_3_0_22)
      (any_drop_split _ _ 23 15 c_0_0_3_0x6
      (any_drop_split _ _ 38 9 c_0_0_3_0x7
      (any_drop_split _ _ 47 2 c_0_0_3_0x8
      (any_drop_split _ _ 49 7 c_0_0_3_0x9
      (any_drop_split _ _ 56 8 c_0_0_3_0x10
      (c_0_0_3_0x11))))))))))))

theorem c_0_0_3_11x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 5).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 9).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 13).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 19).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 20).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 21).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 30).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 32).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 33).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_11x12 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 11])).drop 40).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_11 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 11] 6
    (any_drop_split _ _ 0 4 c_0_0_3_11x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 3, 11] 4 6 n_0_0_3_11_4)
      (any_drop_split _ _ 5 4 c_0_0_3_11x2
      (any_drop_split _ _ 9 4 c_0_0_3_11x3
      (any_drop_split _ _ 13 5 c_0_0_3_11x4
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 3, 11] 18 6 n_0_0_3_11_18)
      (any_drop_split _ _ 19 1 c_0_0_3_11x6
      (any_drop_split _ _ 20 1 c_0_0_3_11x7
      (any_drop_split _ _ 21 9 c_0_0_3_11x8
      (any_drop_split _ _ 30 2 c_0_0_3_11x9
      (any_drop_split _ _ 32 1 c_0_0_3_11x10
      (any_drop_split _ _ 33 7 c_0_0_3_11x11
      (c_0_0_3_11x12)))))))))))))

end Zeros1

end PlaneGram

end Conway99
