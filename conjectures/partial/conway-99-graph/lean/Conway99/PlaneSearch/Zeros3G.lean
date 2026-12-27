module

public import Conway99.PlaneSearch.Zeros3E

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros3

open GramSearch

theorem c_0_0_0_0_1_0_4x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0, 4])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0_4x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0, 4])).drop 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_0_4 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0, 4]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 0, 4] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_1_0_4x0
      (c_0_0_0_0_1_0_4x1))

theorem c_0_0_0_0_1_18_52x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18, 52])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18_52x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18, 52])).drop 11).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18_52x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18, 52])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_18_52 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18, 52]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 18, 52] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_1_18_52x0
      (any_drop_split _ _ 11 12 c_0_0_0_0_1_18_52x1
      (c_0_0_0_0_1_18_52x2)))

theorem c_0_0_0_0_1_19_11x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19, 11])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19_11x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19, 11])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_19_11 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19, 11]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 19, 11] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_1_19_11x0
      (c_0_0_0_0_1_19_11x1))

theorem c_0_0_0_0_1_3_45x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3, 45])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3_45x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3, 45])).drop 13).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3_45x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3, 45])).drop 26).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3_45x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3, 45])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_3_45 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3, 45]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 3, 45] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_1_3_45x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_1_3_45x1
      (any_drop_split _ _ 26 11 c_0_0_0_0_1_3_45x2
      (c_0_0_0_0_1_3_45x3))))

theorem c_0_0_0_0_2_3_30x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3, 30])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3_30x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3, 30])).drop 13).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3_30x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3, 30])).drop 26).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3_30x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3, 30])).drop 38).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_3_30 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3, 30]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 3, 30] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_2_3_30x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_2_3_30x1
      (any_drop_split _ _ 26 12 c_0_0_0_0_2_3_30x2
      (c_0_0_0_0_2_3_30x3))))

theorem c_0_0_0_0_2_5_63x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5, 63])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5_63x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5, 63])).drop 11).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5_63x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5, 63])).drop 22).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_5_63 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5, 63]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 5, 63] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_2_5_63x0
      (any_drop_split _ _ 11 11 c_0_0_0_0_2_5_63x1
      (c_0_0_0_0_2_5_63x2)))

theorem c_0_0_0_0_3_0_3x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0, 3])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0_3x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0, 3])).drop 12).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0_3x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0, 3])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0_3x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0, 3])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_0_3 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0, 3]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 0, 3] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_3_0_3x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_3_0_3x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_3_0_3x2
      (c_0_0_0_0_3_0_3x3))))

theorem c_0_0_0_0_3_10_48x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10, 48])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10_48x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10, 48])).drop 13).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10_48x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10, 48])).drop 26).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_10_48 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10, 48]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 10, 48] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_10_48x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_3_10_48x1
      (c_0_0_0_0_3_10_48x2)))

theorem c_0_0_0_0_3_9_66x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9, 66])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9_66x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9, 66])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9_66x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9, 66])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9_66x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9, 66])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_9_66 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9, 66]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 9, 66] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_9_66x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_3_9_66x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_3_9_66x2
      (c_0_0_0_0_3_9_66x3))))

theorem c_0_0_0_0_0_12x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 5).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 8).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 16).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 21).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 24).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 30).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 34).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 36).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 41).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 45).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 48).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 51).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 53).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 55).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 58).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 64).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 67).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 72).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 79).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 82).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 84).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 87).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_12x25 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_12 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 12]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 12] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_12x0
      (any_drop_split _ _ 5 3 c_0_0_0_0_0_12x1
      (any_drop_split _ _ 8 5 c_0_0_0_0_0_12x2
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_12x3
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_12x4
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_12x5
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_12x6
      (any_drop_split _ _ 24 6 c_0_0_0_0_0_12x7
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_12x8
      (any_drop_split _ _ 34 2 c_0_0_0_0_0_12x9
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_12x10
      (any_drop_split _ _ 41 4 c_0_0_0_0_0_12x11
      (any_drop_split _ _ 45 3 c_0_0_0_0_0_12x12
      (any_drop_split _ _ 48 3 c_0_0_0_0_0_12x13
      (any_drop_split _ _ 51 2 c_0_0_0_0_0_12x14
      (any_drop_split _ _ 53 2 c_0_0_0_0_0_12x15
      (any_drop_split _ _ 55 3 c_0_0_0_0_0_12x16
      (any_drop_split _ _ 58 6 c_0_0_0_0_0_12x17
      (any_drop_split _ _ 64 3 c_0_0_0_0_0_12x18
      (any_drop_split _ _ 67 5 c_0_0_0_0_0_12x19
      (any_drop_split _ _ 72 7 c_0_0_0_0_0_12x20
      (any_drop_split _ _ 79 3 c_0_0_0_0_0_12x21
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_12x22
      (any_drop_split _ _ 84 3 c_0_0_0_0_0_12x23
      (any_drop_split _ _ 87 3 c_0_0_0_0_0_12x24
      (c_0_0_0_0_0_12x25))))))))))))))))))))))))))

theorem c_0_0_0_0_1_0x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 3).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 5).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 10).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 12).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 15).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 20).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 21).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 30).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 34).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 41).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 44).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 46).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 49).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 55).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 58).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 63).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 67).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 71).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 73).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 78).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 82).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 84).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 86).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_0x27 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_0 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 0]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 0] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_1_0x0
      (any_drop_split _ _ 3 1 c_0_0_0_0_1_0x1
      (any_drop_split _ _ 4 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 0] 4 4 n_0_0_0_0_1_0_4)
      (any_drop_split _ _ 5 5 c_0_0_0_0_1_0x3
      (any_drop_split _ _ 10 2 c_0_0_0_0_1_0x4
      (any_drop_split _ _ 12 3 c_0_0_0_0_1_0x5
      (any_drop_split _ _ 15 5 c_0_0_0_0_1_0x6
      (any_drop_split _ _ 20 1 c_0_0_0_0_1_0x7
      (any_drop_split _ _ 21 5 c_0_0_0_0_1_0x8
      (any_drop_split _ _ 26 4 c_0_0_0_0_1_0x9
      (any_drop_split _ _ 30 4 c_0_0_0_0_1_0x10
      (any_drop_split _ _ 34 5 c_0_0_0_0_1_0x11
      (any_drop_split _ _ 39 2 c_0_0_0_0_1_0x12
      (any_drop_split _ _ 41 3 c_0_0_0_0_1_0x13
      (any_drop_split _ _ 44 2 c_0_0_0_0_1_0x14
      (any_drop_split _ _ 46 3 c_0_0_0_0_1_0x15
      (any_drop_split _ _ 49 6 c_0_0_0_0_1_0x16
      (any_drop_split _ _ 55 3 c_0_0_0_0_1_0x17
      (any_drop_split _ _ 58 5 c_0_0_0_0_1_0x18
      (any_drop_split _ _ 63 4 c_0_0_0_0_1_0x19
      (any_drop_split _ _ 67 4 c_0_0_0_0_1_0x20
      (any_drop_split _ _ 71 2 c_0_0_0_0_1_0x21
      (any_drop_split _ _ 73 5 c_0_0_0_0_1_0x22
      (any_drop_split _ _ 78 4 c_0_0_0_0_1_0x23
      (any_drop_split _ _ 82 2 c_0_0_0_0_1_0x24
      (any_drop_split _ _ 84 2 c_0_0_0_0_1_0x25
      (any_drop_split _ _ 86 4 c_0_0_0_0_1_0x26
      (c_0_0_0_0_1_0x27))))))))))))))))))))))))))))

theorem c_0_0_0_0_1_18x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 4).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 8).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 10).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 13).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 18).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 21).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 27).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 30).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 32).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 37).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 43).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_18x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 47).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_1_18 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18])).drop 53).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_18 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 18]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 18] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_1_18x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_1_18x1
      (any_drop_split _ _ 8 2 c_0_0_0_0_1_18x2
      (any_drop_split _ _ 10 3 c_0_0_0_0_1_18x3
      (any_drop_split _ _ 13 5 c_0_0_0_0_1_18x4
      (any_drop_split _ _ 18 3 c_0_0_0_0_1_18x5
      (any_drop_split _ _ 21 6 c_0_0_0_0_1_18x6
      (any_drop_split _ _ 27 3 c_0_0_0_0_1_18x7
      (any_drop_split _ _ 30 2 c_0_0_0_0_1_18x8
      (any_drop_split _ _ 32 5 c_0_0_0_0_1_18x9
      (any_drop_split _ _ 37 6 c_0_0_0_0_1_18x10
      (any_drop_split _ _ 43 4 c_0_0_0_0_1_18x11
      (any_drop_split _ _ 47 5 c_0_0_0_0_1_18x12
      (any_drop_split _ _ 52 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 18] 52 4 n_0_0_0_0_1_18_52)
      (t_0_0_0_0_1_18)))))))))))))))

theorem c_0_0_0_0_1_19x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 6).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 9).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 12).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 16).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 18).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 21).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 30).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 33).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 34).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 36).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_19x16 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_19 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 19]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 19] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_1_19x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_1_19x1
      (any_drop_split _ _ 4 2 c_0_0_0_0_1_19x2
      (any_drop_split _ _ 6 3 c_0_0_0_0_1_19x3
      (any_drop_split _ _ 9 2 c_0_0_0_0_1_19x4
      (any_drop_split _ _ 11 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 19] 11 4 n_0_0_0_0_1_19_11)
      (any_drop_split _ _ 12 4 c_0_0_0_0_1_19x6
      (any_drop_split _ _ 16 2 c_0_0_0_0_1_19x7
      (any_drop_split _ _ 18 3 c_0_0_0_0_1_19x8
      (any_drop_split _ _ 21 5 c_0_0_0_0_1_19x9
      (any_drop_split _ _ 26 4 c_0_0_0_0_1_19x10
      (any_drop_split _ _ 30 3 c_0_0_0_0_1_19x11
      (any_drop_split _ _ 33 1 c_0_0_0_0_1_19x12
      (any_drop_split _ _ 34 2 c_0_0_0_0_1_19x13
      (any_drop_split _ _ 36 3 c_0_0_0_0_1_19x14
      (any_drop_split _ _ 39 2 c_0_0_0_0_1_19x15
      (c_0_0_0_0_1_19x16)))))))))))))))))

theorem c_0_0_0_0_1_20x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_20x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 5).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_20x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 9).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_20x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 15).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_20x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 22).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_20x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 27).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_20x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 31).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_20x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 36).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_20x8 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20])).drop 40).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_20 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 20]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 20] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_1_20x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_1_20x1
      (any_drop_split _ _ 9 6 c_0_0_0_0_1_20x2
      (any_drop_split _ _ 15 7 c_0_0_0_0_1_20x3
      (any_drop_split _ _ 22 5 c_0_0_0_0_1_20x4
      (any_drop_split _ _ 27 4 c_0_0_0_0_1_20x5
      (any_drop_split _ _ 31 5 c_0_0_0_0_1_20x6
      (any_drop_split _ _ 36 4 c_0_0_0_0_1_20x7
      (c_0_0_0_0_1_20x8)))))))))

theorem c_0_0_0_0_1_3x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 5).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 9).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 14).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 20).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 25).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 30).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 35).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 40).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 46).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 50).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 53).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 58).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 61).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_3x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3])).drop 64).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_3 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 3]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 3] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_1_3x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_1_3x1
      (any_drop_split _ _ 9 5 c_0_0_0_0_1_3x2
      (any_drop_split _ _ 14 6 c_0_0_0_0_1_3x3
      (any_drop_split _ _ 20 5 c_0_0_0_0_1_3x4
      (any_drop_split _ _ 25 5 c_0_0_0_0_1_3x5
      (any_drop_split _ _ 30 5 c_0_0_0_0_1_3x6
      (any_drop_split _ _ 35 5 c_0_0_0_0_1_3x7
      (any_drop_split _ _ 40 5 c_0_0_0_0_1_3x8
      (any_drop_split _ _ 45 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 3] 45 4 n_0_0_0_0_1_3_45)
      (any_drop_split _ _ 46 4 c_0_0_0_0_1_3x10
      (any_drop_split _ _ 50 3 c_0_0_0_0_1_3x11
      (any_drop_split _ _ 53 5 c_0_0_0_0_1_3x12
      (any_drop_split _ _ 58 3 c_0_0_0_0_1_3x13
      (any_drop_split _ _ 61 3 c_0_0_0_0_1_3x14
      (c_0_0_0_0_1_3x15))))))))))))))))

theorem c_0_0_0_0_2_3x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 5).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 8).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 15).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 21).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 28).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 31).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 36).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 40).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 45).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 50).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 54).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 58).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 64).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_3x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3])).drop 67).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_3 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 3]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 3] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_2_3x0
      (any_drop_split _ _ 5 3 c_0_0_0_0_2_3x1
      (any_drop_split _ _ 8 7 c_0_0_0_0_2_3x2
      (any_drop_split _ _ 15 6 c_0_0_0_0_2_3x3
      (any_drop_split _ _ 21 7 c_0_0_0_0_2_3x4
      (any_drop_split _ _ 28 2 c_0_0_0_0_2_3x5
      (any_drop_split _ _ 30 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 3] 30 4 n_0_0_0_0_2_3_30)
      (any_drop_split _ _ 31 5 c_0_0_0_0_2_3x7
      (any_drop_split _ _ 36 4 c_0_0_0_0_2_3x8
      (any_drop_split _ _ 40 5 c_0_0_0_0_2_3x9
      (any_drop_split _ _ 45 5 c_0_0_0_0_2_3x10
      (any_drop_split _ _ 50 4 c_0_0_0_0_2_3x11
      (any_drop_split _ _ 54 4 c_0_0_0_0_2_3x12
      (any_drop_split _ _ 58 6 c_0_0_0_0_2_3x13
      (any_drop_split _ _ 64 3 c_0_0_0_0_2_3x14
      (c_0_0_0_0_2_3x15))))))))))))))))

theorem c_0_0_0_0_2_5x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 4).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 5).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 7).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 10).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 19).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 25).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 30).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 35).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 40).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 42).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 44).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 48).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 51).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 53).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 56).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 58).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 61).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 64).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 67).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 70).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 74).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 77).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 82).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 87).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x27 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 88).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_5x28 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_5 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 5]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 5] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_2_5x0
      (any_drop_split _ _ 4 1 c_0_0_0_0_2_5x1
      (any_drop_split _ _ 5 2 c_0_0_0_0_2_5x2
      (any_drop_split _ _ 7 3 c_0_0_0_0_2_5x3
      (any_drop_split _ _ 10 4 c_0_0_0_0_2_5x4
      (any_drop_split _ _ 14 5 c_0_0_0_0_2_5x5
      (any_drop_split _ _ 19 6 c_0_0_0_0_2_5x6
      (any_drop_split _ _ 25 5 c_0_0_0_0_2_5x7
      (any_drop_split _ _ 30 5 c_0_0_0_0_2_5x8
      (any_drop_split _ _ 35 5 c_0_0_0_0_2_5x9
      (any_drop_split _ _ 40 2 c_0_0_0_0_2_5x10
      (any_drop_split _ _ 42 2 c_0_0_0_0_2_5x11
      (any_drop_split _ _ 44 4 c_0_0_0_0_2_5x12
      (any_drop_split _ _ 48 3 c_0_0_0_0_2_5x13
      (any_drop_split _ _ 51 2 c_0_0_0_0_2_5x14
      (any_drop_split _ _ 53 3 c_0_0_0_0_2_5x15
      (any_drop_split _ _ 56 2 c_0_0_0_0_2_5x16
      (any_drop_split _ _ 58 3 c_0_0_0_0_2_5x17
      (any_drop_split _ _ 61 2 c_0_0_0_0_2_5x18
      (any_drop_split _ _ 63 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 5] 63 4 n_0_0_0_0_2_5_63)
      (any_drop_split _ _ 64 3 c_0_0_0_0_2_5x20
      (any_drop_split _ _ 67 3 c_0_0_0_0_2_5x21
      (any_drop_split _ _ 70 4 c_0_0_0_0_2_5x22
      (any_drop_split _ _ 74 3 c_0_0_0_0_2_5x23
      (any_drop_split _ _ 77 5 c_0_0_0_0_2_5x24
      (any_drop_split _ _ 82 5 c_0_0_0_0_2_5x25
      (any_drop_split _ _ 87 1 c_0_0_0_0_2_5x26
      (any_drop_split _ _ 88 2 c_0_0_0_0_2_5x27
      (c_0_0_0_0_2_5x28)))))))))))))))))))))))))))))

theorem c_0_0_0_0_3_0x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 4).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 10).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 16).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 21).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 25).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 34).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 37).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 42).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 47).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 51).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 55).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 59).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 62).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_0x17 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0])).drop 64).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_0 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 0]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 0] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_3_0x0
      (any_drop_split _ _ 3 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 0] 3 4 n_0_0_0_0_3_0_3)
      (any_drop_split _ _ 4 6 c_0_0_0_0_3_0x2
      (any_drop_split _ _ 10 3 c_0_0_0_0_3_0x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_3_0x4
      (any_drop_split _ _ 16 5 c_0_0_0_0_3_0x5
      (any_drop_split _ _ 21 4 c_0_0_0_0_3_0x6
      (any_drop_split _ _ 25 6 c_0_0_0_0_3_0x7
      (any_drop_split _ _ 31 3 c_0_0_0_0_3_0x8
      (any_drop_split _ _ 34 3 c_0_0_0_0_3_0x9
      (any_drop_split _ _ 37 5 c_0_0_0_0_3_0x10
      (any_drop_split _ _ 42 5 c_0_0_0_0_3_0x11
      (any_drop_split _ _ 47 4 c_0_0_0_0_3_0x12
      (any_drop_split _ _ 51 4 c_0_0_0_0_3_0x13
      (any_drop_split _ _ 55 4 c_0_0_0_0_3_0x14
      (any_drop_split _ _ 59 3 c_0_0_0_0_3_0x15
      (any_drop_split _ _ 62 2 c_0_0_0_0_3_0x16
      (c_0_0_0_0_3_0x17))))))))))))))))))

theorem c_0_0_0_0_3_10x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 3).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 8).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 19).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 24).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 28).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 33).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 37).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 43).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 49).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_10x12 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10])).drop 55).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_10 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 10]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 10] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_3_10x0
      (any_drop_split _ _ 3 5 c_0_0_0_0_3_10x1
      (any_drop_split _ _ 8 6 c_0_0_0_0_3_10x2
      (any_drop_split _ _ 14 5 c_0_0_0_0_3_10x3
      (any_drop_split _ _ 19 5 c_0_0_0_0_3_10x4
      (any_drop_split _ _ 24 4 c_0_0_0_0_3_10x5
      (any_drop_split _ _ 28 5 c_0_0_0_0_3_10x6
      (any_drop_split _ _ 33 4 c_0_0_0_0_3_10x7
      (any_drop_split _ _ 37 6 c_0_0_0_0_3_10x8
      (any_drop_split _ _ 43 5 c_0_0_0_0_3_10x9
      (any_drop_split _ _ 48 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 10] 48 4 n_0_0_0_0_3_10_48)
      (any_drop_split _ _ 49 6 c_0_0_0_0_3_10x11
      (c_0_0_0_0_3_10x12)))))))))))))

theorem c_0_0_0_0_3_11x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 11])).drop 0).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_11x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 11])).drop 6).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_11x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 11])).drop 15).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_11x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 11])).drop 21).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_11x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 11])).drop 29).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_11x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 11])).drop 35).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_11x6 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 11])).drop 42).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_11 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 11]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 11] 4
    (any_drop_split _ _ 0 6 c_0_0_0_0_3_11x0
      (any_drop_split _ _ 6 9 c_0_0_0_0_3_11x1
      (any_drop_split _ _ 15 6 c_0_0_0_0_3_11x2
      (any_drop_split _ _ 21 8 c_0_0_0_0_3_11x3
      (any_drop_split _ _ 29 6 c_0_0_0_0_3_11x4
      (any_drop_split _ _ 35 7 c_0_0_0_0_3_11x5
      (c_0_0_0_0_3_11x6)))))))

theorem c_0_0_0_0_3_9x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 0).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 6).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 11).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 15).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 19).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 24).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 27).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 32).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 35).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 42).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 46).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 51).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 59).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_9x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 65).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_3_9 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9])).drop 67).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_9 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 9]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 9] 4
    (any_drop_split _ _ 0 6 c_0_0_0_0_3_9x0
      (any_drop_split _ _ 6 5 c_0_0_0_0_3_9x1
      (any_drop_split _ _ 11 4 c_0_0_0_0_3_9x2
      (any_drop_split _ _ 15 4 c_0_0_0_0_3_9x3
      (any_drop_split _ _ 19 5 c_0_0_0_0_3_9x4
      (any_drop_split _ _ 24 3 c_0_0_0_0_3_9x5
      (any_drop_split _ _ 27 5 c_0_0_0_0_3_9x6
      (any_drop_split _ _ 32 3 c_0_0_0_0_3_9x7
      (any_drop_split _ _ 35 7 c_0_0_0_0_3_9x8
      (any_drop_split _ _ 42 4 c_0_0_0_0_3_9x9
      (any_drop_split _ _ 46 5 c_0_0_0_0_3_9x10
      (any_drop_split _ _ 51 8 c_0_0_0_0_3_9x11
      (any_drop_split _ _ 59 6 c_0_0_0_0_3_9x12
      (any_drop_split _ _ 65 1 c_0_0_0_0_3_9x13
      (any_drop_split _ _ 66 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 9] 66 4 n_0_0_0_0_3_9_66)
      (t_0_0_0_0_3_9))))))))))))))))

end Zeros3

end PlaneGram

end Conway99
