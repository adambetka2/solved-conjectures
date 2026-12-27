module

public import Conway99.PlaneSearch.Zeros1

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros2

open GramSearch

theorem c_0_0_0_0_10_10_13x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10, 13])).drop 0).take 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_10_10_13x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10, 13])).drop 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_10_10_13 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10, 13]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 10, 10, 13] 3
    (any_drop_split _ _ 0 18 c_0_0_0_0_10_10_13x0
      (c_0_0_0_0_10_10_13x1))

theorem c_0_0_0_0_10_10_4x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10, 4])).drop 0).take 19).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_10_10_4x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10, 4])).drop 19).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_10_10_4 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 10, 10, 4] 3
    (any_drop_split _ _ 0 19 c_0_0_0_0_10_10_4x0
      (c_0_0_0_0_10_10_4x1))

theorem c_0_0_0_0_10_45_13x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45, 13])).drop 0).take 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_10_45_13x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45, 13])).drop 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_10_45_13 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45, 13]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 10, 45, 13] 3
    (any_drop_split _ _ 0 21 c_0_0_0_0_10_45_13x0
      (c_0_0_0_0_10_45_13x1))

theorem c_0_0_0_0_10_45_4x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45, 4])).drop 0).take 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_10_45_4x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45, 4])).drop 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_10_45_4 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 10, 45, 4] 3
    (any_drop_split _ _ 0 18 c_0_0_0_0_10_45_4x0
      (c_0_0_0_0_10_45_4x1))

theorem c_0_0_0_0_10_10x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10])).drop 0).take 4).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_10_10x2 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10])).drop 5).take 8).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_10_10x4 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10])).drop 14).take 11).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_10_10x5 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10])).drop 25).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_10_10 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 10]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 10, 10] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_10_10x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 10, 10] 4 4 n_0_0_0_0_10_10_4)
      (any_drop_split _ _ 5 8 c_0_0_0_0_10_10x2
      (any_drop_split _ _ 13 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 10, 10] 13 4 n_0_0_0_0_10_10_13)
      (any_drop_split _ _ 14 11 c_0_0_0_0_10_10x4
      (c_0_0_0_0_10_10x5))))))

theorem c_0_0_0_0_10_45x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45])).drop 0).take 4).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_10_45x2 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45])).drop 5).take 8).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_10_45x4 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45])).drop 14).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_10_45 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 10, 45]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 10, 45] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_10_45x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 10, 45] 4 4 n_0_0_0_0_10_45_4)
      (any_drop_split _ _ 5 8 c_0_0_0_0_10_45x2
      (any_drop_split _ _ 13 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 10, 45] 13 4 n_0_0_0_0_10_45_13)
      (c_0_0_0_0_10_45x4)))))

theorem c_0_0_0_0_19_25x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 19, 25])).drop 0).take 20).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_19_25x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 19, 25])).drop 20).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_19_25 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 19, 25]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 19, 25] 4
    (any_drop_split _ _ 0 20 c_0_0_0_0_19_25x0
      (c_0_0_0_0_19_25x1))

theorem c_0_0_0_1_16_63x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 16, 63])).drop 0).take 25).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_16_63x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 16, 63])).drop 25).take 19).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_16_63x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 16, 63])).drop 44).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_16_63 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 16, 63]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 16, 63] 4
    (any_drop_split _ _ 0 25 c_0_0_0_1_16_63x0
      (any_drop_split _ _ 25 19 c_0_0_0_1_16_63x1
      (c_0_0_0_1_16_63x2)))

theorem c_0_0_0_2_13_52x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 13, 52])).drop 0).take 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_13_52x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 13, 52])).drop 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_13_52 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 13, 52]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 13, 52] 4
    (any_drop_split _ _ 0 24 c_0_0_0_2_13_52x0
      (c_0_0_0_2_13_52x1))

theorem c_0_0_0_2_3_30x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 3, 30])).drop 0).take 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_3_30x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 3, 30])).drop 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_3_30 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 3, 30]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 3, 30] 4
    (any_drop_split _ _ 0 23 c_0_0_0_2_3_30x0
      (c_0_0_0_2_3_30x1))

theorem c_0_0_0_3_6_66x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 6, 66])).drop 0).take 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_6_66x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 6, 66])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_6_66 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 6, 66]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 6, 66] 4
    (any_drop_split _ _ 0 18 c_0_0_0_3_6_66x0
      (c_0_0_0_3_6_66x1))

theorem c_0_0_0_4_5_38x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 5, 38])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_4_5_38x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 5, 38])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_4_5_38 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 5, 38]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 5, 38] 4
    (any_drop_split _ _ 0 12 c_0_0_0_4_5_38x0
      (c_0_0_0_4_5_38x1))

theorem c_0_0_0_0_10x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 7).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 9).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 11).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 19).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 21).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 25).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 30).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 35).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 40).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 42).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 46).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 51).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 53).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 56).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 61).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 65).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 74).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 80).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x22 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 81).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x23 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 83).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_10x24 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10])).drop 85).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_10 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 10]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 10] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_10x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_10x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_10x2
      (any_drop_split _ _ 9 1 c_0_0_0_0_10x3
      (any_drop_split _ _ 10 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 10] 10 5 n_0_0_0_0_10_10)
      (any_drop_split _ _ 11 8 c_0_0_0_0_10x5
      (any_drop_split _ _ 19 2 c_0_0_0_0_10x6
      (any_drop_split _ _ 21 4 c_0_0_0_0_10x7
      (any_drop_split _ _ 25 5 c_0_0_0_0_10x8
      (any_drop_split _ _ 30 5 c_0_0_0_0_10x9
      (any_drop_split _ _ 35 5 c_0_0_0_0_10x10
      (any_drop_split _ _ 40 2 c_0_0_0_0_10x11
      (any_drop_split _ _ 42 3 c_0_0_0_0_10x12
      (any_drop_split _ _ 45 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 10] 45 5 n_0_0_0_0_10_45)
      (any_drop_split _ _ 46 5 c_0_0_0_0_10x14
      (any_drop_split _ _ 51 2 c_0_0_0_0_10x15
      (any_drop_split _ _ 53 3 c_0_0_0_0_10x16
      (any_drop_split _ _ 56 5 c_0_0_0_0_10x17
      (any_drop_split _ _ 61 4 c_0_0_0_0_10x18
      (any_drop_split _ _ 65 9 c_0_0_0_0_10x19
      (any_drop_split _ _ 74 6 c_0_0_0_0_10x20
      (any_drop_split _ _ 80 1 c_0_0_0_0_10x21
      (any_drop_split _ _ 81 2 c_0_0_0_0_10x22
      (any_drop_split _ _ 83 2 c_0_0_0_0_10x23
      (c_0_0_0_0_10x24)))))))))))))))))))))))))

theorem c_0_0_0_0_19x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 2).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 3).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 7).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 11).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 13).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 16).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 20).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 22).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 26).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 28).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_19x13 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19])).drop 32).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_19 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 19]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 19] 5
    (any_drop_split _ _ 0 2 c_0_0_0_0_19x0
      (any_drop_split _ _ 2 1 c_0_0_0_0_19x1
      (any_drop_split _ _ 3 1 c_0_0_0_0_19x2
      (any_drop_split _ _ 4 3 c_0_0_0_0_19x3
      (any_drop_split _ _ 7 4 c_0_0_0_0_19x4
      (any_drop_split _ _ 11 2 c_0_0_0_0_19x5
      (any_drop_split _ _ 13 3 c_0_0_0_0_19x6
      (any_drop_split _ _ 16 4 c_0_0_0_0_19x7
      (any_drop_split _ _ 20 2 c_0_0_0_0_19x8
      (any_drop_split _ _ 22 3 c_0_0_0_0_19x9
      (any_drop_split _ _ 25 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 19] 25 5 n_0_0_0_0_19_25)
      (any_drop_split _ _ 26 2 c_0_0_0_0_19x11
      (any_drop_split _ _ 28 4 c_0_0_0_0_19x12
      (c_0_0_0_0_19x13))))))))))))))

theorem c_0_0_0_0_21x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 0).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_21x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 6).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_21x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 10).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_21x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 14).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_21x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 20).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_21x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 25).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_21x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 31).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_21x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 37).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_21x8 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21])).drop 42).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_21 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 21]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 21] 5
    (any_drop_split _ _ 0 6 c_0_0_0_0_21x0
      (any_drop_split _ _ 6 4 c_0_0_0_0_21x1
      (any_drop_split _ _ 10 4 c_0_0_0_0_21x2
      (any_drop_split _ _ 14 6 c_0_0_0_0_21x3
      (any_drop_split _ _ 20 5 c_0_0_0_0_21x4
      (any_drop_split _ _ 25 6 c_0_0_0_0_21x5
      (any_drop_split _ _ 31 6 c_0_0_0_0_21x6
      (any_drop_split _ _ 37 5 c_0_0_0_0_21x7
      (c_0_0_0_0_21x8)))))))))

theorem c_0_0_0_1_12x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 0).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 9).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 12).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 16).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 20).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 24).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 31).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 38).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 42).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 45).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 48).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 55).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 58).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 59).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 64).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 67).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 73).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 77).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 81).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 82).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 85).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_12x21 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12])).drop 89).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_12 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 12]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 12] 5
    (any_drop_split _ _ 0 9 c_0_0_0_1_12x0
      (any_drop_split _ _ 9 3 c_0_0_0_1_12x1
      (any_drop_split _ _ 12 4 c_0_0_0_1_12x2
      (any_drop_split _ _ 16 4 c_0_0_0_1_12x3
      (any_drop_split _ _ 20 4 c_0_0_0_1_12x4
      (any_drop_split _ _ 24 7 c_0_0_0_1_12x5
      (any_drop_split _ _ 31 7 c_0_0_0_1_12x6
      (any_drop_split _ _ 38 4 c_0_0_0_1_12x7
      (any_drop_split _ _ 42 3 c_0_0_0_1_12x8
      (any_drop_split _ _ 45 3 c_0_0_0_1_12x9
      (any_drop_split _ _ 48 7 c_0_0_0_1_12x10
      (any_drop_split _ _ 55 3 c_0_0_0_1_12x11
      (any_drop_split _ _ 58 1 c_0_0_0_1_12x12
      (any_drop_split _ _ 59 5 c_0_0_0_1_12x13
      (any_drop_split _ _ 64 3 c_0_0_0_1_12x14
      (any_drop_split _ _ 67 6 c_0_0_0_1_12x15
      (any_drop_split _ _ 73 4 c_0_0_0_1_12x16
      (any_drop_split _ _ 77 4 c_0_0_0_1_12x17
      (any_drop_split _ _ 81 1 c_0_0_0_1_12x18
      (any_drop_split _ _ 82 3 c_0_0_0_1_12x19
      (any_drop_split _ _ 85 4 c_0_0_0_1_12x20
      (c_0_0_0_1_12x21))))))))))))))))))))))

theorem c_0_0_0_1_16x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 0).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 5).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 11).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 15).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 21).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 26).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 27).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 31).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 34).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 38).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 42).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 48).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 51).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 56).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 61).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 62).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 64).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_16x18 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16])).drop 68).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_16 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 16]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 16] 5
    (any_drop_split _ _ 0 5 c_0_0_0_1_16x0
      (any_drop_split _ _ 5 6 c_0_0_0_1_16x1
      (any_drop_split _ _ 11 4 c_0_0_0_1_16x2
      (any_drop_split _ _ 15 6 c_0_0_0_1_16x3
      (any_drop_split _ _ 21 5 c_0_0_0_1_16x4
      (any_drop_split _ _ 26 1 c_0_0_0_1_16x5
      (any_drop_split _ _ 27 4 c_0_0_0_1_16x6
      (any_drop_split _ _ 31 3 c_0_0_0_1_16x7
      (any_drop_split _ _ 34 4 c_0_0_0_1_16x8
      (any_drop_split _ _ 38 4 c_0_0_0_1_16x9
      (any_drop_split _ _ 42 6 c_0_0_0_1_16x10
      (any_drop_split _ _ 48 3 c_0_0_0_1_16x11
      (any_drop_split _ _ 51 5 c_0_0_0_1_16x12
      (any_drop_split _ _ 56 5 c_0_0_0_1_16x13
      (any_drop_split _ _ 61 1 c_0_0_0_1_16x14
      (any_drop_split _ _ 62 1 c_0_0_0_1_16x15
      (any_drop_split _ _ 63 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 16] 63 5 n_0_0_0_1_16_63)
      (any_drop_split _ _ 64 4 c_0_0_0_1_16x17
      (c_0_0_0_1_16x18)))))))))))))))))))

theorem c_0_0_0_1_7x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 0).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 9).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 17).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 24).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 33).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 40).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 49).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 58).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 65).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 71).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 78).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_7x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7])).drop 85).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_7 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 7]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 7] 5
    (any_drop_split _ _ 0 9 c_0_0_0_1_7x0
      (any_drop_split _ _ 9 8 c_0_0_0_1_7x1
      (any_drop_split _ _ 17 7 c_0_0_0_1_7x2
      (any_drop_split _ _ 24 9 c_0_0_0_1_7x3
      (any_drop_split _ _ 33 7 c_0_0_0_1_7x4
      (any_drop_split _ _ 40 9 c_0_0_0_1_7x5
      (any_drop_split _ _ 49 9 c_0_0_0_1_7x6
      (any_drop_split _ _ 58 7 c_0_0_0_1_7x7
      (any_drop_split _ _ 65 6 c_0_0_0_1_7x8
      (any_drop_split _ _ 71 7 c_0_0_0_1_7x9
      (any_drop_split _ _ 78 7 c_0_0_0_1_7x10
      (c_0_0_0_1_7x11))))))))))))

theorem c_0_0_0_2_13x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_13x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 8).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_13x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 13).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_13x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 20).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_13x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 28).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_13x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 32).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_13x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 38).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_13x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 45).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_13x9 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13])).drop 53).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_13 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 13]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 13] 5
    (any_drop_split _ _ 0 8 c_0_0_0_2_13x0
      (any_drop_split _ _ 8 5 c_0_0_0_2_13x1
      (any_drop_split _ _ 13 7 c_0_0_0_2_13x2
      (any_drop_split _ _ 20 8 c_0_0_0_2_13x3
      (any_drop_split _ _ 28 4 c_0_0_0_2_13x4
      (any_drop_split _ _ 32 6 c_0_0_0_2_13x5
      (any_drop_split _ _ 38 7 c_0_0_0_2_13x6
      (any_drop_split _ _ 45 7 c_0_0_0_2_13x7
      (any_drop_split _ _ 52 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 13] 52 5 n_0_0_0_2_13_52)
      (c_0_0_0_2_13x9))))))))))

theorem c_0_0_0_2_3x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 0).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 6).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 14).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 23).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 31).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 37).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 44).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 48).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 51).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 57).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 62).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_3x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3])).drop 68).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_3 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 3]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 3] 5
    (any_drop_split _ _ 0 6 c_0_0_0_2_3x0
      (any_drop_split _ _ 6 8 c_0_0_0_2_3x1
      (any_drop_split _ _ 14 9 c_0_0_0_2_3x2
      (any_drop_split _ _ 23 7 c_0_0_0_2_3x3
      (any_drop_split _ _ 30 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 3] 30 5 n_0_0_0_2_3_30)
      (any_drop_split _ _ 31 6 c_0_0_0_2_3x5
      (any_drop_split _ _ 37 7 c_0_0_0_2_3x6
      (any_drop_split _ _ 44 4 c_0_0_0_2_3x7
      (any_drop_split _ _ 48 3 c_0_0_0_2_3x8
      (any_drop_split _ _ 51 6 c_0_0_0_2_3x9
      (any_drop_split _ _ 57 5 c_0_0_0_2_3x10
      (any_drop_split _ _ 62 6 c_0_0_0_2_3x11
      (c_0_0_0_2_3x12)))))))))))))

theorem c_0_0_0_3_3x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3])).drop 0).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_3x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3])).drop 5).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_3x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3])).drop 13).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_3x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3])).drop 21).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_3x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3])).drop 30).take 10).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_3x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3])).drop 40).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_3x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3])).drop 49).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_3x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3])).drop 57).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_3 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 3]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 3] 5
    (any_drop_split _ _ 0 5 c_0_0_0_3_3x0
      (any_drop_split _ _ 5 8 c_0_0_0_3_3x1
      (any_drop_split _ _ 13 8 c_0_0_0_3_3x2
      (any_drop_split _ _ 21 9 c_0_0_0_3_3x3
      (any_drop_split _ _ 30 10 c_0_0_0_3_3x4
      (any_drop_split _ _ 40 9 c_0_0_0_3_3x5
      (any_drop_split _ _ 49 8 c_0_0_0_3_3x6
      (c_0_0_0_3_3x7))))))))

theorem c_0_0_0_3_6x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 0).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 9).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 17).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 23).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 28).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 34).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 40).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 45).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 53).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_6x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 61).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_3_6 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6])).drop 67).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_6 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 6]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 6] 5
    (any_drop_split _ _ 0 9 c_0_0_0_3_6x0
      (any_drop_split _ _ 9 8 c_0_0_0_3_6x1
      (any_drop_split _ _ 17 6 c_0_0_0_3_6x2
      (any_drop_split _ _ 23 5 c_0_0_0_3_6x3
      (any_drop_split _ _ 28 6 c_0_0_0_3_6x4
      (any_drop_split _ _ 34 6 c_0_0_0_3_6x5
      (any_drop_split _ _ 40 5 c_0_0_0_3_6x6
      (any_drop_split _ _ 45 8 c_0_0_0_3_6x7
      (any_drop_split _ _ 53 8 c_0_0_0_3_6x8
      (any_drop_split _ _ 61 5 c_0_0_0_3_6x9
      (any_drop_split _ _ 66 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 6] 66 5 n_0_0_0_3_6_66)
      (t_0_0_0_3_6))))))))))))

theorem c_0_0_0_4_4x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_4x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4])).drop 4).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_4x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4])).drop 12).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_4x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4])).drop 19).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_4x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4])).drop 24).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_4x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4])).drop 31).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_4x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4])).drop 37).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_4x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4])).drop 41).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_4 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 4] 5
    (any_drop_split _ _ 0 4 c_0_0_0_4_4x0
      (any_drop_split _ _ 4 8 c_0_0_0_4_4x1
      (any_drop_split _ _ 12 7 c_0_0_0_4_4x2
      (any_drop_split _ _ 19 5 c_0_0_0_4_4x3
      (any_drop_split _ _ 24 7 c_0_0_0_4_4x4
      (any_drop_split _ _ 31 6 c_0_0_0_4_4x5
      (any_drop_split _ _ 37 4 c_0_0_0_4_4x6
      (c_0_0_0_4_4x7))))))))

theorem c_0_0_0_4_5x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 2).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 6).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 8).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 14).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 18).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 24).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 29).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 34).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 36).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 39).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_5x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5])).drop 41).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_5 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 5]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 5] 5
    (any_drop_split _ _ 0 2 c_0_0_0_4_5x0
      (any_drop_split _ _ 2 4 c_0_0_0_4_5x1
      (any_drop_split _ _ 6 2 c_0_0_0_4_5x2
      (any_drop_split _ _ 8 6 c_0_0_0_4_5x3
      (any_drop_split _ _ 14 4 c_0_0_0_4_5x4
      (any_drop_split _ _ 18 6 c_0_0_0_4_5x5
      (any_drop_split _ _ 24 5 c_0_0_0_4_5x6
      (any_drop_split _ _ 29 5 c_0_0_0_4_5x7
      (any_drop_split _ _ 34 2 c_0_0_0_4_5x8
      (any_drop_split _ _ 36 2 c_0_0_0_4_5x9
      (any_drop_split _ _ 38 1 (heavy_step (specP 2 5) [0, 0, 0, 4, 5] 38 5 n_0_0_0_4_5_38)
      (any_drop_split _ _ 39 2 c_0_0_0_4_5x11
      (c_0_0_0_4_5x12)))))))))))))

end Zeros2

end PlaneGram

end Conway99
