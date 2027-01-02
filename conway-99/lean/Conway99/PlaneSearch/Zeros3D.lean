module

public import Conway99.PlaneSearch.Zeros3B

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros3

open GramSearch

theorem c_0_0_0_0_0_4_16x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4, 16])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_16x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4, 16])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_16x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4, 16])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_16 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4, 16]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 4, 16] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_4_16x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_0_4_16x1
      (c_0_0_0_0_0_4_16x2)))

theorem c_0_0_0_0_0_4_8x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4, 8])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4, 8])).drop 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_8 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4, 8]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 4, 8] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_4_8x0
      (c_0_0_0_0_0_4_8x1))

theorem c_0_0_0_0_1_2_14x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2, 14])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2_14x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2, 14])).drop 11).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2_14x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2, 14])).drop 22).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_2_14 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2, 14]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 2, 14] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_1_2_14x0
      (any_drop_split _ _ 11 11 c_0_0_0_0_1_2_14x1
      (c_0_0_0_0_1_2_14x2)))

theorem c_0_0_0_0_2_12_0x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12, 0])).drop 0).take 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12_0x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12, 0])).drop 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_12_0 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12, 0]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 12, 0] 3
    (any_drop_split _ _ 0 14 c_0_0_0_0_2_12_0x0
      (c_0_0_0_0_2_12_0x1))

theorem c_0_0_0_0_2_12_56x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12, 56])).drop 0).take 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12_56x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12, 56])).drop 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_12_56 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12, 56]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 12, 56] 3
    (any_drop_split _ _ 0 14 c_0_0_0_0_2_12_56x0
      (c_0_0_0_0_2_12_56x1))

theorem c_0_0_0_0_2_15_63x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15, 63])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15_63x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15, 63])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15_63x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15, 63])).drop 25).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15_63x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15, 63])).drop 38).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_15_63 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15, 63]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 15, 63] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_2_15_63x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_2_15_63x1
      (any_drop_split _ _ 25 13 c_0_0_0_0_2_15_63x2
      (c_0_0_0_0_2_15_63x3))))

theorem c_0_0_0_0_2_9_40x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9, 40])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9_40x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9, 40])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_9_40 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9, 40]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 9, 40] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_2_9_40x0
      (c_0_0_0_0_2_9_40x1))

theorem c_0_0_0_0_3_13_31x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13, 31])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13_31x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13, 31])).drop 11).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13_31x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13, 31])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_13_31 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13, 31]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 13, 31] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_3_13_31x0
      (any_drop_split _ _ 11 12 c_0_0_0_0_3_13_31x1
      (c_0_0_0_0_3_13_31x2)))

theorem c_0_0_0_0_4_0_1x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0, 1])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0_1x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0, 1])).drop 11).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0_1x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0, 1])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_4_0_1 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0, 1]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 0, 1] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_4_0_1x0
      (any_drop_split _ _ 11 12 c_0_0_0_0_4_0_1x1
      (c_0_0_0_0_4_0_1x2)))

theorem c_0_0_0_0_4_0_30x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0, 30])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0_30x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0, 30])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0_30x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0, 30])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_4_0_30 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0, 30]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 0, 30] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_4_0_30x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_4_0_30x1
      (c_0_0_0_0_4_0_30x2)))

theorem c_0_0_0_0_0_4x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 6).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 7).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 9).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 17).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 18).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 21).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 23).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 26).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 29).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 31).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4x17 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4])).drop 33).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 4]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_4x1
      (any_drop_split _ _ 4 2 c_0_0_0_0_0_4x2
      (any_drop_split _ _ 6 1 c_0_0_0_0_0_4x3
      (any_drop_split _ _ 7 1 c_0_0_0_0_0_4x4
      (any_drop_split _ _ 8 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 4] 8 4 n_0_0_0_0_0_4_8)
      (any_drop_split _ _ 9 4 c_0_0_0_0_0_4x6
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_4x7
      (any_drop_split _ _ 16 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 4] 16 4 n_0_0_0_0_0_4_16)
      (any_drop_split _ _ 17 1 c_0_0_0_0_0_4x9
      (any_drop_split _ _ 18 1 c_0_0_0_0_0_4x10
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_4x11
      (any_drop_split _ _ 21 2 c_0_0_0_0_0_4x12
      (any_drop_split _ _ 23 3 c_0_0_0_0_0_4x13
      (any_drop_split _ _ 26 3 c_0_0_0_0_0_4x14
      (any_drop_split _ _ 29 2 c_0_0_0_0_0_4x15
      (any_drop_split _ _ 31 2 c_0_0_0_0_0_4x16
      (c_0_0_0_0_0_4x17))))))))))))))))))

theorem c_0_0_0_0_0_6x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 0).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 7).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 19).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 24).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 31).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 37).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 42).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 50).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 57).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 62).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 69).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 75).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 81).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 85).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_6x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_6 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 6]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 6] 4
    (any_drop_split _ _ 0 7 c_0_0_0_0_0_6x0
      (any_drop_split _ _ 7 7 c_0_0_0_0_0_6x1
      (any_drop_split _ _ 14 5 c_0_0_0_0_0_6x2
      (any_drop_split _ _ 19 5 c_0_0_0_0_0_6x3
      (any_drop_split _ _ 24 7 c_0_0_0_0_0_6x4
      (any_drop_split _ _ 31 6 c_0_0_0_0_0_6x5
      (any_drop_split _ _ 37 5 c_0_0_0_0_0_6x6
      (any_drop_split _ _ 42 8 c_0_0_0_0_0_6x7
      (any_drop_split _ _ 50 7 c_0_0_0_0_0_6x8
      (any_drop_split _ _ 57 5 c_0_0_0_0_0_6x9
      (any_drop_split _ _ 62 7 c_0_0_0_0_0_6x10
      (any_drop_split _ _ 69 6 c_0_0_0_0_0_6x11
      (any_drop_split _ _ 75 6 c_0_0_0_0_0_6x12
      (any_drop_split _ _ 81 4 c_0_0_0_0_0_6x13
      (any_drop_split _ _ 85 5 c_0_0_0_0_0_6x14
      (c_0_0_0_0_0_6x15))))))))))))))))

theorem c_0_0_0_0_1_11x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 0).take 10).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 10).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 16).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 21).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 27).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 36).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 39).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 45).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 53).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 60).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 64).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 71).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 78).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 83).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_11x14 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11])).drop 88).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_11 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 11]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 11] 4
    (any_drop_split _ _ 0 10 c_0_0_0_0_1_11x0
      (any_drop_split _ _ 10 6 c_0_0_0_0_1_11x1
      (any_drop_split _ _ 16 5 c_0_0_0_0_1_11x2
      (any_drop_split _ _ 21 6 c_0_0_0_0_1_11x3
      (any_drop_split _ _ 27 9 c_0_0_0_0_1_11x4
      (any_drop_split _ _ 36 3 c_0_0_0_0_1_11x5
      (any_drop_split _ _ 39 6 c_0_0_0_0_1_11x6
      (any_drop_split _ _ 45 8 c_0_0_0_0_1_11x7
      (any_drop_split _ _ 53 7 c_0_0_0_0_1_11x8
      (any_drop_split _ _ 60 4 c_0_0_0_0_1_11x9
      (any_drop_split _ _ 64 7 c_0_0_0_0_1_11x10
      (any_drop_split _ _ 71 7 c_0_0_0_0_1_11x11
      (any_drop_split _ _ 78 5 c_0_0_0_0_1_11x12
      (any_drop_split _ _ 83 5 c_0_0_0_0_1_11x13
      (c_0_0_0_0_1_11x14)))))))))))))))

theorem c_0_0_0_0_1_2x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 2).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 5).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 11).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 15).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 21).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 30).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 38).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 42).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 45).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 48).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 54).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 56).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 59).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 64).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 66).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 71).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 73).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 78).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 80).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 82).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 85).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 88).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_2x26 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_2 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 2]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 2] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_1_2x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_1_2x1
      (any_drop_split _ _ 5 6 c_0_0_0_0_1_2x2
      (any_drop_split _ _ 11 3 c_0_0_0_0_1_2x3
      (any_drop_split _ _ 14 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 2] 14 4 n_0_0_0_0_1_2_14)
      (any_drop_split _ _ 15 6 c_0_0_0_0_1_2x5
      (any_drop_split _ _ 21 5 c_0_0_0_0_1_2x6
      (any_drop_split _ _ 26 4 c_0_0_0_0_1_2x7
      (any_drop_split _ _ 30 4 c_0_0_0_0_1_2x8
      (any_drop_split _ _ 34 4 c_0_0_0_0_1_2x9
      (any_drop_split _ _ 38 4 c_0_0_0_0_1_2x10
      (any_drop_split _ _ 42 3 c_0_0_0_0_1_2x11
      (any_drop_split _ _ 45 3 c_0_0_0_0_1_2x12
      (any_drop_split _ _ 48 6 c_0_0_0_0_1_2x13
      (any_drop_split _ _ 54 2 c_0_0_0_0_1_2x14
      (any_drop_split _ _ 56 3 c_0_0_0_0_1_2x15
      (any_drop_split _ _ 59 5 c_0_0_0_0_1_2x16
      (any_drop_split _ _ 64 2 c_0_0_0_0_1_2x17
      (any_drop_split _ _ 66 5 c_0_0_0_0_1_2x18
      (any_drop_split _ _ 71 2 c_0_0_0_0_1_2x19
      (any_drop_split _ _ 73 5 c_0_0_0_0_1_2x20
      (any_drop_split _ _ 78 2 c_0_0_0_0_1_2x21
      (any_drop_split _ _ 80 2 c_0_0_0_0_1_2x22
      (any_drop_split _ _ 82 3 c_0_0_0_0_1_2x23
      (any_drop_split _ _ 85 3 c_0_0_0_0_1_2x24
      (any_drop_split _ _ 88 2 c_0_0_0_0_1_2x25
      (c_0_0_0_0_1_2x26)))))))))))))))))))))))))))

theorem c_0_0_0_0_2_12x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 1).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 7).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 9).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 11).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 14).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 18).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 21).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 24).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 26).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 32).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 36).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 40).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 43).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 45).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 48).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 49).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 53).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 57).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 62).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 66).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 72).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 77).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 78).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 79).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 81).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x27 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 82).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x28 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12])).drop 83).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_12 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 12]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 12] 4
    (any_drop_split _ _ 0 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 12] 0 4 n_0_0_0_0_2_12_0)
      (any_drop_split _ _ 1 6 c_0_0_0_0_2_12x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_2_12x2
      (any_drop_split _ _ 9 2 c_0_0_0_0_2_12x3
      (any_drop_split _ _ 11 3 c_0_0_0_0_2_12x4
      (any_drop_split _ _ 14 4 c_0_0_0_0_2_12x5
      (any_drop_split _ _ 18 3 c_0_0_0_0_2_12x6
      (any_drop_split _ _ 21 3 c_0_0_0_0_2_12x7
      (any_drop_split _ _ 24 2 c_0_0_0_0_2_12x8
      (any_drop_split _ _ 26 6 c_0_0_0_0_2_12x9
      (any_drop_split _ _ 32 4 c_0_0_0_0_2_12x10
      (any_drop_split _ _ 36 4 c_0_0_0_0_2_12x11
      (any_drop_split _ _ 40 3 c_0_0_0_0_2_12x12
      (any_drop_split _ _ 43 2 c_0_0_0_0_2_12x13
      (any_drop_split _ _ 45 3 c_0_0_0_0_2_12x14
      (any_drop_split _ _ 48 1 c_0_0_0_0_2_12x15
      (any_drop_split _ _ 49 4 c_0_0_0_0_2_12x16
      (any_drop_split _ _ 53 3 c_0_0_0_0_2_12x17
      (any_drop_split _ _ 56 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 12] 56 4 n_0_0_0_0_2_12_56)
      (any_drop_split _ _ 57 5 c_0_0_0_0_2_12x19
      (any_drop_split _ _ 62 4 c_0_0_0_0_2_12x20
      (any_drop_split _ _ 66 6 c_0_0_0_0_2_12x21
      (any_drop_split _ _ 72 5 c_0_0_0_0_2_12x22
      (any_drop_split _ _ 77 1 c_0_0_0_0_2_12x23
      (any_drop_split _ _ 78 1 c_0_0_0_0_2_12x24
      (any_drop_split _ _ 79 2 c_0_0_0_0_2_12x25
      (any_drop_split _ _ 81 1 c_0_0_0_0_2_12x26
      (any_drop_split _ _ 82 1 c_0_0_0_0_2_12x27
      (c_0_0_0_0_2_12x28)))))))))))))))))))))))))))))

theorem c_0_0_0_0_2_15x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 5).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 12).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 16).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 20).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 23).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 28).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 31).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 35).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 39).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 46).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 51).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 55).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 59).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 64).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_15x16 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15])).drop 69).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_15 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 15]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 15] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_2_15x0
      (any_drop_split _ _ 5 7 c_0_0_0_0_2_15x1
      (any_drop_split _ _ 12 4 c_0_0_0_0_2_15x2
      (any_drop_split _ _ 16 4 c_0_0_0_0_2_15x3
      (any_drop_split _ _ 20 3 c_0_0_0_0_2_15x4
      (any_drop_split _ _ 23 5 c_0_0_0_0_2_15x5
      (any_drop_split _ _ 28 3 c_0_0_0_0_2_15x6
      (any_drop_split _ _ 31 4 c_0_0_0_0_2_15x7
      (any_drop_split _ _ 35 4 c_0_0_0_0_2_15x8
      (any_drop_split _ _ 39 7 c_0_0_0_0_2_15x9
      (any_drop_split _ _ 46 5 c_0_0_0_0_2_15x10
      (any_drop_split _ _ 51 4 c_0_0_0_0_2_15x11
      (any_drop_split _ _ 55 4 c_0_0_0_0_2_15x12
      (any_drop_split _ _ 59 4 c_0_0_0_0_2_15x13
      (any_drop_split _ _ 63 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 15] 63 4 n_0_0_0_0_2_15_63)
      (any_drop_split _ _ 64 5 c_0_0_0_0_2_15x15
      (c_0_0_0_0_2_15x16)))))))))))))))))

theorem c_0_0_0_0_2_2x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 4).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 7).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 9).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 11).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 14).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 20).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 22).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 26).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 32).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 35).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 40).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 43).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 46).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 49).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 52).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 56).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 60).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 63).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 65).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 70).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 74).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 78).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 83).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 87).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_2x25 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_2 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 2]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 2] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_2_2x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_2_2x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_2_2x2
      (any_drop_split _ _ 9 2 c_0_0_0_0_2_2x3
      (any_drop_split _ _ 11 3 c_0_0_0_0_2_2x4
      (any_drop_split _ _ 14 6 c_0_0_0_0_2_2x5
      (any_drop_split _ _ 20 2 c_0_0_0_0_2_2x6
      (any_drop_split _ _ 22 4 c_0_0_0_0_2_2x7
      (any_drop_split _ _ 26 6 c_0_0_0_0_2_2x8
      (any_drop_split _ _ 32 3 c_0_0_0_0_2_2x9
      (any_drop_split _ _ 35 5 c_0_0_0_0_2_2x10
      (any_drop_split _ _ 40 3 c_0_0_0_0_2_2x11
      (any_drop_split _ _ 43 3 c_0_0_0_0_2_2x12
      (any_drop_split _ _ 46 3 c_0_0_0_0_2_2x13
      (any_drop_split _ _ 49 3 c_0_0_0_0_2_2x14
      (any_drop_split _ _ 52 4 c_0_0_0_0_2_2x15
      (any_drop_split _ _ 56 4 c_0_0_0_0_2_2x16
      (any_drop_split _ _ 60 3 c_0_0_0_0_2_2x17
      (any_drop_split _ _ 63 2 c_0_0_0_0_2_2x18
      (any_drop_split _ _ 65 5 c_0_0_0_0_2_2x19
      (any_drop_split _ _ 70 4 c_0_0_0_0_2_2x20
      (any_drop_split _ _ 74 4 c_0_0_0_0_2_2x21
      (any_drop_split _ _ 78 5 c_0_0_0_0_2_2x22
      (any_drop_split _ _ 83 4 c_0_0_0_0_2_2x23
      (any_drop_split _ _ 87 3 c_0_0_0_0_2_2x24
      (c_0_0_0_0_2_2x25))))))))))))))))))))))))))

theorem c_0_0_0_0_2_9x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 2).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 5).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 7).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 9).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 12).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 16).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 18).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 21).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 24).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 26).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 28).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 32).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 35).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_9x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_9 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 9]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 9] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_2_9x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_2_9x1
      (any_drop_split _ _ 5 2 c_0_0_0_0_2_9x2
      (any_drop_split _ _ 7 2 c_0_0_0_0_2_9x3
      (any_drop_split _ _ 9 3 c_0_0_0_0_2_9x4
      (any_drop_split _ _ 12 4 c_0_0_0_0_2_9x5
      (any_drop_split _ _ 16 2 c_0_0_0_0_2_9x6
      (any_drop_split _ _ 18 3 c_0_0_0_0_2_9x7
      (any_drop_split _ _ 21 3 c_0_0_0_0_2_9x8
      (any_drop_split _ _ 24 2 c_0_0_0_0_2_9x9
      (any_drop_split _ _ 26 2 c_0_0_0_0_2_9x10
      (any_drop_split _ _ 28 4 c_0_0_0_0_2_9x11
      (any_drop_split _ _ 32 3 c_0_0_0_0_2_9x12
      (any_drop_split _ _ 35 5 c_0_0_0_0_2_9x13
      (any_drop_split _ _ 40 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 9] 40 4 n_0_0_0_0_2_9_40)
      (c_0_0_0_0_2_9x15))))))))))))))))

theorem c_0_0_0_0_3_13x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 3).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 7).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 11).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 15).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 19).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 23).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 28).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 32).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 37).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 40).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 44).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_13x13 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13])).drop 49).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_13 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 13]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 13] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_3_13x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_3_13x1
      (any_drop_split _ _ 7 4 c_0_0_0_0_3_13x2
      (any_drop_split _ _ 11 4 c_0_0_0_0_3_13x3
      (any_drop_split _ _ 15 4 c_0_0_0_0_3_13x4
      (any_drop_split _ _ 19 4 c_0_0_0_0_3_13x5
      (any_drop_split _ _ 23 5 c_0_0_0_0_3_13x6
      (any_drop_split _ _ 28 3 c_0_0_0_0_3_13x7
      (any_drop_split _ _ 31 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 13] 31 4 n_0_0_0_0_3_13_31)
      (any_drop_split _ _ 32 5 c_0_0_0_0_3_13x9
      (any_drop_split _ _ 37 3 c_0_0_0_0_3_13x10
      (any_drop_split _ _ 40 4 c_0_0_0_0_3_13x11
      (any_drop_split _ _ 44 5 c_0_0_0_0_3_13x12
      (c_0_0_0_0_3_13x13))))))))))))))

theorem c_0_0_0_0_3_14x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 14])).drop 0).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_14x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 14])).drop 8).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_14x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 14])).drop 14).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_14x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 14])).drop 20).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_14x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 14])).drop 25).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_14x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 14])).drop 33).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_14x6 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 14])).drop 42).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_14 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 14]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 14] 4
    (any_drop_split _ _ 0 8 c_0_0_0_0_3_14x0
      (any_drop_split _ _ 8 6 c_0_0_0_0_3_14x1
      (any_drop_split _ _ 14 6 c_0_0_0_0_3_14x2
      (any_drop_split _ _ 20 5 c_0_0_0_0_3_14x3
      (any_drop_split _ _ 25 8 c_0_0_0_0_3_14x4
      (any_drop_split _ _ 33 9 c_0_0_0_0_3_14x5
      (c_0_0_0_0_3_14x6)))))))

theorem c_0_0_0_0_4_0x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 0).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 4).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 5).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 7).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 9).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 11).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 16).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 18).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 20).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 21).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 23).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 25).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 27).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 29).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_0x18 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0])).drop 31).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_0 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 0]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 0] 4
    (any_drop_split _ _ 0 1 c_0_0_0_0_4_0x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 4, 0] 1 4 n_0_0_0_0_4_0_1)
      (any_drop_split _ _ 2 2 c_0_0_0_0_4_0x2
      (any_drop_split _ _ 4 1 c_0_0_0_0_4_0x3
      (any_drop_split _ _ 5 2 c_0_0_0_0_4_0x4
      (any_drop_split _ _ 7 2 c_0_0_0_0_4_0x5
      (any_drop_split _ _ 9 2 c_0_0_0_0_4_0x6
      (any_drop_split _ _ 11 2 c_0_0_0_0_4_0x7
      (any_drop_split _ _ 13 3 c_0_0_0_0_4_0x8
      (any_drop_split _ _ 16 2 c_0_0_0_0_4_0x9
      (any_drop_split _ _ 18 2 c_0_0_0_0_4_0x10
      (any_drop_split _ _ 20 1 c_0_0_0_0_4_0x11
      (any_drop_split _ _ 21 2 c_0_0_0_0_4_0x12
      (any_drop_split _ _ 23 2 c_0_0_0_0_4_0x13
      (any_drop_split _ _ 25 2 c_0_0_0_0_4_0x14
      (any_drop_split _ _ 27 2 c_0_0_0_0_4_0x15
      (any_drop_split _ _ 29 1 c_0_0_0_0_4_0x16
      (any_drop_split _ _ 30 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 4, 0] 30 4 n_0_0_0_0_4_0_30)
      (c_0_0_0_0_4_0x18)))))))))))))))))))

theorem c_0_0_0_0_4_4x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_4x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 2).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_4x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 5).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_4x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 14).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_4x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 20).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_4x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 23).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_4x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 26).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_4x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 35).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_4x8 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4])).drop 40).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_4 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 4]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_4_4x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_4_4x1
      (any_drop_split _ _ 5 9 c_0_0_0_0_4_4x2
      (any_drop_split _ _ 14 6 c_0_0_0_0_4_4x3
      (any_drop_split _ _ 20 3 c_0_0_0_0_4_4x4
      (any_drop_split _ _ 23 3 c_0_0_0_0_4_4x5
      (any_drop_split _ _ 26 9 c_0_0_0_0_4_4x6
      (any_drop_split _ _ 35 5 c_0_0_0_0_4_4x7
      (c_0_0_0_0_4_4x8)))))))))

end Zeros3

end PlaneGram

end Conway99
