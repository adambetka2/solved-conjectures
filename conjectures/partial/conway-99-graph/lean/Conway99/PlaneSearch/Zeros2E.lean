module

public import Conway99.PlaneSearch.Zeros2C

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros2

open GramSearch

theorem c_0_0_0_2_12_0_0x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0, 0])).drop 0).take 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_2_12_0_0x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0, 0])).drop 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_2_12_0_0 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 12, 0, 0] 3
    (any_drop_split _ _ 0 18 c_0_0_0_2_12_0_0x0
      (c_0_0_0_2_12_0_0x1))

theorem c_0_0_0_2_12_0_17x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0, 17])).drop 0).take 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_2_12_0_17x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0, 17])).drop 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_2_12_0_17 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0, 17]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 12, 0, 17] 3
    (any_drop_split _ _ 0 21 c_0_0_0_2_12_0_17x0
      (c_0_0_0_2_12_0_17x1))

theorem c_0_0_0_2_12_56_0x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 56, 0])).drop 0).take 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_2_12_56_0x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 56, 0])).drop 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_2_12_56_0 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 56, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 12, 56, 0] 3
    (any_drop_split _ _ 0 21 c_0_0_0_2_12_56_0x0
      (c_0_0_0_2_12_56_0x1))

theorem c_0_0_0_0_13_30x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 13, 30])).drop 0).take 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_13_30x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 13, 30])).drop 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_13_30 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 13, 30]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 13, 30] 4
    (any_drop_split _ _ 0 23 c_0_0_0_0_13_30x0
      (c_0_0_0_0_13_30x1))

theorem c_0_0_0_1_10_48x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 10, 48])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_10_48x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 10, 48])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_10_48 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 10, 48]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 10, 48] 4
    (any_drop_split _ _ 0 21 c_0_0_0_1_10_48x0
      (c_0_0_0_1_10_48x1))

theorem c_0_0_0_1_13_15x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 13, 15])).drop 0).take 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_13_15x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 13, 15])).drop 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_13_15 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 13, 15]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 13, 15] 4
    (any_drop_split _ _ 0 23 c_0_0_0_1_13_15x0
      (c_0_0_0_1_13_15x1))

theorem c_0_0_0_1_21_41x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 21, 41])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_21_41x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 21, 41])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_21_41 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 21, 41]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 21, 41] 4
    (any_drop_split _ _ 0 12 c_0_0_0_1_21_41x0
      (c_0_0_0_1_21_41x1))

theorem c_0_0_0_1_3_45x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 3, 45])).drop 0).take 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_3_45x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 3, 45])).drop 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_3_45 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 3, 45]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 3, 45] 4
    (any_drop_split _ _ 0 23 c_0_0_0_1_3_45x0
      (c_0_0_0_1_3_45x1))

theorem c_0_0_0_1_4_35x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 4, 35])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_4_35x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 4, 35])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_4_35 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 4, 35]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 4, 35] 4
    (any_drop_split _ _ 0 12 c_0_0_0_1_4_35x0
      (c_0_0_0_1_4_35x1))

theorem c_0_0_0_2_12_0x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0])).drop 1).take 14).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_12_0x2 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0])).drop 15).take 2).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_12_0x4 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_12_0 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 12, 0] 4
    (any_drop_split _ _ 0 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 12, 0] 0 4 n_0_0_0_2_12_0_0)
      (any_drop_split _ _ 1 14 c_0_0_0_2_12_0x1
      (any_drop_split _ _ 15 2 c_0_0_0_2_12_0x2
      (any_drop_split _ _ 17 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 12, 0] 17 4 n_0_0_0_2_12_0_17)
      (c_0_0_0_2_12_0x4)))))

theorem c_0_0_0_2_12_56x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 56])).drop 1).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_12_56x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 56])).drop 22).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_12_56 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 12, 56]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 12, 56] 4
    (any_drop_split _ _ 0 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 12, 56] 0 4 n_0_0_0_2_12_56_0)
      (any_drop_split _ _ 1 21 c_0_0_0_2_12_56x1
      (c_0_0_0_2_12_56x2)))

theorem c_0_0_0_2_14_8x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 14, 8])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_14_8x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 14, 8])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_14_8 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 14, 8]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 14, 8] 4
    (any_drop_split _ _ 0 21 c_0_0_0_2_14_8x0
      (c_0_0_0_2_14_8x1))

theorem c_0_0_0_3_7_50x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 7, 50])).drop 0).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_7_50x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 7, 50])).drop 17).take 10).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_7_50x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 7, 50])).drop 27).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_7_50 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 7, 50]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 7, 50] 4
    (any_drop_split _ _ 0 17 c_0_0_0_3_7_50x0
      (any_drop_split _ _ 17 10 c_0_0_0_3_7_50x1
      (c_0_0_0_3_7_50x2)))

theorem c_0_0_0_0_13x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 0).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 6).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 14).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 22).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 31).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 38).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 45).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 51).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 54).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 57).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 62).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_13x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13])).drop 68).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_13 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 13]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 13] 5
    (any_drop_split _ _ 0 6 c_0_0_0_0_13x0
      (any_drop_split _ _ 6 8 c_0_0_0_0_13x1
      (any_drop_split _ _ 14 8 c_0_0_0_0_13x2
      (any_drop_split _ _ 22 8 c_0_0_0_0_13x3
      (any_drop_split _ _ 30 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 13] 30 5 n_0_0_0_0_13_30)
      (any_drop_split _ _ 31 7 c_0_0_0_0_13x5
      (any_drop_split _ _ 38 7 c_0_0_0_0_13x6
      (any_drop_split _ _ 45 6 c_0_0_0_0_13x7
      (any_drop_split _ _ 51 3 c_0_0_0_0_13x8
      (any_drop_split _ _ 54 3 c_0_0_0_0_13x9
      (any_drop_split _ _ 57 5 c_0_0_0_0_13x10
      (any_drop_split _ _ 62 6 c_0_0_0_0_13x11
      (c_0_0_0_0_13x12)))))))))))))

theorem c_0_0_0_1_0x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 7).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 11).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 13).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 19).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 21).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 27).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 33).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 40).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 44).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 46).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 49).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 57).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 63).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 67).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 73).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 79).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 83).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 84).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_0x20 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0])).drop 88).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_0 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_0_1_0x0
      (any_drop_split _ _ 4 3 c_0_0_0_1_0x1
      (any_drop_split _ _ 7 4 c_0_0_0_1_0x2
      (any_drop_split _ _ 11 2 c_0_0_0_1_0x3
      (any_drop_split _ _ 13 6 c_0_0_0_1_0x4
      (any_drop_split _ _ 19 2 c_0_0_0_1_0x5
      (any_drop_split _ _ 21 6 c_0_0_0_1_0x6
      (any_drop_split _ _ 27 6 c_0_0_0_1_0x7
      (any_drop_split _ _ 33 7 c_0_0_0_1_0x8
      (any_drop_split _ _ 40 4 c_0_0_0_1_0x9
      (any_drop_split _ _ 44 2 c_0_0_0_1_0x10
      (any_drop_split _ _ 46 3 c_0_0_0_1_0x11
      (any_drop_split _ _ 49 8 c_0_0_0_1_0x12
      (any_drop_split _ _ 57 6 c_0_0_0_1_0x13
      (any_drop_split _ _ 63 4 c_0_0_0_1_0x14
      (any_drop_split _ _ 67 6 c_0_0_0_1_0x15
      (any_drop_split _ _ 73 6 c_0_0_0_1_0x16
      (any_drop_split _ _ 79 4 c_0_0_0_1_0x17
      (any_drop_split _ _ 83 1 c_0_0_0_1_0x18
      (any_drop_split _ _ 84 4 c_0_0_0_1_0x19
      (c_0_0_0_1_0x20)))))))))))))))))))))

theorem c_0_0_0_1_10x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 2).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 5).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 13).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 19).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 23).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 30).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 37).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 42).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 49).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 54).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 56).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 60).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 64).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 65).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 69).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 73).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 79).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 84).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 87).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_10x21 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10])).drop 89).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_10 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 10]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 10] 5
    (any_drop_split _ _ 0 2 c_0_0_0_1_10x0
      (any_drop_split _ _ 2 3 c_0_0_0_1_10x1
      (any_drop_split _ _ 5 8 c_0_0_0_1_10x2
      (any_drop_split _ _ 13 6 c_0_0_0_1_10x3
      (any_drop_split _ _ 19 4 c_0_0_0_1_10x4
      (any_drop_split _ _ 23 7 c_0_0_0_1_10x5
      (any_drop_split _ _ 30 7 c_0_0_0_1_10x6
      (any_drop_split _ _ 37 5 c_0_0_0_1_10x7
      (any_drop_split _ _ 42 6 c_0_0_0_1_10x8
      (any_drop_split _ _ 48 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 10] 48 5 n_0_0_0_1_10_48)
      (any_drop_split _ _ 49 5 c_0_0_0_1_10x10
      (any_drop_split _ _ 54 2 c_0_0_0_1_10x11
      (any_drop_split _ _ 56 4 c_0_0_0_1_10x12
      (any_drop_split _ _ 60 4 c_0_0_0_1_10x13
      (any_drop_split _ _ 64 1 c_0_0_0_1_10x14
      (any_drop_split _ _ 65 4 c_0_0_0_1_10x15
      (any_drop_split _ _ 69 4 c_0_0_0_1_10x16
      (any_drop_split _ _ 73 6 c_0_0_0_1_10x17
      (any_drop_split _ _ 79 5 c_0_0_0_1_10x18
      (any_drop_split _ _ 84 3 c_0_0_0_1_10x19
      (any_drop_split _ _ 87 2 c_0_0_0_1_10x20
      (c_0_0_0_1_10x21))))))))))))))))))))))

theorem c_0_0_0_1_13x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 8).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 16).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 24).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 30).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 36).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 42).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 50).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 54).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 62).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_13x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13])).drop 66).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_13 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 13]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 13] 5
    (any_drop_split _ _ 0 8 c_0_0_0_1_13x0
      (any_drop_split _ _ 8 7 c_0_0_0_1_13x1
      (any_drop_split _ _ 15 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 13] 15 5 n_0_0_0_1_13_15)
      (any_drop_split _ _ 16 8 c_0_0_0_1_13x3
      (any_drop_split _ _ 24 6 c_0_0_0_1_13x4
      (any_drop_split _ _ 30 6 c_0_0_0_1_13x5
      (any_drop_split _ _ 36 6 c_0_0_0_1_13x6
      (any_drop_split _ _ 42 8 c_0_0_0_1_13x7
      (any_drop_split _ _ 50 4 c_0_0_0_1_13x8
      (any_drop_split _ _ 54 8 c_0_0_0_1_13x9
      (any_drop_split _ _ 62 4 c_0_0_0_1_13x10
      (c_0_0_0_1_13x11))))))))))))

theorem c_0_0_0_1_21x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 0).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 3).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 7).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 8).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 12).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 17).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 20).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 25).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 30).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 32).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 37).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_21x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 39).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_1_21 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21])).drop 42).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_21 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 21]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 21] 5
    (any_drop_split _ _ 0 3 c_0_0_0_1_21x0
      (any_drop_split _ _ 3 4 c_0_0_0_1_21x1
      (any_drop_split _ _ 7 1 c_0_0_0_1_21x2
      (any_drop_split _ _ 8 4 c_0_0_0_1_21x3
      (any_drop_split _ _ 12 5 c_0_0_0_1_21x4
      (any_drop_split _ _ 17 3 c_0_0_0_1_21x5
      (any_drop_split _ _ 20 5 c_0_0_0_1_21x6
      (any_drop_split _ _ 25 5 c_0_0_0_1_21x7
      (any_drop_split _ _ 30 2 c_0_0_0_1_21x8
      (any_drop_split _ _ 32 5 c_0_0_0_1_21x9
      (any_drop_split _ _ 37 2 c_0_0_0_1_21x10
      (any_drop_split _ _ 39 2 c_0_0_0_1_21x11
      (any_drop_split _ _ 41 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 21] 41 5 n_0_0_0_1_21_41)
      (t_0_0_0_1_21))))))))))))))

theorem c_0_0_0_1_3x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 8).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 14).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 22).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 29).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 35).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 43).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 46).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 52).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 58).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_3x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3])).drop 64).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_3 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 3]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 3] 5
    (any_drop_split _ _ 0 8 c_0_0_0_1_3x0
      (any_drop_split _ _ 8 6 c_0_0_0_1_3x1
      (any_drop_split _ _ 14 8 c_0_0_0_1_3x2
      (any_drop_split _ _ 22 7 c_0_0_0_1_3x3
      (any_drop_split _ _ 29 6 c_0_0_0_1_3x4
      (any_drop_split _ _ 35 8 c_0_0_0_1_3x5
      (any_drop_split _ _ 43 2 c_0_0_0_1_3x6
      (any_drop_split _ _ 45 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 3] 45 5 n_0_0_0_1_3_45)
      (any_drop_split _ _ 46 6 c_0_0_0_1_3x8
      (any_drop_split _ _ 52 6 c_0_0_0_1_3x9
      (any_drop_split _ _ 58 6 c_0_0_0_1_3x10
      (c_0_0_0_1_3x11))))))))))))

theorem c_0_0_0_1_4x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 2).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 6).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 9).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 13).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 17).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 20).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 24).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 25).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 27).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 32).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_4x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4])).drop 36).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_4 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_0_1_4x0
      (any_drop_split _ _ 2 4 c_0_0_0_1_4x1
      (any_drop_split _ _ 6 3 c_0_0_0_1_4x2
      (any_drop_split _ _ 9 4 c_0_0_0_1_4x3
      (any_drop_split _ _ 13 4 c_0_0_0_1_4x4
      (any_drop_split _ _ 17 3 c_0_0_0_1_4x5
      (any_drop_split _ _ 20 4 c_0_0_0_1_4x6
      (any_drop_split _ _ 24 1 c_0_0_0_1_4x7
      (any_drop_split _ _ 25 2 c_0_0_0_1_4x8
      (any_drop_split _ _ 27 5 c_0_0_0_1_4x9
      (any_drop_split _ _ 32 3 c_0_0_0_1_4x10
      (any_drop_split _ _ 35 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 4] 35 5 n_0_0_0_1_4_35)
      (c_0_0_0_1_4x12)))))))))))))

theorem c_0_0_0_2_12x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 1).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 7).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 9).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 12).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 20).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 24).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 26).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 32).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 36).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 40).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 43).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 45).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 48).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 51).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 57).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 62).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 67).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 76).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 79).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 81).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x22 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12])).drop 83).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_12 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 12]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 12] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 12] 0 5 n_0_0_0_2_12_0)
      (any_drop_split _ _ 1 6 c_0_0_0_2_12x1
      (any_drop_split _ _ 7 2 c_0_0_0_2_12x2
      (any_drop_split _ _ 9 3 c_0_0_0_2_12x3
      (any_drop_split _ _ 12 8 c_0_0_0_2_12x4
      (any_drop_split _ _ 20 4 c_0_0_0_2_12x5
      (any_drop_split _ _ 24 2 c_0_0_0_2_12x6
      (any_drop_split _ _ 26 6 c_0_0_0_2_12x7
      (any_drop_split _ _ 32 4 c_0_0_0_2_12x8
      (any_drop_split _ _ 36 4 c_0_0_0_2_12x9
      (any_drop_split _ _ 40 3 c_0_0_0_2_12x10
      (any_drop_split _ _ 43 2 c_0_0_0_2_12x11
      (any_drop_split _ _ 45 3 c_0_0_0_2_12x12
      (any_drop_split _ _ 48 3 c_0_0_0_2_12x13
      (any_drop_split _ _ 51 5 c_0_0_0_2_12x14
      (any_drop_split _ _ 56 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 12] 56 5 n_0_0_0_2_12_56)
      (any_drop_split _ _ 57 5 c_0_0_0_2_12x16
      (any_drop_split _ _ 62 5 c_0_0_0_2_12x17
      (any_drop_split _ _ 67 9 c_0_0_0_2_12x18
      (any_drop_split _ _ 76 3 c_0_0_0_2_12x19
      (any_drop_split _ _ 79 2 c_0_0_0_2_12x20
      (any_drop_split _ _ 81 2 c_0_0_0_2_12x21
      (c_0_0_0_2_12x22)))))))))))))))))))))))

theorem c_0_0_0_2_14x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 0).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 1).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 2).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 7).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 9).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 14).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 16).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 17).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 19).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 22).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 24).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 28).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_14x14 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14])).drop 33).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_14 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 14]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 14] 5
    (any_drop_split _ _ 0 1 c_0_0_0_2_14x0
      (any_drop_split _ _ 1 1 c_0_0_0_2_14x1
      (any_drop_split _ _ 2 2 c_0_0_0_2_14x2
      (any_drop_split _ _ 4 3 c_0_0_0_2_14x3
      (any_drop_split _ _ 7 1 c_0_0_0_2_14x4
      (any_drop_split _ _ 8 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 14] 8 5 n_0_0_0_2_14_8)
      (any_drop_split _ _ 9 5 c_0_0_0_2_14x6
      (any_drop_split _ _ 14 2 c_0_0_0_2_14x7
      (any_drop_split _ _ 16 1 c_0_0_0_2_14x8
      (any_drop_split _ _ 17 2 c_0_0_0_2_14x9
      (any_drop_split _ _ 19 3 c_0_0_0_2_14x10
      (any_drop_split _ _ 22 2 c_0_0_0_2_14x11
      (any_drop_split _ _ 24 4 c_0_0_0_2_14x12
      (any_drop_split _ _ 28 5 c_0_0_0_2_14x13
      (c_0_0_0_2_14x14)))))))))))))))

theorem c_0_0_0_2_18x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18])).drop 0).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_18x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18])).drop 7).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_18x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18])).drop 13).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_18x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18])).drop 17).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_18x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18])).drop 24).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_18x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18])).drop 32).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_18x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18])).drop 37).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_18x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18])).drop 42).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_18 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 18]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 18] 5
    (any_drop_split _ _ 0 7 c_0_0_0_2_18x0
      (any_drop_split _ _ 7 6 c_0_0_0_2_18x1
      (any_drop_split _ _ 13 4 c_0_0_0_2_18x2
      (any_drop_split _ _ 17 7 c_0_0_0_2_18x3
      (any_drop_split _ _ 24 8 c_0_0_0_2_18x4
      (any_drop_split _ _ 32 5 c_0_0_0_2_18x5
      (any_drop_split _ _ 37 5 c_0_0_0_2_18x6
      (c_0_0_0_2_18x7))))))))

theorem c_0_0_0_3_7x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 0).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 6).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 15).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 20).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 21).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 27).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 35).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 42).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 48).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_7x10 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7])).drop 51).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_7 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 7]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 7] 5
    (any_drop_split _ _ 0 6 c_0_0_0_3_7x0
      (any_drop_split _ _ 6 9 c_0_0_0_3_7x1
      (any_drop_split _ _ 15 5 c_0_0_0_3_7x2
      (any_drop_split _ _ 20 1 c_0_0_0_3_7x3
      (any_drop_split _ _ 21 6 c_0_0_0_3_7x4
      (any_drop_split _ _ 27 8 c_0_0_0_3_7x5
      (any_drop_split _ _ 35 7 c_0_0_0_3_7x6
      (any_drop_split _ _ 42 6 c_0_0_0_3_7x7
      (any_drop_split _ _ 48 2 c_0_0_0_3_7x8
      (any_drop_split _ _ 50 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 7] 50 5 n_0_0_0_3_7_50)
      (c_0_0_0_3_7x10)))))))))))

end Zeros2

end PlaneGram

end Conway99
