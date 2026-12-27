module

public import Conway99.PlaneSearch.Zeros4E

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros4

open GramSearch

theorem c_0_0_0_0_0_0_13_30x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13, 30])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13_30x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13, 30])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13_30x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13, 30])).drop 26).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13_30x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13, 30])).drop 38).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_13_30 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13, 30]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 13, 30] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_13_30x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_0_13_30x1
      (any_drop_split _ _ 26 12 c_0_0_0_0_0_0_13_30x2
      (c_0_0_0_0_0_0_13_30x3))))

theorem c_0_0_0_0_0_0_7_21x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7, 21])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7_21x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7, 21])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_7_21 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7, 21]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 7, 21] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_7_21x0
      (c_0_0_0_0_0_0_7_21x1))

theorem c_0_0_0_0_0_0_8_45x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8, 45])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8_45x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8, 45])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8_45x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8, 45])).drop 26).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8_45x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8, 45])).drop 38).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_8_45 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8, 45]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 8, 45] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_8_45x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_0_8_45x1
      (any_drop_split _ _ 26 12 c_0_0_0_0_0_0_8_45x2
      (c_0_0_0_0_0_0_8_45x3))))

theorem c_0_0_0_0_0_1_21_41x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21, 41])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21_41x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21, 41])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_21_41 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21, 41]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 21, 41] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_1_21_41x0
      (c_0_0_0_0_0_1_21_41x1))

theorem c_0_0_0_0_0_1_2_14x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2, 14])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2_14x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2, 14])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_2_14 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2, 14]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 2, 14] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_1_2_14x0
      (c_0_0_0_0_0_1_2_14x1))

theorem c_0_0_0_0_0_2_16_58x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16, 58])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16_58x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16, 58])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16_58x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16, 58])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_16_58 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16, 58]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 16, 58] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_16_58x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_2_16_58x1
      (c_0_0_0_0_0_2_16_58x2)))

theorem c_0_0_0_0_0_2_7_65x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7, 65])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7_65x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7, 65])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_7_65 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7, 65]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 7, 65] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_7_65x0
      (c_0_0_0_0_0_2_7_65x1))

theorem c_0_0_0_0_0_3_13_31x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13, 31])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13_31x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13, 31])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13_31x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13, 31])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_13_31 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13, 31]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 13, 31] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_13_31x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_13_31x1
      (c_0_0_0_0_0_3_13_31x2)))

theorem c_0_0_0_0_0_4_0_1x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0, 1])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0_1x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0, 1])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_0_1 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0, 1]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 0, 1] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_4_0_1x0
      (c_0_0_0_0_0_4_0_1x1))

theorem c_0_0_0_0_0_4_0_30x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0, 30])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0_30x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0, 30])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_0_30 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0, 30]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 0, 30] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_4_0_30x0
      (c_0_0_0_0_0_4_0_30x1))

theorem c_0_0_0_0_0_0_13x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 5).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 10).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 15).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 21).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 28).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 31).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 36).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 40).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 46).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 50).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 55).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 60).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 63).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_13x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13])).drop 67).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_13 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 13]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 13] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_0_13x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_0_0_13x1
      (any_drop_split _ _ 10 5 c_0_0_0_0_0_0_13x2
      (any_drop_split _ _ 15 6 c_0_0_0_0_0_0_13x3
      (any_drop_split _ _ 21 7 c_0_0_0_0_0_0_13x4
      (any_drop_split _ _ 28 2 c_0_0_0_0_0_0_13x5
      (any_drop_split _ _ 30 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 13] 30 3 n_0_0_0_0_0_0_13_30)
      (any_drop_split _ _ 31 5 c_0_0_0_0_0_0_13x7
      (any_drop_split _ _ 36 4 c_0_0_0_0_0_0_13x8
      (any_drop_split _ _ 40 6 c_0_0_0_0_0_0_13x9
      (any_drop_split _ _ 46 4 c_0_0_0_0_0_0_13x10
      (any_drop_split _ _ 50 5 c_0_0_0_0_0_0_13x11
      (any_drop_split _ _ 55 5 c_0_0_0_0_0_0_13x12
      (any_drop_split _ _ 60 3 c_0_0_0_0_0_0_13x13
      (any_drop_split _ _ 63 4 c_0_0_0_0_0_0_13x14
      (c_0_0_0_0_0_0_13x15))))))))))))))))

theorem c_0_0_0_0_0_0_7x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 7).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 10).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 14).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 17).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 22).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 28).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 33).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 37).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 42).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 46).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 48).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 51).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 53).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 56).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 59).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 65).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 69).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 73).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 77).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 82).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 84).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 87).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_7x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_7 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 7]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 7] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_7x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_0_7x1
      (any_drop_split _ _ 7 3 c_0_0_0_0_0_0_7x2
      (any_drop_split _ _ 10 4 c_0_0_0_0_0_0_7x3
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_0_7x4
      (any_drop_split _ _ 17 4 c_0_0_0_0_0_0_7x5
      (any_drop_split _ _ 21 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 7] 21 3 n_0_0_0_0_0_0_7_21)
      (any_drop_split _ _ 22 6 c_0_0_0_0_0_0_7x7
      (any_drop_split _ _ 28 5 c_0_0_0_0_0_0_7x8
      (any_drop_split _ _ 33 4 c_0_0_0_0_0_0_7x9
      (any_drop_split _ _ 37 5 c_0_0_0_0_0_0_7x10
      (any_drop_split _ _ 42 4 c_0_0_0_0_0_0_7x11
      (any_drop_split _ _ 46 2 c_0_0_0_0_0_0_7x12
      (any_drop_split _ _ 48 3 c_0_0_0_0_0_0_7x13
      (any_drop_split _ _ 51 2 c_0_0_0_0_0_0_7x14
      (any_drop_split _ _ 53 3 c_0_0_0_0_0_0_7x15
      (any_drop_split _ _ 56 3 c_0_0_0_0_0_0_7x16
      (any_drop_split _ _ 59 6 c_0_0_0_0_0_0_7x17
      (any_drop_split _ _ 65 4 c_0_0_0_0_0_0_7x18
      (any_drop_split _ _ 69 4 c_0_0_0_0_0_0_7x19
      (any_drop_split _ _ 73 4 c_0_0_0_0_0_0_7x20
      (any_drop_split _ _ 77 5 c_0_0_0_0_0_0_7x21
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_0_7x22
      (any_drop_split _ _ 84 3 c_0_0_0_0_0_0_7x23
      (any_drop_split _ _ 87 3 c_0_0_0_0_0_0_7x24
      (c_0_0_0_0_0_0_7x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_0_8x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 5).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 10).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 15).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 20).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 26).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 32).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 37).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 43).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 46).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 50).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 53).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 58).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 63).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_8x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8])).drop 67).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_8 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 8]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 8] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_0_8x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_0_0_8x1
      (any_drop_split _ _ 10 5 c_0_0_0_0_0_0_8x2
      (any_drop_split _ _ 15 5 c_0_0_0_0_0_0_8x3
      (any_drop_split _ _ 20 6 c_0_0_0_0_0_0_8x4
      (any_drop_split _ _ 26 6 c_0_0_0_0_0_0_8x5
      (any_drop_split _ _ 32 5 c_0_0_0_0_0_0_8x6
      (any_drop_split _ _ 37 6 c_0_0_0_0_0_0_8x7
      (any_drop_split _ _ 43 2 c_0_0_0_0_0_0_8x8
      (any_drop_split _ _ 45 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 8] 45 3 n_0_0_0_0_0_0_8_45)
      (any_drop_split _ _ 46 4 c_0_0_0_0_0_0_8x10
      (any_drop_split _ _ 50 3 c_0_0_0_0_0_0_8x11
      (any_drop_split _ _ 53 5 c_0_0_0_0_0_0_8x12
      (any_drop_split _ _ 58 5 c_0_0_0_0_0_0_8x13
      (any_drop_split _ _ 63 4 c_0_0_0_0_0_0_8x14
      (c_0_0_0_0_0_0_8x15))))))))))))))))

theorem c_0_0_0_0_0_1_2x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 2).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 5).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 11).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 15).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 21).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 26).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 30).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 35).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 38).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 42).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 46).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 53).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 55).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 57).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 63).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 64).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 67).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 72).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 76).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 80).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 82).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 85).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 89).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_2x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_2 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 2]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 2] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_1_2x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_0_1_2x1
      (any_drop_split _ _ 5 6 c_0_0_0_0_0_1_2x2
      (any_drop_split _ _ 11 3 c_0_0_0_0_0_1_2x3
      (any_drop_split _ _ 14 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 2] 14 3 n_0_0_0_0_0_1_2_14)
      (any_drop_split _ _ 15 6 c_0_0_0_0_0_1_2x5
      (any_drop_split _ _ 21 5 c_0_0_0_0_0_1_2x6
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_1_2x7
      (any_drop_split _ _ 30 5 c_0_0_0_0_0_1_2x8
      (any_drop_split _ _ 35 3 c_0_0_0_0_0_1_2x9
      (any_drop_split _ _ 38 4 c_0_0_0_0_0_1_2x10
      (any_drop_split _ _ 42 4 c_0_0_0_0_0_1_2x11
      (any_drop_split _ _ 46 7 c_0_0_0_0_0_1_2x12
      (any_drop_split _ _ 53 2 c_0_0_0_0_0_1_2x13
      (any_drop_split _ _ 55 2 c_0_0_0_0_0_1_2x14
      (any_drop_split _ _ 57 6 c_0_0_0_0_0_1_2x15
      (any_drop_split _ _ 63 1 c_0_0_0_0_0_1_2x16
      (any_drop_split _ _ 64 3 c_0_0_0_0_0_1_2x17
      (any_drop_split _ _ 67 5 c_0_0_0_0_0_1_2x18
      (any_drop_split _ _ 72 4 c_0_0_0_0_0_1_2x19
      (any_drop_split _ _ 76 4 c_0_0_0_0_0_1_2x20
      (any_drop_split _ _ 80 2 c_0_0_0_0_0_1_2x21
      (any_drop_split _ _ 82 3 c_0_0_0_0_0_1_2x22
      (any_drop_split _ _ 85 4 c_0_0_0_0_0_1_2x23
      (any_drop_split _ _ 89 1 c_0_0_0_0_0_1_2x24
      (c_0_0_0_0_0_1_2x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_1_21x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 7).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 8).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 11).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 14).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 17).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 20).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 23).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 29).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 30).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 33).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 37).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_21x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 39).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_1_21 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21])).drop 42).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_21 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 21]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 21] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_1_21x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_1_21x1
      (any_drop_split _ _ 7 1 c_0_0_0_0_0_1_21x2
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_1_21x3
      (any_drop_split _ _ 11 3 c_0_0_0_0_0_1_21x4
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_1_21x5
      (any_drop_split _ _ 17 3 c_0_0_0_0_0_1_21x6
      (any_drop_split _ _ 20 3 c_0_0_0_0_0_1_21x7
      (any_drop_split _ _ 23 6 c_0_0_0_0_0_1_21x8
      (any_drop_split _ _ 29 1 c_0_0_0_0_0_1_21x9
      (any_drop_split _ _ 30 3 c_0_0_0_0_0_1_21x10
      (any_drop_split _ _ 33 4 c_0_0_0_0_0_1_21x11
      (any_drop_split _ _ 37 2 c_0_0_0_0_0_1_21x12
      (any_drop_split _ _ 39 2 c_0_0_0_0_0_1_21x13
      (any_drop_split _ _ 41 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 21] 41 3 n_0_0_0_0_0_1_21_41)
      (t_0_0_0_0_0_1_21))))))))))))))))

theorem c_0_0_0_0_0_2_16x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 5).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 10).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 14).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 19).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 24).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 29).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 33).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 37).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 42).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 48).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 53).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 59).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_16x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16])).drop 66).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_16 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 16]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 16] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_2_16x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_0_2_16x1
      (any_drop_split _ _ 10 4 c_0_0_0_0_0_2_16x2
      (any_drop_split _ _ 14 5 c_0_0_0_0_0_2_16x3
      (any_drop_split _ _ 19 5 c_0_0_0_0_0_2_16x4
      (any_drop_split _ _ 24 5 c_0_0_0_0_0_2_16x5
      (any_drop_split _ _ 29 4 c_0_0_0_0_0_2_16x6
      (any_drop_split _ _ 33 4 c_0_0_0_0_0_2_16x7
      (any_drop_split _ _ 37 5 c_0_0_0_0_0_2_16x8
      (any_drop_split _ _ 42 6 c_0_0_0_0_0_2_16x9
      (any_drop_split _ _ 48 5 c_0_0_0_0_0_2_16x10
      (any_drop_split _ _ 53 5 c_0_0_0_0_0_2_16x11
      (any_drop_split _ _ 58 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 16] 58 3 n_0_0_0_0_0_2_16_58)
      (any_drop_split _ _ 59 7 c_0_0_0_0_0_2_16x13
      (c_0_0_0_0_0_2_16x14)))))))))))))))

theorem c_0_0_0_0_0_2_4x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 0).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 1).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 5).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 8).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 11).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 18).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 21).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 25).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 26).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 29).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 37).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_4x11 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_4 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 4]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 4] 3
    (any_drop_split _ _ 0 1 c_0_0_0_0_0_2_4x0
      (any_drop_split _ _ 1 4 c_0_0_0_0_0_2_4x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_0_2_4x2
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_2_4x3
      (any_drop_split _ _ 11 7 c_0_0_0_0_0_2_4x4
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_2_4x5
      (any_drop_split _ _ 21 4 c_0_0_0_0_0_2_4x6
      (any_drop_split _ _ 25 1 c_0_0_0_0_0_2_4x7
      (any_drop_split _ _ 26 3 c_0_0_0_0_0_2_4x8
      (any_drop_split _ _ 29 8 c_0_0_0_0_0_2_4x9
      (any_drop_split _ _ 37 4 c_0_0_0_0_0_2_4x10
      (c_0_0_0_0_0_2_4x11))))))))))))

theorem c_0_0_0_0_0_2_7x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 7).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 9).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 12).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 15).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 22).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 28).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 33).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 37).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 42).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 44).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 47).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 51).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 54).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 58).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 61).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 66).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 70).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 75).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 80).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 84).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 87).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_7x24 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7])).drop 89).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_7 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 7]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 7] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_2_7x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_2_7x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_2_7x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_0_2_7x3
      (any_drop_split _ _ 12 3 c_0_0_0_0_0_2_7x4
      (any_drop_split _ _ 15 7 c_0_0_0_0_0_2_7x5
      (any_drop_split _ _ 22 6 c_0_0_0_0_0_2_7x6
      (any_drop_split _ _ 28 5 c_0_0_0_0_0_2_7x7
      (any_drop_split _ _ 33 4 c_0_0_0_0_0_2_7x8
      (any_drop_split _ _ 37 5 c_0_0_0_0_0_2_7x9
      (any_drop_split _ _ 42 2 c_0_0_0_0_0_2_7x10
      (any_drop_split _ _ 44 3 c_0_0_0_0_0_2_7x11
      (any_drop_split _ _ 47 4 c_0_0_0_0_0_2_7x12
      (any_drop_split _ _ 51 3 c_0_0_0_0_0_2_7x13
      (any_drop_split _ _ 54 4 c_0_0_0_0_0_2_7x14
      (any_drop_split _ _ 58 3 c_0_0_0_0_0_2_7x15
      (any_drop_split _ _ 61 4 c_0_0_0_0_0_2_7x16
      (any_drop_split _ _ 65 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 7] 65 3 n_0_0_0_0_0_2_7_65)
      (any_drop_split _ _ 66 4 c_0_0_0_0_0_2_7x18
      (any_drop_split _ _ 70 5 c_0_0_0_0_0_2_7x19
      (any_drop_split _ _ 75 5 c_0_0_0_0_0_2_7x20
      (any_drop_split _ _ 80 4 c_0_0_0_0_0_2_7x21
      (any_drop_split _ _ 84 3 c_0_0_0_0_0_2_7x22
      (any_drop_split _ _ 87 2 c_0_0_0_0_0_2_7x23
      (c_0_0_0_0_0_2_7x24)))))))))))))))))))))))))

theorem c_0_0_0_0_0_3_13x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 7).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 11).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 15).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 20).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 24).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 29).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 32).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 37).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 41).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_13x12 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13])).drop 46).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_13 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 13]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 13] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_3_13x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_3_13x1
      (any_drop_split _ _ 7 4 c_0_0_0_0_0_3_13x2
      (any_drop_split _ _ 11 4 c_0_0_0_0_0_3_13x3
      (any_drop_split _ _ 15 5 c_0_0_0_0_0_3_13x4
      (any_drop_split _ _ 20 4 c_0_0_0_0_0_3_13x5
      (any_drop_split _ _ 24 5 c_0_0_0_0_0_3_13x6
      (any_drop_split _ _ 29 2 c_0_0_0_0_0_3_13x7
      (any_drop_split _ _ 31 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 13] 31 3 n_0_0_0_0_0_3_13_31)
      (any_drop_split _ _ 32 5 c_0_0_0_0_0_3_13x9
      (any_drop_split _ _ 37 4 c_0_0_0_0_0_3_13x10
      (any_drop_split _ _ 41 5 c_0_0_0_0_0_3_13x11
      (c_0_0_0_0_0_3_13x12)))))))))))))

theorem c_0_0_0_0_0_3_3x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 7).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 13).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 15).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 16).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 22).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 29).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 36).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 41).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 48).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 52).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_3x12 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3])).drop 57).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_3 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 3]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 3] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_3_3x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_3_3x1
      (any_drop_split _ _ 7 6 c_0_0_0_0_0_3_3x2
      (any_drop_split _ _ 13 2 c_0_0_0_0_0_3_3x3
      (any_drop_split _ _ 15 1 c_0_0_0_0_0_3_3x4
      (any_drop_split _ _ 16 6 c_0_0_0_0_0_3_3x5
      (any_drop_split _ _ 22 7 c_0_0_0_0_0_3_3x6
      (any_drop_split _ _ 29 7 c_0_0_0_0_0_3_3x7
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_3_3x8
      (any_drop_split _ _ 41 7 c_0_0_0_0_0_3_3x9
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_3_3x10
      (any_drop_split _ _ 52 5 c_0_0_0_0_0_3_3x11
      (c_0_0_0_0_0_3_3x12)))))))))))))

theorem c_0_0_0_0_0_4_0x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 0).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 2).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 4).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 5).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 7).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 9).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 11).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 16).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 18).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 20).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 21).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 23).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 25).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 27).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 29).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_0x18 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0])).drop 31).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_0 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 0]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 0] 3
    (any_drop_split _ _ 0 1 c_0_0_0_0_0_4_0x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 4, 0] 1 3 n_0_0_0_0_0_4_0_1)
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_4_0x2
      (any_drop_split _ _ 4 1 c_0_0_0_0_0_4_0x3
      (any_drop_split _ _ 5 2 c_0_0_0_0_0_4_0x4
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_4_0x5
      (any_drop_split _ _ 9 2 c_0_0_0_0_0_4_0x6
      (any_drop_split _ _ 11 2 c_0_0_0_0_0_4_0x7
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_4_0x8
      (any_drop_split _ _ 16 2 c_0_0_0_0_0_4_0x9
      (any_drop_split _ _ 18 2 c_0_0_0_0_0_4_0x10
      (any_drop_split _ _ 20 1 c_0_0_0_0_0_4_0x11
      (any_drop_split _ _ 21 2 c_0_0_0_0_0_4_0x12
      (any_drop_split _ _ 23 2 c_0_0_0_0_0_4_0x13
      (any_drop_split _ _ 25 2 c_0_0_0_0_0_4_0x14
      (any_drop_split _ _ 27 2 c_0_0_0_0_0_4_0x15
      (any_drop_split _ _ 29 1 c_0_0_0_0_0_4_0x16
      (any_drop_split _ _ 30 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 4, 0] 30 3 n_0_0_0_0_0_4_0_30)
      (c_0_0_0_0_0_4_0x18)))))))))))))))))))

end Zeros4

end PlaneGram

end Conway99
