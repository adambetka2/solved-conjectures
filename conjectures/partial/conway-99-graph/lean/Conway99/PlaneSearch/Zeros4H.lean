module

public import Conway99.PlaneSearch.Zeros4F

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros4

open GramSearch

theorem c_0_0_0_0_0_0_11_84x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11, 84])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11_84x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11, 84])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_11_84 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11, 84]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 11, 84] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_11_84x0
      (c_0_0_0_0_0_0_11_84x1))

theorem c_0_0_0_0_0_0_16_65x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16, 65])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16_65x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16, 65])).drop 13).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16_65x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16, 65])).drop 25).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16_65x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16, 65])).drop 38).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_16_65 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16, 65]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 16, 65] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_16_65x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_0_0_16_65x1
      (any_drop_split _ _ 25 13 c_0_0_0_0_0_0_16_65x2
      (c_0_0_0_0_0_0_16_65x3))))

theorem c_0_0_0_0_0_0_17_63x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17, 63])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17_63x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17, 63])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17_63x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17, 63])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_17_63 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17, 63]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 17, 63] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_17_63x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_0_17_63x1
      (c_0_0_0_0_0_0_17_63x2)))

theorem c_0_0_0_0_0_1_10_48x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10, 48])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10_48x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10, 48])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_10_48 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10, 48]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 10, 48] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_1_10_48x0
      (c_0_0_0_0_0_1_10_48x1))

theorem c_0_0_0_0_0_1_19_11x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19, 11])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19_11x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19, 11])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_19_11 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19, 11]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 19, 11] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_1_19_11x0
      (c_0_0_0_0_0_1_19_11x1))

theorem c_0_0_0_0_0_2_11_89x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11, 89])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11_89x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11, 89])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_11_89 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11, 89]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 11, 89] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_11_89x0
      (c_0_0_0_0_0_2_11_89x1))

theorem c_0_0_0_0_0_2_13_52x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13, 52])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13_52x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13, 52])).drop 13).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13_52x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13, 52])).drop 27).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_13_52 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13, 52]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 13, 52] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_13_52x0
      (any_drop_split _ _ 13 14 c_0_0_0_0_0_2_13_52x1
      (c_0_0_0_0_0_2_13_52x2)))

theorem c_0_0_0_0_0_2_14_16x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14, 16])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14_16x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14, 16])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_14_16 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14, 16]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 14, 16] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_14_16x0
      (c_0_0_0_0_0_2_14_16x1))

theorem c_0_0_0_0_0_2_14_8x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14, 8])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14_8x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14, 8])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_14_8 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14, 8]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 14, 8] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_14_8x0
      (c_0_0_0_0_0_2_14_8x1))

theorem c_0_0_0_0_0_3_6_66x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6, 66])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6_66x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6, 66])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6_66x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6, 66])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_6_66 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6, 66]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 6, 66] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_6_66x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_6_66x1
      (c_0_0_0_0_0_3_6_66x2)))

theorem c_0_0_0_0_0_0_11x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 3).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 8).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 12).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 14).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 18).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 20).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 22).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 25).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 32).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 35).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 38).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 43).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 44).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 48).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 52).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 56).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 59).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 63).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 66).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 71).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 76).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 82).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 85).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_11x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11])).drop 88).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_11 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 11]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 11] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_11x0
      (any_drop_split _ _ 3 5 c_0_0_0_0_0_0_11x1
      (any_drop_split _ _ 8 4 c_0_0_0_0_0_0_11x2
      (any_drop_split _ _ 12 2 c_0_0_0_0_0_0_11x3
      (any_drop_split _ _ 14 4 c_0_0_0_0_0_0_11x4
      (any_drop_split _ _ 18 2 c_0_0_0_0_0_0_11x5
      (any_drop_split _ _ 20 2 c_0_0_0_0_0_0_11x6
      (any_drop_split _ _ 22 3 c_0_0_0_0_0_0_11x7
      (any_drop_split _ _ 25 7 c_0_0_0_0_0_0_11x8
      (any_drop_split _ _ 32 3 c_0_0_0_0_0_0_11x9
      (any_drop_split _ _ 35 3 c_0_0_0_0_0_0_11x10
      (any_drop_split _ _ 38 5 c_0_0_0_0_0_0_11x11
      (any_drop_split _ _ 43 1 c_0_0_0_0_0_0_11x12
      (any_drop_split _ _ 44 4 c_0_0_0_0_0_0_11x13
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_0_11x14
      (any_drop_split _ _ 52 4 c_0_0_0_0_0_0_11x15
      (any_drop_split _ _ 56 3 c_0_0_0_0_0_0_11x16
      (any_drop_split _ _ 59 4 c_0_0_0_0_0_0_11x17
      (any_drop_split _ _ 63 3 c_0_0_0_0_0_0_11x18
      (any_drop_split _ _ 66 5 c_0_0_0_0_0_0_11x19
      (any_drop_split _ _ 71 5 c_0_0_0_0_0_0_11x20
      (any_drop_split _ _ 76 6 c_0_0_0_0_0_0_11x21
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_0_11x22
      (any_drop_split _ _ 84 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 11] 84 3 n_0_0_0_0_0_0_11_84)
      (any_drop_split _ _ 85 3 c_0_0_0_0_0_0_11x24
      (c_0_0_0_0_0_0_11x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_0_16x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 5).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 10).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 15).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 18).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 23).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 28).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 31).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 34).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 39).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 44).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 49).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 54).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 60).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_16x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16])).drop 66).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_16 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 16]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 16] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_0_16x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_0_0_16x1
      (any_drop_split _ _ 10 5 c_0_0_0_0_0_0_16x2
      (any_drop_split _ _ 15 3 c_0_0_0_0_0_0_16x3
      (any_drop_split _ _ 18 5 c_0_0_0_0_0_0_16x4
      (any_drop_split _ _ 23 5 c_0_0_0_0_0_0_16x5
      (any_drop_split _ _ 28 3 c_0_0_0_0_0_0_16x6
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_0_16x7
      (any_drop_split _ _ 34 5 c_0_0_0_0_0_0_16x8
      (any_drop_split _ _ 39 5 c_0_0_0_0_0_0_16x9
      (any_drop_split _ _ 44 5 c_0_0_0_0_0_0_16x10
      (any_drop_split _ _ 49 5 c_0_0_0_0_0_0_16x11
      (any_drop_split _ _ 54 6 c_0_0_0_0_0_0_16x12
      (any_drop_split _ _ 60 5 c_0_0_0_0_0_0_16x13
      (any_drop_split _ _ 65 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 16] 65 3 n_0_0_0_0_0_0_16_65)
      (c_0_0_0_0_0_0_16x15))))))))))))))))

theorem c_0_0_0_0_0_0_17x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 5).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 12).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 16).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 20).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 30).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 33).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 38).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 44).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 50).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 55).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 59).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_17x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17])).drop 64).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_17 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 17]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 17] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_0_17x0
      (any_drop_split _ _ 5 7 c_0_0_0_0_0_0_17x1
      (any_drop_split _ _ 12 4 c_0_0_0_0_0_0_17x2
      (any_drop_split _ _ 16 4 c_0_0_0_0_0_0_17x3
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_0_17x4
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_0_17x5
      (any_drop_split _ _ 30 3 c_0_0_0_0_0_0_17x6
      (any_drop_split _ _ 33 5 c_0_0_0_0_0_0_17x7
      (any_drop_split _ _ 38 6 c_0_0_0_0_0_0_17x8
      (any_drop_split _ _ 44 6 c_0_0_0_0_0_0_17x9
      (any_drop_split _ _ 50 5 c_0_0_0_0_0_0_17x10
      (any_drop_split _ _ 55 4 c_0_0_0_0_0_0_17x11
      (any_drop_split _ _ 59 4 c_0_0_0_0_0_0_17x12
      (any_drop_split _ _ 63 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 17] 63 3 n_0_0_0_0_0_0_17_63)
      (c_0_0_0_0_0_0_17x14)))))))))))))))

theorem c_0_0_0_0_0_0_18x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 5).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 11).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 15).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 16).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 21).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 25).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 32).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 39).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 45).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 49).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 51).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_18x12 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18])).drop 57).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_18 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 18]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 18] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_0_18x0
      (any_drop_split _ _ 5 6 c_0_0_0_0_0_0_18x1
      (any_drop_split _ _ 11 4 c_0_0_0_0_0_0_18x2
      (any_drop_split _ _ 15 1 c_0_0_0_0_0_0_18x3
      (any_drop_split _ _ 16 5 c_0_0_0_0_0_0_18x4
      (any_drop_split _ _ 21 4 c_0_0_0_0_0_0_18x5
      (any_drop_split _ _ 25 7 c_0_0_0_0_0_0_18x6
      (any_drop_split _ _ 32 7 c_0_0_0_0_0_0_18x7
      (any_drop_split _ _ 39 6 c_0_0_0_0_0_0_18x8
      (any_drop_split _ _ 45 4 c_0_0_0_0_0_0_18x9
      (any_drop_split _ _ 49 2 c_0_0_0_0_0_0_18x10
      (any_drop_split _ _ 51 6 c_0_0_0_0_0_0_18x11
      (c_0_0_0_0_0_0_18x12)))))))))))))

theorem c_0_0_0_0_0_0_21x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 7).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 12).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 14).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 19).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 23).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 28).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 30).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 31).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 37).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_21x12 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21])).drop 40).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_21 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 21]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 21] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_21x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_0_21x1
      (any_drop_split _ _ 7 5 c_0_0_0_0_0_0_21x2
      (any_drop_split _ _ 12 2 c_0_0_0_0_0_0_21x3
      (any_drop_split _ _ 14 5 c_0_0_0_0_0_0_21x4
      (any_drop_split _ _ 19 4 c_0_0_0_0_0_0_21x5
      (any_drop_split _ _ 23 5 c_0_0_0_0_0_0_21x6
      (any_drop_split _ _ 28 2 c_0_0_0_0_0_0_21x7
      (any_drop_split _ _ 30 1 c_0_0_0_0_0_0_21x8
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_0_21x9
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_0_21x10
      (any_drop_split _ _ 37 3 c_0_0_0_0_0_0_21x11
      (c_0_0_0_0_0_0_21x12)))))))))))))

theorem c_0_0_0_0_0_1_10x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 2).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 5).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 12).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 17).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 21).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 27).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 31).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 36).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 39).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 42).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 47).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 49).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 54).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 56).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 59).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 64).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 65).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 68).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 71).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 75).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 80).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 84).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 87).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_10x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10])).drop 89).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_10 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 10]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 10] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_1_10x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_0_1_10x1
      (any_drop_split _ _ 5 7 c_0_0_0_0_0_1_10x2
      (any_drop_split _ _ 12 5 c_0_0_0_0_0_1_10x3
      (any_drop_split _ _ 17 4 c_0_0_0_0_0_1_10x4
      (any_drop_split _ _ 21 6 c_0_0_0_0_0_1_10x5
      (any_drop_split _ _ 27 4 c_0_0_0_0_0_1_10x6
      (any_drop_split _ _ 31 5 c_0_0_0_0_0_1_10x7
      (any_drop_split _ _ 36 3 c_0_0_0_0_0_1_10x8
      (any_drop_split _ _ 39 3 c_0_0_0_0_0_1_10x9
      (any_drop_split _ _ 42 5 c_0_0_0_0_0_1_10x10
      (any_drop_split _ _ 47 1 c_0_0_0_0_0_1_10x11
      (any_drop_split _ _ 48 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 10] 48 3 n_0_0_0_0_0_1_10_48)
      (any_drop_split _ _ 49 5 c_0_0_0_0_0_1_10x13
      (any_drop_split _ _ 54 2 c_0_0_0_0_0_1_10x14
      (any_drop_split _ _ 56 3 c_0_0_0_0_0_1_10x15
      (any_drop_split _ _ 59 5 c_0_0_0_0_0_1_10x16
      (any_drop_split _ _ 64 1 c_0_0_0_0_0_1_10x17
      (any_drop_split _ _ 65 3 c_0_0_0_0_0_1_10x18
      (any_drop_split _ _ 68 3 c_0_0_0_0_0_1_10x19
      (any_drop_split _ _ 71 4 c_0_0_0_0_0_1_10x20
      (any_drop_split _ _ 75 5 c_0_0_0_0_0_1_10x21
      (any_drop_split _ _ 80 4 c_0_0_0_0_0_1_10x22
      (any_drop_split _ _ 84 3 c_0_0_0_0_0_1_10x23
      (any_drop_split _ _ 87 2 c_0_0_0_0_0_1_10x24
      (c_0_0_0_0_0_1_10x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_1_19x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 2).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 5).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 8).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 12).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 16).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 18).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 21).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 27).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 31).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 37).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_19x13 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19])).drop 40).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_19 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 19]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 19] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_1_19x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_0_1_19x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_0_1_19x2
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_1_19x3
      (any_drop_split _ _ 11 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 19] 11 3 n_0_0_0_0_0_1_19_11)
      (any_drop_split _ _ 12 4 c_0_0_0_0_0_1_19x5
      (any_drop_split _ _ 16 2 c_0_0_0_0_0_1_19x6
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_1_19x7
      (any_drop_split _ _ 21 6 c_0_0_0_0_0_1_19x8
      (any_drop_split _ _ 27 4 c_0_0_0_0_0_1_19x9
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_1_19x10
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_1_19x11
      (any_drop_split _ _ 37 3 c_0_0_0_0_0_1_19x12
      (c_0_0_0_0_0_1_19x13))))))))))))))

theorem c_0_0_0_0_0_2_11x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 4).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 8).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 12).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 16).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 19).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 22).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 34).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 38).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 41).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 44).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 47).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 52).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 54).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 58).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 61).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 64).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 66).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 72).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 78).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 85).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_11x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 88).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_2_11 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_11 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 11]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 11] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_2_11x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_0_2_11x1
      (any_drop_split _ _ 8 4 c_0_0_0_0_0_2_11x2
      (any_drop_split _ _ 12 4 c_0_0_0_0_0_2_11x3
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_2_11x4
      (any_drop_split _ _ 19 3 c_0_0_0_0_0_2_11x5
      (any_drop_split _ _ 22 3 c_0_0_0_0_0_2_11x6
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_2_11x7
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_2_11x8
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_2_11x9
      (any_drop_split _ _ 38 3 c_0_0_0_0_0_2_11x10
      (any_drop_split _ _ 41 3 c_0_0_0_0_0_2_11x11
      (any_drop_split _ _ 44 3 c_0_0_0_0_0_2_11x12
      (any_drop_split _ _ 47 5 c_0_0_0_0_0_2_11x13
      (any_drop_split _ _ 52 2 c_0_0_0_0_0_2_11x14
      (any_drop_split _ _ 54 4 c_0_0_0_0_0_2_11x15
      (any_drop_split _ _ 58 3 c_0_0_0_0_0_2_11x16
      (any_drop_split _ _ 61 3 c_0_0_0_0_0_2_11x17
      (any_drop_split _ _ 64 2 c_0_0_0_0_0_2_11x18
      (any_drop_split _ _ 66 6 c_0_0_0_0_0_2_11x19
      (any_drop_split _ _ 72 6 c_0_0_0_0_0_2_11x20
      (any_drop_split _ _ 78 7 c_0_0_0_0_0_2_11x21
      (any_drop_split _ _ 85 3 c_0_0_0_0_0_2_11x22
      (any_drop_split _ _ 88 1 c_0_0_0_0_0_2_11x23
      (any_drop_split _ _ 89 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 11] 89 3 n_0_0_0_0_0_2_11_89)
      (t_0_0_0_0_0_2_11))))))))))))))))))))))))))

theorem c_0_0_0_0_0_2_13x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 5).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 9).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 13).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 17).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 23).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 29).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 33).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 38).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 43).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 47).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 53).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_13x13 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13])).drop 59).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_13 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 13]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 13] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_2_13x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_2_13x1
      (any_drop_split _ _ 9 4 c_0_0_0_0_0_2_13x2
      (any_drop_split _ _ 13 4 c_0_0_0_0_0_2_13x3
      (any_drop_split _ _ 17 6 c_0_0_0_0_0_2_13x4
      (any_drop_split _ _ 23 6 c_0_0_0_0_0_2_13x5
      (any_drop_split _ _ 29 4 c_0_0_0_0_0_2_13x6
      (any_drop_split _ _ 33 5 c_0_0_0_0_0_2_13x7
      (any_drop_split _ _ 38 5 c_0_0_0_0_0_2_13x8
      (any_drop_split _ _ 43 4 c_0_0_0_0_0_2_13x9
      (any_drop_split _ _ 47 5 c_0_0_0_0_0_2_13x10
      (any_drop_split _ _ 52 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 13] 52 3 n_0_0_0_0_0_2_13_52)
      (any_drop_split _ _ 53 6 c_0_0_0_0_0_2_13x12
      (c_0_0_0_0_0_2_13x13))))))))))))))

theorem c_0_0_0_0_0_2_14x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 0).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 1).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 2).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 4).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 6).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 9).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 17).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 19).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 21).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 23).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 24).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 26).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 29).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_14x16 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14])).drop 32).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_14 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 14]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 14] 3
    (any_drop_split _ _ 0 1 c_0_0_0_0_0_2_14x0
      (any_drop_split _ _ 1 1 c_0_0_0_0_0_2_14x1
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_2_14x2
      (any_drop_split _ _ 4 2 c_0_0_0_0_0_2_14x3
      (any_drop_split _ _ 6 2 c_0_0_0_0_0_2_14x4
      (any_drop_split _ _ 8 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 14] 8 3 n_0_0_0_0_0_2_14_8)
      (any_drop_split _ _ 9 4 c_0_0_0_0_0_2_14x6
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_2_14x7
      (any_drop_split _ _ 16 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 14] 16 3 n_0_0_0_0_0_2_14_16)
      (any_drop_split _ _ 17 2 c_0_0_0_0_0_2_14x9
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_2_14x10
      (any_drop_split _ _ 21 2 c_0_0_0_0_0_2_14x11
      (any_drop_split _ _ 23 1 c_0_0_0_0_0_2_14x12
      (any_drop_split _ _ 24 2 c_0_0_0_0_0_2_14x13
      (any_drop_split _ _ 26 3 c_0_0_0_0_0_2_14x14
      (any_drop_split _ _ 29 3 c_0_0_0_0_0_2_14x15
      (c_0_0_0_0_0_2_14x16)))))))))))))))))

theorem c_0_0_0_0_0_3_6x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 0).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 6).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 12).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 18).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 24).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 27).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 31).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 40).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 45).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 49).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 56).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_6x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 60).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_3_6 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6])).drop 67).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_6 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 6]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 6] 3
    (any_drop_split _ _ 0 6 c_0_0_0_0_0_3_6x0
      (any_drop_split _ _ 6 6 c_0_0_0_0_0_3_6x1
      (any_drop_split _ _ 12 6 c_0_0_0_0_0_3_6x2
      (any_drop_split _ _ 18 6 c_0_0_0_0_0_3_6x3
      (any_drop_split _ _ 24 3 c_0_0_0_0_0_3_6x4
      (any_drop_split _ _ 27 4 c_0_0_0_0_0_3_6x5
      (any_drop_split _ _ 31 4 c_0_0_0_0_0_3_6x6
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_3_6x7
      (any_drop_split _ _ 40 5 c_0_0_0_0_0_3_6x8
      (any_drop_split _ _ 45 4 c_0_0_0_0_0_3_6x9
      (any_drop_split _ _ 49 7 c_0_0_0_0_0_3_6x10
      (any_drop_split _ _ 56 4 c_0_0_0_0_0_3_6x11
      (any_drop_split _ _ 60 6 c_0_0_0_0_0_3_6x12
      (any_drop_split _ _ 66 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 6] 66 3 n_0_0_0_0_0_3_6_66)
      (t_0_0_0_0_0_3_6)))))))))))))))

end Zeros4

end PlaneGram

end Conway99
