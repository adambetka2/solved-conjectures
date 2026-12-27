module

public import Conway99.PlaneSearch.Zeros3C

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros3

open GramSearch

theorem c_0_0_0_0_0_1_82x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1, 82])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_82x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1, 82])).drop 11).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_82x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1, 82])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_82 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1, 82]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 1, 82] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_0_1_82x0
      (any_drop_split _ _ 11 12 c_0_0_0_0_0_1_82x1
      (c_0_0_0_0_0_1_82x2)))

theorem c_0_0_0_0_1_10_48x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10, 48])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10_48x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10, 48])).drop 11).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10_48x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10, 48])).drop 22).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_10_48 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10, 48]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 10, 48] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_1_10_48x0
      (any_drop_split _ _ 11 11 c_0_0_0_0_1_10_48x1
      (c_0_0_0_0_1_10_48x2)))

theorem c_0_0_0_0_1_15_65x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15, 65])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15_65x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15, 65])).drop 12).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15_65x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15, 65])).drop 24).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15_65x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15, 65])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_15_65 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15, 65]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 15, 65] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_1_15_65x0
      (any_drop_split _ _ 12 12 c_0_0_0_0_1_15_65x1
      (any_drop_split _ _ 24 13 c_0_0_0_0_1_15_65x2
      (c_0_0_0_0_1_15_65x3))))

theorem c_0_0_0_0_2_14_16x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14, 16])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14_16x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14, 16])).drop 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_14_16 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14, 16]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 14, 16] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_2_14_16x0
      (c_0_0_0_0_2_14_16x1))

theorem c_0_0_0_0_2_14_8x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14, 8])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14_8x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14, 8])).drop 11).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14_8x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14, 8])).drop 22).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_14_8 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14, 8]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 14, 8] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_2_14_8x0
      (any_drop_split _ _ 11 11 c_0_0_0_0_2_14_8x1
      (c_0_0_0_0_2_14_8x2)))

theorem c_0_0_0_0_2_17_49x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17, 49])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17_49x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17, 49])).drop 13).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17_49x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17, 49])).drop 26).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_17_49 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17, 49]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 17, 49] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_2_17_49x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_2_17_49x1
      (c_0_0_0_0_2_17_49x2)))

theorem c_0_0_0_0_2_7_65x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7, 65])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7_65x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7, 65])).drop 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_7_65 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7, 65]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 7, 65] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_2_7_65x0
      (c_0_0_0_0_2_7_65x1))

theorem c_0_0_0_0_3_2_69x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2, 69])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2_69x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2, 69])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2_69x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2, 69])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2_69x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2, 69])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_2_69 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2, 69]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 2, 69] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_2_69x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_3_2_69x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_3_2_69x2
      (c_0_0_0_0_3_2_69x3))))

theorem c_0_0_0_0_4_1_16x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1, 16])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1_16x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1, 16])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_4_1_16 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1, 16]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 1, 16] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_4_1_16x0
      (c_0_0_0_0_4_1_16x1))

theorem c_0_0_0_0_0_1x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 3).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 8).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 10).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 14).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 17).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 20).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 22).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 24).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 30).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 32).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 38).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 41).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 45).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 48).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 52).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 55).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 60).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 63).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 67).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 72).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 77).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 83).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 86).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1x27 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1])).drop 89).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 1]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 1] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_1x0
      (any_drop_split _ _ 3 5 c_0_0_0_0_0_1x1
      (any_drop_split _ _ 8 2 c_0_0_0_0_0_1x2
      (any_drop_split _ _ 10 4 c_0_0_0_0_0_1x3
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_1x4
      (any_drop_split _ _ 17 3 c_0_0_0_0_0_1x5
      (any_drop_split _ _ 20 2 c_0_0_0_0_0_1x6
      (any_drop_split _ _ 22 2 c_0_0_0_0_0_1x7
      (any_drop_split _ _ 24 2 c_0_0_0_0_0_1x8
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_1x9
      (any_drop_split _ _ 30 2 c_0_0_0_0_0_1x10
      (any_drop_split _ _ 32 2 c_0_0_0_0_0_1x11
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_1x12
      (any_drop_split _ _ 38 3 c_0_0_0_0_0_1x13
      (any_drop_split _ _ 41 4 c_0_0_0_0_0_1x14
      (any_drop_split _ _ 45 3 c_0_0_0_0_0_1x15
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_1x16
      (any_drop_split _ _ 52 3 c_0_0_0_0_0_1x17
      (any_drop_split _ _ 55 5 c_0_0_0_0_0_1x18
      (any_drop_split _ _ 60 3 c_0_0_0_0_0_1x19
      (any_drop_split _ _ 63 4 c_0_0_0_0_0_1x20
      (any_drop_split _ _ 67 5 c_0_0_0_0_0_1x21
      (any_drop_split _ _ 72 5 c_0_0_0_0_0_1x22
      (any_drop_split _ _ 77 5 c_0_0_0_0_0_1x23
      (any_drop_split _ _ 82 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 1] 82 4 n_0_0_0_0_0_1_82)
      (any_drop_split _ _ 83 3 c_0_0_0_0_0_1x25
      (any_drop_split _ _ 86 3 c_0_0_0_0_0_1x26
      (c_0_0_0_0_0_1x27))))))))))))))))))))))))))))

theorem c_0_0_0_0_1_1x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 0).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 8).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 14).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 18).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 24).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 30).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 37).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 40).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 49).take 10).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 59).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 64).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 69).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 74).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 80).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 84).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_1x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1])).drop 89).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_1 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 1]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 1] 4
    (any_drop_split _ _ 0 8 c_0_0_0_0_1_1x0
      (any_drop_split _ _ 8 6 c_0_0_0_0_1_1x1
      (any_drop_split _ _ 14 4 c_0_0_0_0_1_1x2
      (any_drop_split _ _ 18 6 c_0_0_0_0_1_1x3
      (any_drop_split _ _ 24 6 c_0_0_0_0_1_1x4
      (any_drop_split _ _ 30 7 c_0_0_0_0_1_1x5
      (any_drop_split _ _ 37 3 c_0_0_0_0_1_1x6
      (any_drop_split _ _ 40 9 c_0_0_0_0_1_1x7
      (any_drop_split _ _ 49 10 c_0_0_0_0_1_1x8
      (any_drop_split _ _ 59 5 c_0_0_0_0_1_1x9
      (any_drop_split _ _ 64 5 c_0_0_0_0_1_1x10
      (any_drop_split _ _ 69 5 c_0_0_0_0_1_1x11
      (any_drop_split _ _ 74 6 c_0_0_0_0_1_1x12
      (any_drop_split _ _ 80 4 c_0_0_0_0_1_1x13
      (any_drop_split _ _ 84 5 c_0_0_0_0_1_1x14
      (c_0_0_0_0_1_1x15))))))))))))))))

theorem c_0_0_0_0_1_10x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 2).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 5).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 11).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 19).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 23).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 29).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 31).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 36).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 41).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 45).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 49).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 54).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 56).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 59).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 64).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 65).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 68).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 71).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 74).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 79).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 83).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 87).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_10x26 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10])).drop 89).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_10 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 10]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 10] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_1_10x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_1_10x1
      (any_drop_split _ _ 5 6 c_0_0_0_0_1_10x2
      (any_drop_split _ _ 11 3 c_0_0_0_0_1_10x3
      (any_drop_split _ _ 14 5 c_0_0_0_0_1_10x4
      (any_drop_split _ _ 19 4 c_0_0_0_0_1_10x5
      (any_drop_split _ _ 23 6 c_0_0_0_0_1_10x6
      (any_drop_split _ _ 29 2 c_0_0_0_0_1_10x7
      (any_drop_split _ _ 31 5 c_0_0_0_0_1_10x8
      (any_drop_split _ _ 36 3 c_0_0_0_0_1_10x9
      (any_drop_split _ _ 39 2 c_0_0_0_0_1_10x10
      (any_drop_split _ _ 41 4 c_0_0_0_0_1_10x11
      (any_drop_split _ _ 45 3 c_0_0_0_0_1_10x12
      (any_drop_split _ _ 48 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 10] 48 4 n_0_0_0_0_1_10_48)
      (any_drop_split _ _ 49 5 c_0_0_0_0_1_10x14
      (any_drop_split _ _ 54 2 c_0_0_0_0_1_10x15
      (any_drop_split _ _ 56 3 c_0_0_0_0_1_10x16
      (any_drop_split _ _ 59 5 c_0_0_0_0_1_10x17
      (any_drop_split _ _ 64 1 c_0_0_0_0_1_10x18
      (any_drop_split _ _ 65 3 c_0_0_0_0_1_10x19
      (any_drop_split _ _ 68 3 c_0_0_0_0_1_10x20
      (any_drop_split _ _ 71 3 c_0_0_0_0_1_10x21
      (any_drop_split _ _ 74 5 c_0_0_0_0_1_10x22
      (any_drop_split _ _ 79 4 c_0_0_0_0_1_10x23
      (any_drop_split _ _ 83 4 c_0_0_0_0_1_10x24
      (any_drop_split _ _ 87 2 c_0_0_0_0_1_10x25
      (c_0_0_0_0_1_10x26)))))))))))))))))))))))))))

theorem c_0_0_0_0_1_15x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 0).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 7).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 14).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 18).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 22).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 27).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 38).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 44).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 50).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 54).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 59).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 63).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_15x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15])).drop 66).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_15 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 15]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 15] 4
    (any_drop_split _ _ 0 7 c_0_0_0_0_1_15x0
      (any_drop_split _ _ 7 7 c_0_0_0_0_1_15x1
      (any_drop_split _ _ 14 4 c_0_0_0_0_1_15x2
      (any_drop_split _ _ 18 4 c_0_0_0_0_1_15x3
      (any_drop_split _ _ 22 5 c_0_0_0_0_1_15x4
      (any_drop_split _ _ 27 4 c_0_0_0_0_1_15x5
      (any_drop_split _ _ 31 3 c_0_0_0_0_1_15x6
      (any_drop_split _ _ 34 4 c_0_0_0_0_1_15x7
      (any_drop_split _ _ 38 6 c_0_0_0_0_1_15x8
      (any_drop_split _ _ 44 6 c_0_0_0_0_1_15x9
      (any_drop_split _ _ 50 4 c_0_0_0_0_1_15x10
      (any_drop_split _ _ 54 5 c_0_0_0_0_1_15x11
      (any_drop_split _ _ 59 4 c_0_0_0_0_1_15x12
      (any_drop_split _ _ 63 2 c_0_0_0_0_1_15x13
      (any_drop_split _ _ 65 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 15] 65 4 n_0_0_0_0_1_15_65)
      (c_0_0_0_0_1_15x15))))))))))))))))

theorem c_0_0_0_0_1_9x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 0).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_9x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 6).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_9x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 11).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_9x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 17).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_9x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 22).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_9x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 27).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_9x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 31).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_9x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 35).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_9x8 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9])).drop 39).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_9 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 9]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 9] 4
    (any_drop_split _ _ 0 6 c_0_0_0_0_1_9x0
      (any_drop_split _ _ 6 5 c_0_0_0_0_1_9x1
      (any_drop_split _ _ 11 6 c_0_0_0_0_1_9x2
      (any_drop_split _ _ 17 5 c_0_0_0_0_1_9x3
      (any_drop_split _ _ 22 5 c_0_0_0_0_1_9x4
      (any_drop_split _ _ 27 4 c_0_0_0_0_1_9x5
      (any_drop_split _ _ 31 4 c_0_0_0_0_1_9x6
      (any_drop_split _ _ 35 4 c_0_0_0_0_1_9x7
      (c_0_0_0_0_1_9x8)))))))))

theorem c_0_0_0_0_2_14x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 0).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 1).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 6).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 9).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 17).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 21).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 23).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 24).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 26).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 29).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_14x16 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14])).drop 32).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_14 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 14]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 14] 4
    (any_drop_split _ _ 0 1 c_0_0_0_0_2_14x0
      (any_drop_split _ _ 1 1 c_0_0_0_0_2_14x1
      (any_drop_split _ _ 2 2 c_0_0_0_0_2_14x2
      (any_drop_split _ _ 4 2 c_0_0_0_0_2_14x3
      (any_drop_split _ _ 6 2 c_0_0_0_0_2_14x4
      (any_drop_split _ _ 8 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 14] 8 4 n_0_0_0_0_2_14_8)
      (any_drop_split _ _ 9 4 c_0_0_0_0_2_14x6
      (any_drop_split _ _ 13 3 c_0_0_0_0_2_14x7
      (any_drop_split _ _ 16 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 14] 16 4 n_0_0_0_0_2_14_16)
      (any_drop_split _ _ 17 2 c_0_0_0_0_2_14x9
      (any_drop_split _ _ 19 2 c_0_0_0_0_2_14x10
      (any_drop_split _ _ 21 2 c_0_0_0_0_2_14x11
      (any_drop_split _ _ 23 1 c_0_0_0_0_2_14x12
      (any_drop_split _ _ 24 2 c_0_0_0_0_2_14x13
      (any_drop_split _ _ 26 3 c_0_0_0_0_2_14x14
      (any_drop_split _ _ 29 3 c_0_0_0_0_2_14x15
      (c_0_0_0_0_2_14x16)))))))))))))))))

theorem c_0_0_0_0_2_17x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 0).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 6).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 10).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 14).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 20).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 24).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 30).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 36).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 41).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 50).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_17x11 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17])).drop 55).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_17 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 17]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 17] 4
    (any_drop_split _ _ 0 6 c_0_0_0_0_2_17x0
      (any_drop_split _ _ 6 4 c_0_0_0_0_2_17x1
      (any_drop_split _ _ 10 4 c_0_0_0_0_2_17x2
      (any_drop_split _ _ 14 6 c_0_0_0_0_2_17x3
      (any_drop_split _ _ 20 4 c_0_0_0_0_2_17x4
      (any_drop_split _ _ 24 6 c_0_0_0_0_2_17x5
      (any_drop_split _ _ 30 6 c_0_0_0_0_2_17x6
      (any_drop_split _ _ 36 5 c_0_0_0_0_2_17x7
      (any_drop_split _ _ 41 8 c_0_0_0_0_2_17x8
      (any_drop_split _ _ 49 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 17] 49 4 n_0_0_0_0_2_17_49)
      (any_drop_split _ _ 50 5 c_0_0_0_0_2_17x10
      (c_0_0_0_0_2_17x11))))))))))))

theorem c_0_0_0_0_2_18x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 18])).drop 0).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_18x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 18])).drop 7).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_18x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 18])).drop 15).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_18x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 18])).drop 23).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_18x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 18])).drop 30).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_18x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 18])).drop 36).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_18x6 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 18])).drop 42).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_18 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 18]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 18] 4
    (any_drop_split _ _ 0 7 c_0_0_0_0_2_18x0
      (any_drop_split _ _ 7 8 c_0_0_0_0_2_18x1
      (any_drop_split _ _ 15 8 c_0_0_0_0_2_18x2
      (any_drop_split _ _ 23 7 c_0_0_0_0_2_18x3
      (any_drop_split _ _ 30 6 c_0_0_0_0_2_18x4
      (any_drop_split _ _ 36 6 c_0_0_0_0_2_18x5
      (c_0_0_0_0_2_18x6)))))))

theorem c_0_0_0_0_2_6x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 0).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 8).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 19).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 25).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 30).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 35).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 40).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 45).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 52).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 58).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 64).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 69).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 76).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 83).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_6x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6])).drop 88).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_6 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 6]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 6] 4
    (any_drop_split _ _ 0 8 c_0_0_0_0_2_6x0
      (any_drop_split _ _ 8 6 c_0_0_0_0_2_6x1
      (any_drop_split _ _ 14 5 c_0_0_0_0_2_6x2
      (any_drop_split _ _ 19 6 c_0_0_0_0_2_6x3
      (any_drop_split _ _ 25 5 c_0_0_0_0_2_6x4
      (any_drop_split _ _ 30 5 c_0_0_0_0_2_6x5
      (any_drop_split _ _ 35 5 c_0_0_0_0_2_6x6
      (any_drop_split _ _ 40 5 c_0_0_0_0_2_6x7
      (any_drop_split _ _ 45 7 c_0_0_0_0_2_6x8
      (any_drop_split _ _ 52 6 c_0_0_0_0_2_6x9
      (any_drop_split _ _ 58 6 c_0_0_0_0_2_6x10
      (any_drop_split _ _ 64 5 c_0_0_0_0_2_6x11
      (any_drop_split _ _ 69 7 c_0_0_0_0_2_6x12
      (any_drop_split _ _ 76 7 c_0_0_0_0_2_6x13
      (any_drop_split _ _ 83 5 c_0_0_0_0_2_6x14
      (c_0_0_0_0_2_6x15))))))))))))))))

theorem c_0_0_0_0_2_7x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 6).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 9).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 12).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 19).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 25).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 30).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 35).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 38).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 42).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 44).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 47).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 51).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 54).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 58).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 61).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 66).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 70).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 75).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 80).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 84).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 87).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_7x25 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7])).drop 89).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_7 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 7]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 7] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_2_7x0
      (any_drop_split _ _ 4 2 c_0_0_0_0_2_7x1
      (any_drop_split _ _ 6 3 c_0_0_0_0_2_7x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_2_7x3
      (any_drop_split _ _ 12 2 c_0_0_0_0_2_7x4
      (any_drop_split _ _ 14 5 c_0_0_0_0_2_7x5
      (any_drop_split _ _ 19 6 c_0_0_0_0_2_7x6
      (any_drop_split _ _ 25 5 c_0_0_0_0_2_7x7
      (any_drop_split _ _ 30 5 c_0_0_0_0_2_7x8
      (any_drop_split _ _ 35 3 c_0_0_0_0_2_7x9
      (any_drop_split _ _ 38 4 c_0_0_0_0_2_7x10
      (any_drop_split _ _ 42 2 c_0_0_0_0_2_7x11
      (any_drop_split _ _ 44 3 c_0_0_0_0_2_7x12
      (any_drop_split _ _ 47 4 c_0_0_0_0_2_7x13
      (any_drop_split _ _ 51 3 c_0_0_0_0_2_7x14
      (any_drop_split _ _ 54 4 c_0_0_0_0_2_7x15
      (any_drop_split _ _ 58 3 c_0_0_0_0_2_7x16
      (any_drop_split _ _ 61 4 c_0_0_0_0_2_7x17
      (any_drop_split _ _ 65 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 7] 65 4 n_0_0_0_0_2_7_65)
      (any_drop_split _ _ 66 4 c_0_0_0_0_2_7x19
      (any_drop_split _ _ 70 5 c_0_0_0_0_2_7x20
      (any_drop_split _ _ 75 5 c_0_0_0_0_2_7x21
      (any_drop_split _ _ 80 4 c_0_0_0_0_2_7x22
      (any_drop_split _ _ 84 3 c_0_0_0_0_2_7x23
      (any_drop_split _ _ 87 2 c_0_0_0_0_2_7x24
      (c_0_0_0_0_2_7x25))))))))))))))))))))))))))

theorem c_0_0_0_0_3_2x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 4).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 9).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 13).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 18).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 23).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 30).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 34).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 39).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 45).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 49).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 56).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 62).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_2x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 68).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_3_2 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2])).drop 70).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_2 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 2]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 2] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_3_2x0
      (any_drop_split _ _ 4 5 c_0_0_0_0_3_2x1
      (any_drop_split _ _ 9 4 c_0_0_0_0_3_2x2
      (any_drop_split _ _ 13 5 c_0_0_0_0_3_2x3
      (any_drop_split _ _ 18 5 c_0_0_0_0_3_2x4
      (any_drop_split _ _ 23 3 c_0_0_0_0_3_2x5
      (any_drop_split _ _ 26 4 c_0_0_0_0_3_2x6
      (any_drop_split _ _ 30 4 c_0_0_0_0_3_2x7
      (any_drop_split _ _ 34 5 c_0_0_0_0_3_2x8
      (any_drop_split _ _ 39 6 c_0_0_0_0_3_2x9
      (any_drop_split _ _ 45 4 c_0_0_0_0_3_2x10
      (any_drop_split _ _ 49 7 c_0_0_0_0_3_2x11
      (any_drop_split _ _ 56 6 c_0_0_0_0_3_2x12
      (any_drop_split _ _ 62 6 c_0_0_0_0_3_2x13
      (any_drop_split _ _ 68 1 c_0_0_0_0_3_2x14
      (any_drop_split _ _ 69 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 2] 69 4 n_0_0_0_0_3_2_69)
      (t_0_0_0_0_3_2)))))))))))))))))

theorem c_0_0_0_0_4_1x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 4).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 7).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 11).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 12).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 14).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 17).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 23).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 25).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 29).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 33).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 35).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 38).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_1x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1])).drop 40).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_1 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 1]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 1] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_4_1x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_4_1x1
      (any_drop_split _ _ 4 3 c_0_0_0_0_4_1x2
      (any_drop_split _ _ 7 4 c_0_0_0_0_4_1x3
      (any_drop_split _ _ 11 1 c_0_0_0_0_4_1x4
      (any_drop_split _ _ 12 2 c_0_0_0_0_4_1x5
      (any_drop_split _ _ 14 2 c_0_0_0_0_4_1x6
      (any_drop_split _ _ 16 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 4, 1] 16 4 n_0_0_0_0_4_1_16)
      (any_drop_split _ _ 17 6 c_0_0_0_0_4_1x8
      (any_drop_split _ _ 23 2 c_0_0_0_0_4_1x9
      (any_drop_split _ _ 25 4 c_0_0_0_0_4_1x10
      (any_drop_split _ _ 29 4 c_0_0_0_0_4_1x11
      (any_drop_split _ _ 33 2 c_0_0_0_0_4_1x12
      (any_drop_split _ _ 35 3 c_0_0_0_0_4_1x13
      (any_drop_split _ _ 38 2 c_0_0_0_0_4_1x14
      (c_0_0_0_0_4_1x15))))))))))))))))

end Zeros3

end PlaneGram

end Conway99
