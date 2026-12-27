module

public import Conway99.PlaneSearch.Zeros3D

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros3

open GramSearch

theorem c_0_0_0_0_0_5_19x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5, 19])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5_19x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5, 19])).drop 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_5_19 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5, 19]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 5, 19] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_5_19x0
      (c_0_0_0_0_0_5_19x1))

theorem c_0_0_0_0_0_9_36x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9, 36])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9_36x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9, 36])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_9_36 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9, 36]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 9, 36] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_0_9_36x0
      (c_0_0_0_0_0_9_36x1))

theorem c_0_0_0_0_2_11_89x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11, 89])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11_89x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11, 89])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11_89x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11, 89])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_11_89 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11, 89]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 11, 89] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_2_11_89x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_2_11_89x1
      (c_0_0_0_0_2_11_89x2)))

theorem c_0_0_0_0_2_13_52x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13, 52])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13_52x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13, 52])).drop 12).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13_52x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13, 52])).drop 25).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_13_52 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13, 52]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 13, 52] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_2_13_52x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_2_13_52x1
      (c_0_0_0_0_2_13_52x2)))

theorem c_0_0_0_0_2_1_88x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1, 88])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1_88x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1, 88])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1_88x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1, 88])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_1_88 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1, 88]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 1, 88] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_2_1_88x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_2_1_88x1
      (c_0_0_0_0_2_1_88x2)))

theorem c_0_0_0_0_2_20_29x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20, 29])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20_29x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20, 29])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_20_29 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20, 29]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 20, 29] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_2_20_29x0
      (c_0_0_0_0_2_20_29x1))

theorem c_0_0_0_0_2_21_2x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21, 2])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21_2x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21, 2])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21_2x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21, 2])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_21_2 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21, 2]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 21, 2] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_2_21_2x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_2_21_2x1
      (c_0_0_0_0_2_21_2x2)))

theorem c_0_0_0_0_2_21_30x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21, 30])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21_30x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21, 30])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21_30x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21, 30])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_21_30 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21, 30]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 21, 30] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_2_21_30x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_2_21_30x1
      (c_0_0_0_0_2_21_30x2)))

theorem c_0_0_0_0_3_1_68x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1, 68])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1_68x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1, 68])).drop 13).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1_68x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1, 68])).drop 24).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1_68x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1, 68])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_1_68 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1, 68]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 1, 68] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_1_68x0
      (any_drop_split _ _ 13 11 c_0_0_0_0_3_1_68x1
      (any_drop_split _ _ 24 13 c_0_0_0_0_3_1_68x2
      (c_0_0_0_0_3_1_68x3))))

theorem c_0_0_0_0_3_8_69x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8, 69])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8_69x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8, 69])).drop 13).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8_69x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8, 69])).drop 24).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8_69x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8, 69])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_8_69 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8, 69]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 8, 69] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_8_69x0
      (any_drop_split _ _ 13 11 c_0_0_0_0_3_8_69x1
      (any_drop_split _ _ 24 13 c_0_0_0_0_3_8_69x2
      (c_0_0_0_0_3_8_69x3))))

theorem c_0_0_0_0_0_5x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 6).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 9).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 12).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 14).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 17).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 20).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 25).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 30).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 35).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 40).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 42).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 44).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 48).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 49).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 51).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 54).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 57).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 63).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 69).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 73).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 77).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 82).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 84).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 85).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_5x27 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5])).drop 88).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_5 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 5]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 5] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_5x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_5x1
      (any_drop_split _ _ 6 3 c_0_0_0_0_0_5x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_0_5x3
      (any_drop_split _ _ 12 2 c_0_0_0_0_0_5x4
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_5x5
      (any_drop_split _ _ 17 2 c_0_0_0_0_0_5x6
      (any_drop_split _ _ 19 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 5] 19 4 n_0_0_0_0_0_5_19)
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_5x8
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_5x9
      (any_drop_split _ _ 30 5 c_0_0_0_0_0_5x10
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_5x11
      (any_drop_split _ _ 40 2 c_0_0_0_0_0_5x12
      (any_drop_split _ _ 42 2 c_0_0_0_0_0_5x13
      (any_drop_split _ _ 44 4 c_0_0_0_0_0_5x14
      (any_drop_split _ _ 48 1 c_0_0_0_0_0_5x15
      (any_drop_split _ _ 49 2 c_0_0_0_0_0_5x16
      (any_drop_split _ _ 51 3 c_0_0_0_0_0_5x17
      (any_drop_split _ _ 54 3 c_0_0_0_0_0_5x18
      (any_drop_split _ _ 57 6 c_0_0_0_0_0_5x19
      (any_drop_split _ _ 63 6 c_0_0_0_0_0_5x20
      (any_drop_split _ _ 69 4 c_0_0_0_0_0_5x21
      (any_drop_split _ _ 73 4 c_0_0_0_0_0_5x22
      (any_drop_split _ _ 77 5 c_0_0_0_0_0_5x23
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_5x24
      (any_drop_split _ _ 84 1 c_0_0_0_0_0_5x25
      (any_drop_split _ _ 85 3 c_0_0_0_0_0_5x26
      (c_0_0_0_0_0_5x27))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_9x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 6).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 8).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 10).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 12).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 16).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 18).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 20).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 23).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 25).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 29).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 33).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 35).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_9x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9])).drop 37).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_9 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 9]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 9] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_9x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_9x1
      (any_drop_split _ _ 6 2 c_0_0_0_0_0_9x2
      (any_drop_split _ _ 8 2 c_0_0_0_0_0_9x3
      (any_drop_split _ _ 10 2 c_0_0_0_0_0_9x4
      (any_drop_split _ _ 12 4 c_0_0_0_0_0_9x5
      (any_drop_split _ _ 16 2 c_0_0_0_0_0_9x6
      (any_drop_split _ _ 18 2 c_0_0_0_0_0_9x7
      (any_drop_split _ _ 20 3 c_0_0_0_0_0_9x8
      (any_drop_split _ _ 23 2 c_0_0_0_0_0_9x9
      (any_drop_split _ _ 25 4 c_0_0_0_0_0_9x10
      (any_drop_split _ _ 29 4 c_0_0_0_0_0_9x11
      (any_drop_split _ _ 33 2 c_0_0_0_0_0_9x12
      (any_drop_split _ _ 35 1 c_0_0_0_0_0_9x13
      (any_drop_split _ _ 36 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 9] 36 4 n_0_0_0_0_0_9_36)
      (c_0_0_0_0_0_9x15))))))))))))))))

theorem c_0_0_0_0_1_5x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 0).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 9).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 16).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 21).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 28).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 37).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 41).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 48).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 55).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 63).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 67).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 70).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 73).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 78).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 82).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_5x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5])).drop 88).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_5 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 5]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 5] 4
    (any_drop_split _ _ 0 9 c_0_0_0_0_1_5x0
      (any_drop_split _ _ 9 7 c_0_0_0_0_1_5x1
      (any_drop_split _ _ 16 5 c_0_0_0_0_1_5x2
      (any_drop_split _ _ 21 7 c_0_0_0_0_1_5x3
      (any_drop_split _ _ 28 9 c_0_0_0_0_1_5x4
      (any_drop_split _ _ 37 4 c_0_0_0_0_1_5x5
      (any_drop_split _ _ 41 7 c_0_0_0_0_1_5x6
      (any_drop_split _ _ 48 7 c_0_0_0_0_1_5x7
      (any_drop_split _ _ 55 8 c_0_0_0_0_1_5x8
      (any_drop_split _ _ 63 4 c_0_0_0_0_1_5x9
      (any_drop_split _ _ 67 3 c_0_0_0_0_1_5x10
      (any_drop_split _ _ 70 3 c_0_0_0_0_1_5x11
      (any_drop_split _ _ 73 5 c_0_0_0_0_1_5x12
      (any_drop_split _ _ 78 4 c_0_0_0_0_1_5x13
      (any_drop_split _ _ 82 6 c_0_0_0_0_1_5x14
      (c_0_0_0_0_1_5x15))))))))))))))))

theorem c_0_0_0_0_2_1x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 4).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 8).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 12).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 14).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 17).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 21).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 23).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 28).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 32).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 34).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 36).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 38).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 43).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 44).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 48).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 52).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 56).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 58).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 61).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 63).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 65).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 69).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 74).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 79).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 85).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_1x27 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1])).drop 89).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_1 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 1]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 1] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_2_1x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_2_1x1
      (any_drop_split _ _ 8 4 c_0_0_0_0_2_1x2
      (any_drop_split _ _ 12 2 c_0_0_0_0_2_1x3
      (any_drop_split _ _ 14 3 c_0_0_0_0_2_1x4
      (any_drop_split _ _ 17 4 c_0_0_0_0_2_1x5
      (any_drop_split _ _ 21 2 c_0_0_0_0_2_1x6
      (any_drop_split _ _ 23 5 c_0_0_0_0_2_1x7
      (any_drop_split _ _ 28 4 c_0_0_0_0_2_1x8
      (any_drop_split _ _ 32 2 c_0_0_0_0_2_1x9
      (any_drop_split _ _ 34 2 c_0_0_0_0_2_1x10
      (any_drop_split _ _ 36 2 c_0_0_0_0_2_1x11
      (any_drop_split _ _ 38 5 c_0_0_0_0_2_1x12
      (any_drop_split _ _ 43 1 c_0_0_0_0_2_1x13
      (any_drop_split _ _ 44 4 c_0_0_0_0_2_1x14
      (any_drop_split _ _ 48 4 c_0_0_0_0_2_1x15
      (any_drop_split _ _ 52 4 c_0_0_0_0_2_1x16
      (any_drop_split _ _ 56 2 c_0_0_0_0_2_1x17
      (any_drop_split _ _ 58 3 c_0_0_0_0_2_1x18
      (any_drop_split _ _ 61 2 c_0_0_0_0_2_1x19
      (any_drop_split _ _ 63 2 c_0_0_0_0_2_1x20
      (any_drop_split _ _ 65 4 c_0_0_0_0_2_1x21
      (any_drop_split _ _ 69 5 c_0_0_0_0_2_1x22
      (any_drop_split _ _ 74 5 c_0_0_0_0_2_1x23
      (any_drop_split _ _ 79 6 c_0_0_0_0_2_1x24
      (any_drop_split _ _ 85 3 c_0_0_0_0_2_1x25
      (any_drop_split _ _ 88 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 1] 88 4 n_0_0_0_0_2_1_88)
      (c_0_0_0_0_2_1x27))))))))))))))))))))))))))))

theorem c_0_0_0_0_2_11x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 4).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 8).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 11).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 16).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 19).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 22).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 24).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 30).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 32).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 38).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 41).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 44).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 47).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 52).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 54).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 58).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 61).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 64).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 66).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 72).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 78).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 85).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_11x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 87).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_2_11 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_11 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 11]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 11] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_2_11x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_2_11x1
      (any_drop_split _ _ 8 3 c_0_0_0_0_2_11x2
      (any_drop_split _ _ 11 5 c_0_0_0_0_2_11x3
      (any_drop_split _ _ 16 3 c_0_0_0_0_2_11x4
      (any_drop_split _ _ 19 3 c_0_0_0_0_2_11x5
      (any_drop_split _ _ 22 2 c_0_0_0_0_2_11x6
      (any_drop_split _ _ 24 2 c_0_0_0_0_2_11x7
      (any_drop_split _ _ 26 4 c_0_0_0_0_2_11x8
      (any_drop_split _ _ 30 2 c_0_0_0_0_2_11x9
      (any_drop_split _ _ 32 2 c_0_0_0_0_2_11x10
      (any_drop_split _ _ 34 4 c_0_0_0_0_2_11x11
      (any_drop_split _ _ 38 3 c_0_0_0_0_2_11x12
      (any_drop_split _ _ 41 3 c_0_0_0_0_2_11x13
      (any_drop_split _ _ 44 3 c_0_0_0_0_2_11x14
      (any_drop_split _ _ 47 5 c_0_0_0_0_2_11x15
      (any_drop_split _ _ 52 2 c_0_0_0_0_2_11x16
      (any_drop_split _ _ 54 4 c_0_0_0_0_2_11x17
      (any_drop_split _ _ 58 3 c_0_0_0_0_2_11x18
      (any_drop_split _ _ 61 3 c_0_0_0_0_2_11x19
      (any_drop_split _ _ 64 2 c_0_0_0_0_2_11x20
      (any_drop_split _ _ 66 6 c_0_0_0_0_2_11x21
      (any_drop_split _ _ 72 6 c_0_0_0_0_2_11x22
      (any_drop_split _ _ 78 7 c_0_0_0_0_2_11x23
      (any_drop_split _ _ 85 2 c_0_0_0_0_2_11x24
      (any_drop_split _ _ 87 2 c_0_0_0_0_2_11x25
      (any_drop_split _ _ 89 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 11] 89 4 n_0_0_0_0_2_11_89)
      (t_0_0_0_0_2_11))))))))))))))))))))))))))))

theorem c_0_0_0_0_2_13x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 5).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 9).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 13).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 17).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 23).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 29).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 33).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 38).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 43).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 47).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 53).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_13x13 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13])).drop 59).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_13 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 13]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 13] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_2_13x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_2_13x1
      (any_drop_split _ _ 9 4 c_0_0_0_0_2_13x2
      (any_drop_split _ _ 13 4 c_0_0_0_0_2_13x3
      (any_drop_split _ _ 17 6 c_0_0_0_0_2_13x4
      (any_drop_split _ _ 23 6 c_0_0_0_0_2_13x5
      (any_drop_split _ _ 29 4 c_0_0_0_0_2_13x6
      (any_drop_split _ _ 33 5 c_0_0_0_0_2_13x7
      (any_drop_split _ _ 38 5 c_0_0_0_0_2_13x8
      (any_drop_split _ _ 43 4 c_0_0_0_0_2_13x9
      (any_drop_split _ _ 47 5 c_0_0_0_0_2_13x10
      (any_drop_split _ _ 52 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 13] 52 4 n_0_0_0_0_2_13_52)
      (any_drop_split _ _ 53 6 c_0_0_0_0_2_13x12
      (c_0_0_0_0_2_13x13))))))))))))))

theorem c_0_0_0_0_2_20x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 6).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 9).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 12).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 17).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 21).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 24).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 30).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 33).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 36).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 38).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_20x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_20 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 20]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 20] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_2_20x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_2_20x1
      (any_drop_split _ _ 4 2 c_0_0_0_0_2_20x2
      (any_drop_split _ _ 6 3 c_0_0_0_0_2_20x3
      (any_drop_split _ _ 9 3 c_0_0_0_0_2_20x4
      (any_drop_split _ _ 12 5 c_0_0_0_0_2_20x5
      (any_drop_split _ _ 17 2 c_0_0_0_0_2_20x6
      (any_drop_split _ _ 19 2 c_0_0_0_0_2_20x7
      (any_drop_split _ _ 21 3 c_0_0_0_0_2_20x8
      (any_drop_split _ _ 24 5 c_0_0_0_0_2_20x9
      (any_drop_split _ _ 29 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 20] 29 4 n_0_0_0_0_2_20_29)
      (any_drop_split _ _ 30 3 c_0_0_0_0_2_20x11
      (any_drop_split _ _ 33 3 c_0_0_0_0_2_20x12
      (any_drop_split _ _ 36 2 c_0_0_0_0_2_20x13
      (any_drop_split _ _ 38 3 c_0_0_0_0_2_20x14
      (c_0_0_0_0_2_20x15))))))))))))))))

theorem c_0_0_0_0_2_21x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 0).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 1).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 6).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 8).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 11).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 13).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 15).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 18).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 20).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 22).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 24).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 25).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 27).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 31).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_21x17 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21])).drop 32).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_21 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 21]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 21] 4
    (any_drop_split _ _ 0 1 c_0_0_0_0_2_21x0
      (any_drop_split _ _ 1 1 c_0_0_0_0_2_21x1
      (any_drop_split _ _ 2 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 21] 2 4 n_0_0_0_0_2_21_2)
      (any_drop_split _ _ 3 3 c_0_0_0_0_2_21x3
      (any_drop_split _ _ 6 2 c_0_0_0_0_2_21x4
      (any_drop_split _ _ 8 3 c_0_0_0_0_2_21x5
      (any_drop_split _ _ 11 2 c_0_0_0_0_2_21x6
      (any_drop_split _ _ 13 2 c_0_0_0_0_2_21x7
      (any_drop_split _ _ 15 3 c_0_0_0_0_2_21x8
      (any_drop_split _ _ 18 2 c_0_0_0_0_2_21x9
      (any_drop_split _ _ 20 2 c_0_0_0_0_2_21x10
      (any_drop_split _ _ 22 2 c_0_0_0_0_2_21x11
      (any_drop_split _ _ 24 1 c_0_0_0_0_2_21x12
      (any_drop_split _ _ 25 2 c_0_0_0_0_2_21x13
      (any_drop_split _ _ 27 3 c_0_0_0_0_2_21x14
      (any_drop_split _ _ 30 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 21] 30 4 n_0_0_0_0_2_21_30)
      (any_drop_split _ _ 31 1 c_0_0_0_0_2_21x16
      (c_0_0_0_0_2_21x17))))))))))))))))))

theorem c_0_0_0_0_3_1x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 0).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 7).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 11).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 15).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 19).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 22).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 25).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 28).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 33).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 37).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 42).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 47).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 53).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 60).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_1x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 64).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_3_1 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1])).drop 69).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_1 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 1]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 1] 4
    (any_drop_split _ _ 0 7 c_0_0_0_0_3_1x0
      (any_drop_split _ _ 7 4 c_0_0_0_0_3_1x1
      (any_drop_split _ _ 11 4 c_0_0_0_0_3_1x2
      (any_drop_split _ _ 15 4 c_0_0_0_0_3_1x3
      (any_drop_split _ _ 19 3 c_0_0_0_0_3_1x4
      (any_drop_split _ _ 22 3 c_0_0_0_0_3_1x5
      (any_drop_split _ _ 25 3 c_0_0_0_0_3_1x6
      (any_drop_split _ _ 28 5 c_0_0_0_0_3_1x7
      (any_drop_split _ _ 33 4 c_0_0_0_0_3_1x8
      (any_drop_split _ _ 37 5 c_0_0_0_0_3_1x9
      (any_drop_split _ _ 42 5 c_0_0_0_0_3_1x10
      (any_drop_split _ _ 47 6 c_0_0_0_0_3_1x11
      (any_drop_split _ _ 53 7 c_0_0_0_0_3_1x12
      (any_drop_split _ _ 60 4 c_0_0_0_0_3_1x13
      (any_drop_split _ _ 64 4 c_0_0_0_0_3_1x14
      (any_drop_split _ _ 68 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 1] 68 4 n_0_0_0_0_3_1_68)
      (t_0_0_0_0_3_1)))))))))))))))))

theorem c_0_0_0_0_3_8x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 4).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 9).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 14).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 22).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 25).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 29).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 38).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 42).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 47).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 51).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 58).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_8x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 63).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_3_8 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8])).drop 70).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_8 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 8]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 8] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_3_8x0
      (any_drop_split _ _ 4 5 c_0_0_0_0_3_8x1
      (any_drop_split _ _ 9 5 c_0_0_0_0_3_8x2
      (any_drop_split _ _ 14 8 c_0_0_0_0_3_8x3
      (any_drop_split _ _ 22 3 c_0_0_0_0_3_8x4
      (any_drop_split _ _ 25 4 c_0_0_0_0_3_8x5
      (any_drop_split _ _ 29 5 c_0_0_0_0_3_8x6
      (any_drop_split _ _ 34 4 c_0_0_0_0_3_8x7
      (any_drop_split _ _ 38 4 c_0_0_0_0_3_8x8
      (any_drop_split _ _ 42 5 c_0_0_0_0_3_8x9
      (any_drop_split _ _ 47 4 c_0_0_0_0_3_8x10
      (any_drop_split _ _ 51 7 c_0_0_0_0_3_8x11
      (any_drop_split _ _ 58 5 c_0_0_0_0_3_8x12
      (any_drop_split _ _ 63 6 c_0_0_0_0_3_8x13
      (any_drop_split _ _ 69 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 8] 69 4 n_0_0_0_0_3_8_69)
      (t_0_0_0_0_3_8))))))))))))))))

theorem c_0_0_0_0_4_6x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 4).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 7).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 16).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 18).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 24).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 27).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 38).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_6x12 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_6 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 6]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 6] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_4_6x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_4_6x1
      (any_drop_split _ _ 4 3 c_0_0_0_0_4_6x2
      (any_drop_split _ _ 7 6 c_0_0_0_0_4_6x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_4_6x4
      (any_drop_split _ _ 16 2 c_0_0_0_0_4_6x5
      (any_drop_split _ _ 18 6 c_0_0_0_0_4_6x6
      (any_drop_split _ _ 24 3 c_0_0_0_0_4_6x7
      (any_drop_split _ _ 27 7 c_0_0_0_0_4_6x8
      (any_drop_split _ _ 34 4 c_0_0_0_0_4_6x9
      (any_drop_split _ _ 38 1 c_0_0_0_0_4_6x10
      (any_drop_split _ _ 39 2 c_0_0_0_0_4_6x11
      (c_0_0_0_0_4_6x12)))))))))))))

end Zeros3

end PlaneGram

end Conway99
