module

public import Conway99.PlaneSearch.Zeros2D

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros2

open GramSearch

theorem c_0_0_0_0_12_2x0 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 12, 2])).drop 0).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_12_2 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 12, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 12, 2] 4
    (c_0_0_0_0_12_2x0)

theorem c_0_0_0_0_15_12x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 15, 12])).drop 0).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_15_12x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 15, 12])).drop 17).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_15_12x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 15, 12])).drop 34).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_15_12 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 15, 12]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 15, 12] 4
    (any_drop_split _ _ 0 17 c_0_0_0_0_15_12x0
      (any_drop_split _ _ 17 17 c_0_0_0_0_15_12x1
      (c_0_0_0_0_15_12x2)))

theorem c_0_0_0_0_16_65x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 16, 65])).drop 0).take 27).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_16_65x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 16, 65])).drop 27).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_16_65 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 16, 65]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 16, 65] 4
    (any_drop_split _ _ 0 27 c_0_0_0_0_16_65x0
      (c_0_0_0_0_16_65x1))

theorem c_0_0_0_0_20_24x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 20, 24])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_20_24x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 20, 24])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_20_24 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 20, 24]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 20, 24] 4
    (any_drop_split _ _ 0 12 c_0_0_0_0_20_24x0
      (c_0_0_0_0_20_24x1))

theorem c_0_0_0_0_7_21x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 7, 21])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_7_21x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 7, 21])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_7_21 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 7, 21]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 7, 21] 4
    (any_drop_split _ _ 0 21 c_0_0_0_0_7_21x0
      (c_0_0_0_0_7_21x1))

theorem c_0_0_0_1_14_41x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 14, 41])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_14_41x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 14, 41])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_14_41 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 14, 41]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 14, 41] 4
    (any_drop_split _ _ 0 12 c_0_0_0_1_14_41x0
      (c_0_0_0_1_14_41x1))

theorem c_0_0_0_1_18_52x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 18, 52])).drop 0).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_18_52x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 18, 52])).drop 17).take 10).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_18_52x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 18, 52])).drop 27).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_18_52 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 18, 52]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 18, 52] 4
    (any_drop_split _ _ 0 17 c_0_0_0_1_18_52x0
      (any_drop_split _ _ 17 10 c_0_0_0_1_18_52x1
      (c_0_0_0_1_18_52x2)))

theorem c_0_0_0_3_8_69x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 8, 69])).drop 0).take 19).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_8_69x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 8, 69])).drop 19).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_8_69 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 8, 69]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 8, 69] 4
    (any_drop_split _ _ 0 19 c_0_0_0_3_8_69x0
      (c_0_0_0_3_8_69x1))

theorem c_0_0_0_0_12x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 3).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 7).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 11).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 14).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 17).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 19).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 21).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 22).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 25).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 32).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 36).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 42).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 45).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 48).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 51).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 54).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 55).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 58).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 60).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 65).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x22 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 68).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x23 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 70).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x24 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 75).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x25 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 82).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x26 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 84).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_12x27 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12])).drop 87).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_12 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 12]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 12] 5
    (any_drop_split _ _ 0 2 c_0_0_0_0_12x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 12] 2 5 n_0_0_0_0_12_2)
      (any_drop_split _ _ 3 4 c_0_0_0_0_12x2
      (any_drop_split _ _ 7 4 c_0_0_0_0_12x3
      (any_drop_split _ _ 11 3 c_0_0_0_0_12x4
      (any_drop_split _ _ 14 3 c_0_0_0_0_12x5
      (any_drop_split _ _ 17 2 c_0_0_0_0_12x6
      (any_drop_split _ _ 19 2 c_0_0_0_0_12x7
      (any_drop_split _ _ 21 1 c_0_0_0_0_12x8
      (any_drop_split _ _ 22 3 c_0_0_0_0_12x9
      (any_drop_split _ _ 25 7 c_0_0_0_0_12x10
      (any_drop_split _ _ 32 4 c_0_0_0_0_12x11
      (any_drop_split _ _ 36 6 c_0_0_0_0_12x12
      (any_drop_split _ _ 42 3 c_0_0_0_0_12x13
      (any_drop_split _ _ 45 3 c_0_0_0_0_12x14
      (any_drop_split _ _ 48 3 c_0_0_0_0_12x15
      (any_drop_split _ _ 51 3 c_0_0_0_0_12x16
      (any_drop_split _ _ 54 1 c_0_0_0_0_12x17
      (any_drop_split _ _ 55 3 c_0_0_0_0_12x18
      (any_drop_split _ _ 58 2 c_0_0_0_0_12x19
      (any_drop_split _ _ 60 5 c_0_0_0_0_12x20
      (any_drop_split _ _ 65 3 c_0_0_0_0_12x21
      (any_drop_split _ _ 68 2 c_0_0_0_0_12x22
      (any_drop_split _ _ 70 5 c_0_0_0_0_12x23
      (any_drop_split _ _ 75 7 c_0_0_0_0_12x24
      (any_drop_split _ _ 82 2 c_0_0_0_0_12x25
      (any_drop_split _ _ 84 3 c_0_0_0_0_12x26
      (c_0_0_0_0_12x27))))))))))))))))))))))))))))

theorem c_0_0_0_0_15x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 0).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 1).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 7).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 13).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 20).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 26).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 33).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 41).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 44).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 47).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 54).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 60).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x13 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15])).drop 64).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_15 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 15]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 15] 5
    (any_drop_split _ _ 0 1 c_0_0_0_0_15x0
      (any_drop_split _ _ 1 6 c_0_0_0_0_15x1
      (any_drop_split _ _ 7 5 c_0_0_0_0_15x2
      (any_drop_split _ _ 12 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 15] 12 5 n_0_0_0_0_15_12)
      (any_drop_split _ _ 13 7 c_0_0_0_0_15x4
      (any_drop_split _ _ 20 6 c_0_0_0_0_15x5
      (any_drop_split _ _ 26 7 c_0_0_0_0_15x6
      (any_drop_split _ _ 33 8 c_0_0_0_0_15x7
      (any_drop_split _ _ 41 3 c_0_0_0_0_15x8
      (any_drop_split _ _ 44 3 c_0_0_0_0_15x9
      (any_drop_split _ _ 47 7 c_0_0_0_0_15x10
      (any_drop_split _ _ 54 6 c_0_0_0_0_15x11
      (any_drop_split _ _ 60 4 c_0_0_0_0_15x12
      (c_0_0_0_0_15x13))))))))))))))

theorem c_0_0_0_0_16x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 0).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 6).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 14).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 20).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 28).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 33).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 39).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 45).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 50).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 56).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_16x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16])).drop 66).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_16 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 16]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 16] 5
    (any_drop_split _ _ 0 6 c_0_0_0_0_16x0
      (any_drop_split _ _ 6 8 c_0_0_0_0_16x1
      (any_drop_split _ _ 14 6 c_0_0_0_0_16x2
      (any_drop_split _ _ 20 8 c_0_0_0_0_16x3
      (any_drop_split _ _ 28 5 c_0_0_0_0_16x4
      (any_drop_split _ _ 33 6 c_0_0_0_0_16x5
      (any_drop_split _ _ 39 6 c_0_0_0_0_16x6
      (any_drop_split _ _ 45 5 c_0_0_0_0_16x7
      (any_drop_split _ _ 50 6 c_0_0_0_0_16x8
      (any_drop_split _ _ 56 9 c_0_0_0_0_16x9
      (any_drop_split _ _ 65 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 16] 65 5 n_0_0_0_0_16_65)
      (c_0_0_0_0_16x11))))))))))))

theorem c_0_0_0_0_18x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18])).drop 0).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_18x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18])).drop 7).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_18x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18])).drop 14).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_18x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18])).drop 21).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_18x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18])).drop 30).take 10).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_18x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18])).drop 40).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_18x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18])).drop 47).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_18x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18])).drop 54).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_18 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 18]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 18] 5
    (any_drop_split _ _ 0 7 c_0_0_0_0_18x0
      (any_drop_split _ _ 7 7 c_0_0_0_0_18x1
      (any_drop_split _ _ 14 7 c_0_0_0_0_18x2
      (any_drop_split _ _ 21 9 c_0_0_0_0_18x3
      (any_drop_split _ _ 30 10 c_0_0_0_0_18x4
      (any_drop_split _ _ 40 7 c_0_0_0_0_18x5
      (any_drop_split _ _ 47 7 c_0_0_0_0_18x6
      (c_0_0_0_0_18x7))))))))

theorem c_0_0_0_0_20x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 7).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 12).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 15).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 20).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 22).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 25).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 29).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 31).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 35).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_20x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20])).drop 41).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_20 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 20]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 20] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_20x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_20x1
      (any_drop_split _ _ 7 5 c_0_0_0_0_20x2
      (any_drop_split _ _ 12 3 c_0_0_0_0_20x3
      (any_drop_split _ _ 15 5 c_0_0_0_0_20x4
      (any_drop_split _ _ 20 2 c_0_0_0_0_20x5
      (any_drop_split _ _ 22 2 c_0_0_0_0_20x6
      (any_drop_split _ _ 24 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 20] 24 5 n_0_0_0_0_20_24)
      (any_drop_split _ _ 25 4 c_0_0_0_0_20x8
      (any_drop_split _ _ 29 2 c_0_0_0_0_20x9
      (any_drop_split _ _ 31 4 c_0_0_0_0_20x10
      (any_drop_split _ _ 35 6 c_0_0_0_0_20x11
      (c_0_0_0_0_20x12)))))))))))))

theorem c_0_0_0_0_7x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 0).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 3).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 7).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 11).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 15).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 22).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 30).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 36).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 41).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 46).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 48).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 52).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 55).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 59).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 67).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 73).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 80).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 84).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 87).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x20 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7])).drop 90).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_7 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 7]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 7] 5
    (any_drop_split _ _ 0 3 c_0_0_0_0_7x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_7x1
      (any_drop_split _ _ 7 4 c_0_0_0_0_7x2
      (any_drop_split _ _ 11 4 c_0_0_0_0_7x3
      (any_drop_split _ _ 15 6 c_0_0_0_0_7x4
      (any_drop_split _ _ 21 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 7] 21 5 n_0_0_0_0_7_21)
      (any_drop_split _ _ 22 8 c_0_0_0_0_7x6
      (any_drop_split _ _ 30 6 c_0_0_0_0_7x7
      (any_drop_split _ _ 36 5 c_0_0_0_0_7x8
      (any_drop_split _ _ 41 5 c_0_0_0_0_7x9
      (any_drop_split _ _ 46 2 c_0_0_0_0_7x10
      (any_drop_split _ _ 48 4 c_0_0_0_0_7x11
      (any_drop_split _ _ 52 3 c_0_0_0_0_7x12
      (any_drop_split _ _ 55 4 c_0_0_0_0_7x13
      (any_drop_split _ _ 59 8 c_0_0_0_0_7x14
      (any_drop_split _ _ 67 6 c_0_0_0_0_7x15
      (any_drop_split _ _ 73 7 c_0_0_0_0_7x16
      (any_drop_split _ _ 80 4 c_0_0_0_0_7x17
      (any_drop_split _ _ 84 3 c_0_0_0_0_7x18
      (any_drop_split _ _ 87 3 c_0_0_0_0_7x19
      (c_0_0_0_0_7x20)))))))))))))))))))))

theorem c_0_0_0_1_14x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 7).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 9).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 13).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 17).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 19).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 20).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 24).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 27).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 33).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_14x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 37).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_1_14 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14])).drop 42).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_14 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 14]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 14] 5
    (any_drop_split _ _ 0 4 c_0_0_0_1_14x0
      (any_drop_split _ _ 4 3 c_0_0_0_1_14x1
      (any_drop_split _ _ 7 2 c_0_0_0_1_14x2
      (any_drop_split _ _ 9 4 c_0_0_0_1_14x3
      (any_drop_split _ _ 13 4 c_0_0_0_1_14x4
      (any_drop_split _ _ 17 2 c_0_0_0_1_14x5
      (any_drop_split _ _ 19 1 c_0_0_0_1_14x6
      (any_drop_split _ _ 20 4 c_0_0_0_1_14x7
      (any_drop_split _ _ 24 3 c_0_0_0_1_14x8
      (any_drop_split _ _ 27 6 c_0_0_0_1_14x9
      (any_drop_split _ _ 33 4 c_0_0_0_1_14x10
      (any_drop_split _ _ 37 4 c_0_0_0_1_14x11
      (any_drop_split _ _ 41 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 14] 41 5 n_0_0_0_1_14_41)
      (t_0_0_0_1_14))))))))))))))

theorem c_0_0_0_1_18x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 0).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_18x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 7).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_18x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 15).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_18x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 20).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_18x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 21).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_18x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 28).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_18x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 32).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_18x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 40).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_18x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 47).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_1_18 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18])).drop 53).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_18 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 18]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 18] 5
    (any_drop_split _ _ 0 7 c_0_0_0_1_18x0
      (any_drop_split _ _ 7 8 c_0_0_0_1_18x1
      (any_drop_split _ _ 15 5 c_0_0_0_1_18x2
      (any_drop_split _ _ 20 1 c_0_0_0_1_18x3
      (any_drop_split _ _ 21 7 c_0_0_0_1_18x4
      (any_drop_split _ _ 28 4 c_0_0_0_1_18x5
      (any_drop_split _ _ 32 8 c_0_0_0_1_18x6
      (any_drop_split _ _ 40 7 c_0_0_0_1_18x7
      (any_drop_split _ _ 47 5 c_0_0_0_1_18x8
      (any_drop_split _ _ 52 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 18] 52 5 n_0_0_0_1_18_52)
      (t_0_0_0_1_18)))))))))))

theorem c_0_0_0_1_20x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20])).drop 0).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_20x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20])).drop 6).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_20x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20])).drop 11).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_20x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20])).drop 19).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_20x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20])).drop 25).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_20x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20])).drop 30).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_20x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20])).drop 36).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_20x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20])).drop 41).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_20 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 20]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 20] 5
    (any_drop_split _ _ 0 6 c_0_0_0_1_20x0
      (any_drop_split _ _ 6 5 c_0_0_0_1_20x1
      (any_drop_split _ _ 11 8 c_0_0_0_1_20x2
      (any_drop_split _ _ 19 6 c_0_0_0_1_20x3
      (any_drop_split _ _ 25 5 c_0_0_0_1_20x4
      (any_drop_split _ _ 30 6 c_0_0_0_1_20x5
      (any_drop_split _ _ 36 5 c_0_0_0_1_20x6
      (c_0_0_0_1_20x7))))))))

theorem c_0_0_0_1_5x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 0).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 9).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 18).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 25).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 32).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 40).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 48).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 57).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 64).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 70).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 76).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 83).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_5x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5])).drop 90).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_5 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 5]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 5] 5
    (any_drop_split _ _ 0 9 c_0_0_0_1_5x0
      (any_drop_split _ _ 9 9 c_0_0_0_1_5x1
      (any_drop_split _ _ 18 7 c_0_0_0_1_5x2
      (any_drop_split _ _ 25 7 c_0_0_0_1_5x3
      (any_drop_split _ _ 32 8 c_0_0_0_1_5x4
      (any_drop_split _ _ 40 8 c_0_0_0_1_5x5
      (any_drop_split _ _ 48 9 c_0_0_0_1_5x6
      (any_drop_split _ _ 57 7 c_0_0_0_1_5x7
      (any_drop_split _ _ 64 6 c_0_0_0_1_5x8
      (any_drop_split _ _ 70 6 c_0_0_0_1_5x9
      (any_drop_split _ _ 76 7 c_0_0_0_1_5x10
      (any_drop_split _ _ 83 7 c_0_0_0_1_5x11
      (c_0_0_0_1_5x12)))))))))))))

theorem c_0_0_0_2_11x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 4).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 10).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 13).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 17).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 21).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 26).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 30).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 36).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 41).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 44).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 48).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 53).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 57).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 61).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 65).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 69).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 75).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 82).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 87).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_11x20 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11])).drop 89).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_11 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 11]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 11] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_11x0
      (any_drop_split _ _ 4 6 c_0_0_0_2_11x1
      (any_drop_split _ _ 10 3 c_0_0_0_2_11x2
      (any_drop_split _ _ 13 4 c_0_0_0_2_11x3
      (any_drop_split _ _ 17 4 c_0_0_0_2_11x4
      (any_drop_split _ _ 21 5 c_0_0_0_2_11x5
      (any_drop_split _ _ 26 4 c_0_0_0_2_11x6
      (any_drop_split _ _ 30 6 c_0_0_0_2_11x7
      (any_drop_split _ _ 36 5 c_0_0_0_2_11x8
      (any_drop_split _ _ 41 3 c_0_0_0_2_11x9
      (any_drop_split _ _ 44 4 c_0_0_0_2_11x10
      (any_drop_split _ _ 48 5 c_0_0_0_2_11x11
      (any_drop_split _ _ 53 4 c_0_0_0_2_11x12
      (any_drop_split _ _ 57 4 c_0_0_0_2_11x13
      (any_drop_split _ _ 61 4 c_0_0_0_2_11x14
      (any_drop_split _ _ 65 4 c_0_0_0_2_11x15
      (any_drop_split _ _ 69 6 c_0_0_0_2_11x16
      (any_drop_split _ _ 75 7 c_0_0_0_2_11x17
      (any_drop_split _ _ 82 5 c_0_0_0_2_11x18
      (any_drop_split _ _ 87 2 c_0_0_0_2_11x19
      (c_0_0_0_2_11x20)))))))))))))))))))))

theorem c_0_0_0_3_8x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 0).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 7).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 13).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 18).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 24).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 29).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 34).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 42).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 49).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 57).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_8x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 66).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_3_8 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8])).drop 70).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_8 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 8]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 8] 5
    (any_drop_split _ _ 0 7 c_0_0_0_3_8x0
      (any_drop_split _ _ 7 6 c_0_0_0_3_8x1
      (any_drop_split _ _ 13 5 c_0_0_0_3_8x2
      (any_drop_split _ _ 18 6 c_0_0_0_3_8x3
      (any_drop_split _ _ 24 5 c_0_0_0_3_8x4
      (any_drop_split _ _ 29 5 c_0_0_0_3_8x5
      (any_drop_split _ _ 34 8 c_0_0_0_3_8x6
      (any_drop_split _ _ 42 7 c_0_0_0_3_8x7
      (any_drop_split _ _ 49 8 c_0_0_0_3_8x8
      (any_drop_split _ _ 57 9 c_0_0_0_3_8x9
      (any_drop_split _ _ 66 3 c_0_0_0_3_8x10
      (any_drop_split _ _ 69 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 8] 69 5 n_0_0_0_3_8_69)
      (t_0_0_0_3_8)))))))))))))

end Zeros2

end PlaneGram

end Conway99
