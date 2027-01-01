module

public import Conway99.PlaneSearch.Zeros4C

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros4

open GramSearch

theorem c_0_0_0_0_0_0_15_12x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15, 12])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15_12x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15, 12])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15_12x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15, 12])).drop 26).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15_12x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15, 12])).drop 39).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_15_12 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15, 12]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 15, 12] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_15_12x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_0_15_12x1
      (any_drop_split _ _ 26 13 c_0_0_0_0_0_0_15_12x2
      (c_0_0_0_0_0_0_15_12x3))))

theorem c_0_0_0_0_0_0_9_36x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9, 36])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9_36x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9, 36])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_9_36 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9, 36]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 9, 36] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_0_9_36x0
      (c_0_0_0_0_0_0_9_36x1))

theorem c_0_0_0_0_0_1_15_65x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15, 65])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15_65x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15, 65])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15_65x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15, 65])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_15_65 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15, 65]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 15, 65] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_1_15_65x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_1_15_65x1
      (c_0_0_0_0_0_1_15_65x2)))

theorem c_0_0_0_0_0_1_16_63x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16, 63])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16_63x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16, 63])).drop 12).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16_63x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16, 63])).drop 24).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16_63x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16, 63])).drop 36).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_16_63 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16, 63]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 16, 63] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_1_16_63x0
      (any_drop_split _ _ 12 12 c_0_0_0_0_0_1_16_63x1
      (any_drop_split _ _ 24 12 c_0_0_0_0_0_1_16_63x2
      (c_0_0_0_0_0_1_16_63x3))))

theorem c_0_0_0_0_0_1_18_52x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18, 52])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18_52x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18, 52])).drop 12).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18_52x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18, 52])).drop 25).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_18_52 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18, 52]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 18, 52] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_1_18_52x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_0_1_18_52x1
      (c_0_0_0_0_0_1_18_52x2)))

theorem c_0_0_0_0_0_2_12_0x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12, 0])).drop 0).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12_0x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12, 0])).drop 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_12_0 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12, 0]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 12, 0] 2
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_2_12_0x0
      (c_0_0_0_0_0_2_12_0x1))

theorem c_0_0_0_0_0_2_12_56x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12, 56])).drop 0).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12_56x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12, 56])).drop 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_12_56 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12, 56]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 12, 56] 2
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_2_12_56x0
      (c_0_0_0_0_0_2_12_56x1))

theorem c_0_0_0_0_0_2_5_63x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5, 63])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5_63x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5, 63])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_5_63 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5, 63]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 5, 63] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_5_63x0
      (c_0_0_0_0_0_2_5_63x1))

theorem c_0_0_0_0_0_3_8_69x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8, 69])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8_69x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8, 69])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8_69x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8, 69])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_8_69 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8, 69]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 8, 69] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_8_69x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_8_69x1
      (c_0_0_0_0_0_3_8_69x2)))

theorem c_0_0_0_0_0_4_1_16x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1, 16])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1_16x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1, 16])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_1_16 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1, 16]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 1, 16] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_4_1_16x0
      (c_0_0_0_0_0_4_1_16x1))

theorem c_0_0_0_0_0_0_15x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 7).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 13).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 18).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 23).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 28).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 32).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 36).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 41).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 45).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 49).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 54).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 59).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 62).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_15x16 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15])).drop 64).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_15 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 15]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 15] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_15x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_0_15x1
      (any_drop_split _ _ 7 5 c_0_0_0_0_0_0_15x2
      (any_drop_split _ _ 12 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 15] 12 3 n_0_0_0_0_0_0_15_12)
      (any_drop_split _ _ 13 5 c_0_0_0_0_0_0_15x4
      (any_drop_split _ _ 18 5 c_0_0_0_0_0_0_15x5
      (any_drop_split _ _ 23 5 c_0_0_0_0_0_0_15x6
      (any_drop_split _ _ 28 4 c_0_0_0_0_0_0_15x7
      (any_drop_split _ _ 32 4 c_0_0_0_0_0_0_15x8
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_0_15x9
      (any_drop_split _ _ 41 4 c_0_0_0_0_0_0_15x10
      (any_drop_split _ _ 45 4 c_0_0_0_0_0_0_15x11
      (any_drop_split _ _ 49 5 c_0_0_0_0_0_0_15x12
      (any_drop_split _ _ 54 5 c_0_0_0_0_0_0_15x13
      (any_drop_split _ _ 59 3 c_0_0_0_0_0_0_15x14
      (any_drop_split _ _ 62 2 c_0_0_0_0_0_0_15x15
      (c_0_0_0_0_0_0_15x16)))))))))))))))))

theorem c_0_0_0_0_0_0_9x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 3).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 6).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 8).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 10).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 16).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 18).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 20).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 23).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 26).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 34).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_9x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9])).drop 37).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_9 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 9]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 9] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_9x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_0_9x1
      (any_drop_split _ _ 6 2 c_0_0_0_0_0_0_9x2
      (any_drop_split _ _ 8 2 c_0_0_0_0_0_0_9x3
      (any_drop_split _ _ 10 3 c_0_0_0_0_0_0_9x4
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_0_9x5
      (any_drop_split _ _ 16 2 c_0_0_0_0_0_0_9x6
      (any_drop_split _ _ 18 2 c_0_0_0_0_0_0_9x7
      (any_drop_split _ _ 20 3 c_0_0_0_0_0_0_9x8
      (any_drop_split _ _ 23 3 c_0_0_0_0_0_0_9x9
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_0_9x10
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_0_9x11
      (any_drop_split _ _ 34 2 c_0_0_0_0_0_0_9x12
      (any_drop_split _ _ 36 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 9] 36 3 n_0_0_0_0_0_0_9_36)
      (c_0_0_0_0_0_0_9x14)))))))))))))))

theorem c_0_0_0_0_0_1_15x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 0).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 7).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 14).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 19).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 23).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 27).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 31).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 34).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 38).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 44).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 50).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 55).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 60).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_15x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15])).drop 66).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_15 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 15]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 15] 3
    (any_drop_split _ _ 0 7 c_0_0_0_0_0_1_15x0
      (any_drop_split _ _ 7 7 c_0_0_0_0_0_1_15x1
      (any_drop_split _ _ 14 5 c_0_0_0_0_0_1_15x2
      (any_drop_split _ _ 19 4 c_0_0_0_0_0_1_15x3
      (any_drop_split _ _ 23 4 c_0_0_0_0_0_1_15x4
      (any_drop_split _ _ 27 4 c_0_0_0_0_0_1_15x5
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_1_15x6
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_1_15x7
      (any_drop_split _ _ 38 6 c_0_0_0_0_0_1_15x8
      (any_drop_split _ _ 44 6 c_0_0_0_0_0_1_15x9
      (any_drop_split _ _ 50 5 c_0_0_0_0_0_1_15x10
      (any_drop_split _ _ 55 5 c_0_0_0_0_0_1_15x11
      (any_drop_split _ _ 60 5 c_0_0_0_0_0_1_15x12
      (any_drop_split _ _ 65 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 15] 65 3 n_0_0_0_0_0_1_15_65)
      (c_0_0_0_0_0_1_15x14)))))))))))))))

theorem c_0_0_0_0_0_1_16x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 7).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 10).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 13).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 17).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 21).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 26).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 29).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 32).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 35).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 39).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 43).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 47).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 50).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 54).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 59).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 64).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_16x19 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16])).drop 68).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_16 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 16]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 16] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_1_16x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_1_16x1
      (any_drop_split _ _ 7 3 c_0_0_0_0_0_1_16x2
      (any_drop_split _ _ 10 3 c_0_0_0_0_0_1_16x3
      (any_drop_split _ _ 13 4 c_0_0_0_0_0_1_16x4
      (any_drop_split _ _ 17 4 c_0_0_0_0_0_1_16x5
      (any_drop_split _ _ 21 5 c_0_0_0_0_0_1_16x6
      (any_drop_split _ _ 26 3 c_0_0_0_0_0_1_16x7
      (any_drop_split _ _ 29 3 c_0_0_0_0_0_1_16x8
      (any_drop_split _ _ 32 3 c_0_0_0_0_0_1_16x9
      (any_drop_split _ _ 35 4 c_0_0_0_0_0_1_16x10
      (any_drop_split _ _ 39 4 c_0_0_0_0_0_1_16x11
      (any_drop_split _ _ 43 4 c_0_0_0_0_0_1_16x12
      (any_drop_split _ _ 47 3 c_0_0_0_0_0_1_16x13
      (any_drop_split _ _ 50 4 c_0_0_0_0_0_1_16x14
      (any_drop_split _ _ 54 5 c_0_0_0_0_0_1_16x15
      (any_drop_split _ _ 59 4 c_0_0_0_0_0_1_16x16
      (any_drop_split _ _ 63 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 16] 63 3 n_0_0_0_0_0_1_16_63)
      (any_drop_split _ _ 64 4 c_0_0_0_0_0_1_16x18
      (c_0_0_0_0_0_1_16x19))))))))))))))))))))

theorem c_0_0_0_0_0_1_18x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 4).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 8).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 11).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 16).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 20).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 30).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 33).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 40).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 44).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_18x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 48).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_1_18 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18])).drop 53).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_18 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 18]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 18] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_1_18x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_0_1_18x1
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_1_18x2
      (any_drop_split _ _ 11 5 c_0_0_0_0_0_1_18x3
      (any_drop_split _ _ 16 4 c_0_0_0_0_0_1_18x4
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_1_18x5
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_1_18x6
      (any_drop_split _ _ 30 3 c_0_0_0_0_0_1_18x7
      (any_drop_split _ _ 33 7 c_0_0_0_0_0_1_18x8
      (any_drop_split _ _ 40 4 c_0_0_0_0_0_1_18x9
      (any_drop_split _ _ 44 4 c_0_0_0_0_0_1_18x10
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_1_18x11
      (any_drop_split _ _ 52 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 18] 52 3 n_0_0_0_0_0_1_18_52)
      (t_0_0_0_0_0_1_18))))))))))))))

theorem c_0_0_0_0_0_1_5x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 0).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 9).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 16).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 22).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 29).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 37).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 41).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 48).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 56).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 63).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 67).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 70).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 74).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 79).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_5x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5])).drop 84).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_5 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 5]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 5] 3
    (any_drop_split _ _ 0 9 c_0_0_0_0_0_1_5x0
      (any_drop_split _ _ 9 7 c_0_0_0_0_0_1_5x1
      (any_drop_split _ _ 16 6 c_0_0_0_0_0_1_5x2
      (any_drop_split _ _ 22 7 c_0_0_0_0_0_1_5x3
      (any_drop_split _ _ 29 8 c_0_0_0_0_0_1_5x4
      (any_drop_split _ _ 37 4 c_0_0_0_0_0_1_5x5
      (any_drop_split _ _ 41 7 c_0_0_0_0_0_1_5x6
      (any_drop_split _ _ 48 8 c_0_0_0_0_0_1_5x7
      (any_drop_split _ _ 56 7 c_0_0_0_0_0_1_5x8
      (any_drop_split _ _ 63 4 c_0_0_0_0_0_1_5x9
      (any_drop_split _ _ 67 3 c_0_0_0_0_0_1_5x10
      (any_drop_split _ _ 70 4 c_0_0_0_0_0_1_5x11
      (any_drop_split _ _ 74 5 c_0_0_0_0_0_1_5x12
      (any_drop_split _ _ 79 5 c_0_0_0_0_0_1_5x13
      (c_0_0_0_0_0_1_5x14)))))))))))))))

theorem c_0_0_0_0_0_2_12x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 1).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 7).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 9).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 11).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 14).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 18).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 21).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 24).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 26).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 32).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 36).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 40).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 43).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 45).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 48).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 49).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 53).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 57).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 62).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 66).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 72).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 77).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 78).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x25 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 79).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x26 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 81).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x27 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 82).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x28 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12])).drop 83).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_12 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 12]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 12] 3
    (any_drop_split _ _ 0 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 12] 0 3 n_0_0_0_0_0_2_12_0)
      (any_drop_split _ _ 1 6 c_0_0_0_0_0_2_12x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_2_12x2
      (any_drop_split _ _ 9 2 c_0_0_0_0_0_2_12x3
      (any_drop_split _ _ 11 3 c_0_0_0_0_0_2_12x4
      (any_drop_split _ _ 14 4 c_0_0_0_0_0_2_12x5
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_2_12x6
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_2_12x7
      (any_drop_split _ _ 24 2 c_0_0_0_0_0_2_12x8
      (any_drop_split _ _ 26 6 c_0_0_0_0_0_2_12x9
      (any_drop_split _ _ 32 4 c_0_0_0_0_0_2_12x10
      (any_drop_split _ _ 36 4 c_0_0_0_0_0_2_12x11
      (any_drop_split _ _ 40 3 c_0_0_0_0_0_2_12x12
      (any_drop_split _ _ 43 2 c_0_0_0_0_0_2_12x13
      (any_drop_split _ _ 45 3 c_0_0_0_0_0_2_12x14
      (any_drop_split _ _ 48 1 c_0_0_0_0_0_2_12x15
      (any_drop_split _ _ 49 4 c_0_0_0_0_0_2_12x16
      (any_drop_split _ _ 53 3 c_0_0_0_0_0_2_12x17
      (any_drop_split _ _ 56 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 12] 56 3 n_0_0_0_0_0_2_12_56)
      (any_drop_split _ _ 57 5 c_0_0_0_0_0_2_12x19
      (any_drop_split _ _ 62 4 c_0_0_0_0_0_2_12x20
      (any_drop_split _ _ 66 6 c_0_0_0_0_0_2_12x21
      (any_drop_split _ _ 72 5 c_0_0_0_0_0_2_12x22
      (any_drop_split _ _ 77 1 c_0_0_0_0_0_2_12x23
      (any_drop_split _ _ 78 1 c_0_0_0_0_0_2_12x24
      (any_drop_split _ _ 79 2 c_0_0_0_0_0_2_12x25
      (any_drop_split _ _ 81 1 c_0_0_0_0_0_2_12x26
      (any_drop_split _ _ 82 1 c_0_0_0_0_0_2_12x27
      (c_0_0_0_0_0_2_12x28)))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_2_5x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 4).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 6).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 10).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 14).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 19).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 30).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 40).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 42).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 46).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 49).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 52).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 56).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 58).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 61).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 64).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 68).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 72).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 76).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 81).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 86).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 88).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_5x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_5 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 5]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 5] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_2_5x0
      (any_drop_split _ _ 4 2 c_0_0_0_0_0_2_5x1
      (any_drop_split _ _ 6 4 c_0_0_0_0_0_2_5x2
      (any_drop_split _ _ 10 4 c_0_0_0_0_0_2_5x3
      (any_drop_split _ _ 14 5 c_0_0_0_0_0_2_5x4
      (any_drop_split _ _ 19 6 c_0_0_0_0_0_2_5x5
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_2_5x6
      (any_drop_split _ _ 30 5 c_0_0_0_0_0_2_5x7
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_2_5x8
      (any_drop_split _ _ 40 2 c_0_0_0_0_0_2_5x9
      (any_drop_split _ _ 42 4 c_0_0_0_0_0_2_5x10
      (any_drop_split _ _ 46 3 c_0_0_0_0_0_2_5x11
      (any_drop_split _ _ 49 3 c_0_0_0_0_0_2_5x12
      (any_drop_split _ _ 52 4 c_0_0_0_0_0_2_5x13
      (any_drop_split _ _ 56 2 c_0_0_0_0_0_2_5x14
      (any_drop_split _ _ 58 3 c_0_0_0_0_0_2_5x15
      (any_drop_split _ _ 61 2 c_0_0_0_0_0_2_5x16
      (any_drop_split _ _ 63 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 5] 63 3 n_0_0_0_0_0_2_5_63)
      (any_drop_split _ _ 64 4 c_0_0_0_0_0_2_5x18
      (any_drop_split _ _ 68 4 c_0_0_0_0_0_2_5x19
      (any_drop_split _ _ 72 4 c_0_0_0_0_0_2_5x20
      (any_drop_split _ _ 76 5 c_0_0_0_0_0_2_5x21
      (any_drop_split _ _ 81 5 c_0_0_0_0_0_2_5x22
      (any_drop_split _ _ 86 2 c_0_0_0_0_0_2_5x23
      (any_drop_split _ _ 88 2 c_0_0_0_0_0_2_5x24
      (c_0_0_0_0_0_2_5x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_3_8x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 4).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 9).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 14).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 22).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 34).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 38).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 42).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 47).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 52).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 59).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_8x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 63).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_3_8 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8])).drop 70).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_8 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 8]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 8] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_3_8x0
      (any_drop_split _ _ 4 5 c_0_0_0_0_0_3_8x1
      (any_drop_split _ _ 9 5 c_0_0_0_0_0_3_8x2
      (any_drop_split _ _ 14 8 c_0_0_0_0_0_3_8x3
      (any_drop_split _ _ 22 3 c_0_0_0_0_0_3_8x4
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_3_8x5
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_3_8x6
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_3_8x7
      (any_drop_split _ _ 38 4 c_0_0_0_0_0_3_8x8
      (any_drop_split _ _ 42 5 c_0_0_0_0_0_3_8x9
      (any_drop_split _ _ 47 5 c_0_0_0_0_0_3_8x10
      (any_drop_split _ _ 52 7 c_0_0_0_0_0_3_8x11
      (any_drop_split _ _ 59 4 c_0_0_0_0_0_3_8x12
      (any_drop_split _ _ 63 6 c_0_0_0_0_0_3_8x13
      (any_drop_split _ _ 69 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 8] 69 3 n_0_0_0_0_0_3_8_69)
      (t_0_0_0_0_0_3_8))))))))))))))))

theorem c_0_0_0_0_0_4_1x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 2).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 7).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 11).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 12).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 15).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 17).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 23).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 27).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 37).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 39).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_1x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_1 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 1]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 1] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_4_1x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_4_1x1
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_4_1x2
      (any_drop_split _ _ 7 4 c_0_0_0_0_0_4_1x3
      (any_drop_split _ _ 11 1 c_0_0_0_0_0_4_1x4
      (any_drop_split _ _ 12 3 c_0_0_0_0_0_4_1x5
      (any_drop_split _ _ 15 1 c_0_0_0_0_0_4_1x6
      (any_drop_split _ _ 16 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 4, 1] 16 3 n_0_0_0_0_0_4_1_16)
      (any_drop_split _ _ 17 6 c_0_0_0_0_0_4_1x8
      (any_drop_split _ _ 23 4 c_0_0_0_0_0_4_1x9
      (any_drop_split _ _ 27 3 c_0_0_0_0_0_4_1x10
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_4_1x11
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_4_1x12
      (any_drop_split _ _ 37 2 c_0_0_0_0_0_4_1x13
      (any_drop_split _ _ 39 2 c_0_0_0_0_0_4_1x14
      (c_0_0_0_0_0_4_1x15))))))))))))))))

theorem c_0_0_0_0_0_4_2x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 2).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 5).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 8).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 16).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 24).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 28).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 33).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 36).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 39).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_2x11 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_2 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 2]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 2] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_4_2x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_0_4_2x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_0_4_2x2
      (any_drop_split _ _ 8 5 c_0_0_0_0_0_4_2x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_4_2x4
      (any_drop_split _ _ 16 8 c_0_0_0_0_0_4_2x5
      (any_drop_split _ _ 24 4 c_0_0_0_0_0_4_2x6
      (any_drop_split _ _ 28 5 c_0_0_0_0_0_4_2x7
      (any_drop_split _ _ 33 3 c_0_0_0_0_0_4_2x8
      (any_drop_split _ _ 36 3 c_0_0_0_0_0_4_2x9
      (any_drop_split _ _ 39 2 c_0_0_0_0_0_4_2x10
      (c_0_0_0_0_0_4_2x11))))))))))))

end Zeros4

end PlaneGram

end Conway99
