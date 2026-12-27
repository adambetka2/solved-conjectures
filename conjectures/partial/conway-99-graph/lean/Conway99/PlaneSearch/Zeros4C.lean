module

public import Conway99.PlaneSearch.Zeros4A

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros4

open GramSearch

theorem c_0_0_0_0_0_0_19_25x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19, 25])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19_25x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19, 25])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_19_25 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19, 25]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 19, 25] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_19_25x0
      (c_0_0_0_0_0_0_19_25x1))

theorem c_0_0_0_0_0_0_19_3x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19, 3])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19_3x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19, 3])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_19_3 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19, 3]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 19, 3] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_19_3x0
      (c_0_0_0_0_0_0_19_3x1))

theorem c_0_0_0_0_0_0_20_24x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20, 24])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20_24x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20, 24])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_20_24 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20, 24]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 20, 24] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_0_20_24x0
      (c_0_0_0_0_0_0_20_24x1))

theorem c_0_0_0_0_0_1_12_58x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12, 58])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12_58x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12, 58])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_12_58 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12, 58]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 12, 58] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_1_12_58x0
      (c_0_0_0_0_0_1_12_58x1))

theorem c_0_0_0_0_0_2_0_2x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0, 2])).drop 0).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0_2x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0, 2])).drop 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_0_2 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0, 2]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 0, 2] 2
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_2_0_2x0
      (c_0_0_0_0_0_2_0_2x1))

theorem c_0_0_0_0_0_2_0_53x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0, 53])).drop 0).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0_53x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0, 53])).drop 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_0_53 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0, 53]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 0, 53] 2
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_2_0_53x0
      (c_0_0_0_0_0_2_0_53x1))

theorem c_0_0_0_0_0_2_15_63x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15, 63])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15_63x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15, 63])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15_63x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15, 63])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_15_63 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15, 63]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 15, 63] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_15_63x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_2_15_63x1
      (c_0_0_0_0_0_2_15_63x2)))

theorem c_0_0_0_0_0_4_3_7x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3, 7])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3_7x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3, 7])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_3_7 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3, 7]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 3, 7] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_4_3_7x0
      (c_0_0_0_0_0_4_3_7x1))

theorem c_0_0_0_0_0_4_8_0x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8, 0])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8_0x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8, 0])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_8_0 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8, 0]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 8, 0] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_4_8_0x0
      (c_0_0_0_0_0_4_8_0x1))

theorem c_0_0_0_0_0_4_8_33x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8, 33])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8_33x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8, 33])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_8_33 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8, 33]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 8, 33] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_4_8_33x0
      (c_0_0_0_0_0_4_8_33x1))

theorem c_0_0_0_0_0_0_19x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 2).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 4).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 6).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 7).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 9).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 11).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 13).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 15).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 17).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 20).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 21).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 22).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 24).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 26).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 28).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 31).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_19x19 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19])).drop 33).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_19 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 19]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 19] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_0_19x0
      (any_drop_split _ _ 2 1 c_0_0_0_0_0_0_19x1
      (any_drop_split _ _ 3 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 19] 3 3 n_0_0_0_0_0_0_19_3)
      (any_drop_split _ _ 4 2 c_0_0_0_0_0_0_19x3
      (any_drop_split _ _ 6 1 c_0_0_0_0_0_0_19x4
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_0_19x5
      (any_drop_split _ _ 9 2 c_0_0_0_0_0_0_19x6
      (any_drop_split _ _ 11 2 c_0_0_0_0_0_0_19x7
      (any_drop_split _ _ 13 2 c_0_0_0_0_0_0_19x8
      (any_drop_split _ _ 15 2 c_0_0_0_0_0_0_19x9
      (any_drop_split _ _ 17 3 c_0_0_0_0_0_0_19x10
      (any_drop_split _ _ 20 1 c_0_0_0_0_0_0_19x11
      (any_drop_split _ _ 21 1 c_0_0_0_0_0_0_19x12
      (any_drop_split _ _ 22 2 c_0_0_0_0_0_0_19x13
      (any_drop_split _ _ 24 1 c_0_0_0_0_0_0_19x14
      (any_drop_split _ _ 25 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 19] 25 3 n_0_0_0_0_0_0_19_25)
      (any_drop_split _ _ 26 2 c_0_0_0_0_0_0_19x16
      (any_drop_split _ _ 28 3 c_0_0_0_0_0_0_19x17
      (any_drop_split _ _ 31 2 c_0_0_0_0_0_0_19x18
      (c_0_0_0_0_0_0_19x19))))))))))))))))))))

theorem c_0_0_0_0_0_0_20x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 3).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 6).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 8).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 11).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 12).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 16).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 20).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 22).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 25).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 29).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 31).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 34).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_20x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20])).drop 38).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_20 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 20]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 20] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_20x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_0_20x1
      (any_drop_split _ _ 6 2 c_0_0_0_0_0_0_20x2
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_0_20x3
      (any_drop_split _ _ 11 1 c_0_0_0_0_0_0_20x4
      (any_drop_split _ _ 12 4 c_0_0_0_0_0_0_20x5
      (any_drop_split _ _ 16 4 c_0_0_0_0_0_0_20x6
      (any_drop_split _ _ 20 2 c_0_0_0_0_0_0_20x7
      (any_drop_split _ _ 22 2 c_0_0_0_0_0_0_20x8
      (any_drop_split _ _ 24 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 20] 24 3 n_0_0_0_0_0_0_20_24)
      (any_drop_split _ _ 25 4 c_0_0_0_0_0_0_20x10
      (any_drop_split _ _ 29 2 c_0_0_0_0_0_0_20x11
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_0_20x12
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_0_20x13
      (c_0_0_0_0_0_0_20x14)))))))))))))))

theorem c_0_0_0_0_0_0_6x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 0).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 8).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 15).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 20).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 25).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 33).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 39).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 45).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 53).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 60).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 67).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 72).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 79).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 83).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_6x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6])).drop 87).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_6 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 6]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 6] 3
    (any_drop_split _ _ 0 8 c_0_0_0_0_0_0_6x0
      (any_drop_split _ _ 8 7 c_0_0_0_0_0_0_6x1
      (any_drop_split _ _ 15 5 c_0_0_0_0_0_0_6x2
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_0_6x3
      (any_drop_split _ _ 25 8 c_0_0_0_0_0_0_6x4
      (any_drop_split _ _ 33 6 c_0_0_0_0_0_0_6x5
      (any_drop_split _ _ 39 6 c_0_0_0_0_0_0_6x6
      (any_drop_split _ _ 45 8 c_0_0_0_0_0_0_6x7
      (any_drop_split _ _ 53 7 c_0_0_0_0_0_0_6x8
      (any_drop_split _ _ 60 7 c_0_0_0_0_0_0_6x9
      (any_drop_split _ _ 67 5 c_0_0_0_0_0_0_6x10
      (any_drop_split _ _ 72 7 c_0_0_0_0_0_0_6x11
      (any_drop_split _ _ 79 4 c_0_0_0_0_0_0_6x12
      (any_drop_split _ _ 83 4 c_0_0_0_0_0_0_6x13
      (c_0_0_0_0_0_0_6x14)))))))))))))))

theorem c_0_0_0_0_0_1_11x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 0).take 10).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 10).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 17).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 24).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 31).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 37).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 40).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 48).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 55).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 61).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 67).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 74).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 81).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_11x13 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11])).drop 87).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_11 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 11]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 11] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_0_1_11x0
      (any_drop_split _ _ 10 7 c_0_0_0_0_0_1_11x1
      (any_drop_split _ _ 17 7 c_0_0_0_0_0_1_11x2
      (any_drop_split _ _ 24 7 c_0_0_0_0_0_1_11x3
      (any_drop_split _ _ 31 6 c_0_0_0_0_0_1_11x4
      (any_drop_split _ _ 37 3 c_0_0_0_0_0_1_11x5
      (any_drop_split _ _ 40 8 c_0_0_0_0_0_1_11x6
      (any_drop_split _ _ 48 7 c_0_0_0_0_0_1_11x7
      (any_drop_split _ _ 55 6 c_0_0_0_0_0_1_11x8
      (any_drop_split _ _ 61 6 c_0_0_0_0_0_1_11x9
      (any_drop_split _ _ 67 7 c_0_0_0_0_0_1_11x10
      (any_drop_split _ _ 74 7 c_0_0_0_0_0_1_11x11
      (any_drop_split _ _ 81 6 c_0_0_0_0_0_1_11x12
      (c_0_0_0_0_0_1_11x13))))))))))))))

theorem c_0_0_0_0_0_1_12x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 5).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 11).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 13).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 19).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 20).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 24).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 29).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 31).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 36).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 39).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 43).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 45).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 47).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 53).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 56).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 59).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 65).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 69).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 72).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 77).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 81).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 82).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 85).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_12x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12])).drop 89).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_12 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 12]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 12] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_1_12x0
      (any_drop_split _ _ 5 6 c_0_0_0_0_0_1_12x1
      (any_drop_split _ _ 11 2 c_0_0_0_0_0_1_12x2
      (any_drop_split _ _ 13 6 c_0_0_0_0_0_1_12x3
      (any_drop_split _ _ 19 1 c_0_0_0_0_0_1_12x4
      (any_drop_split _ _ 20 4 c_0_0_0_0_0_1_12x5
      (any_drop_split _ _ 24 5 c_0_0_0_0_0_1_12x6
      (any_drop_split _ _ 29 2 c_0_0_0_0_0_1_12x7
      (any_drop_split _ _ 31 5 c_0_0_0_0_0_1_12x8
      (any_drop_split _ _ 36 3 c_0_0_0_0_0_1_12x9
      (any_drop_split _ _ 39 4 c_0_0_0_0_0_1_12x10
      (any_drop_split _ _ 43 2 c_0_0_0_0_0_1_12x11
      (any_drop_split _ _ 45 2 c_0_0_0_0_0_1_12x12
      (any_drop_split _ _ 47 6 c_0_0_0_0_0_1_12x13
      (any_drop_split _ _ 53 3 c_0_0_0_0_0_1_12x14
      (any_drop_split _ _ 56 2 c_0_0_0_0_0_1_12x15
      (any_drop_split _ _ 58 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 12] 58 3 n_0_0_0_0_0_1_12_58)
      (any_drop_split _ _ 59 6 c_0_0_0_0_0_1_12x17
      (any_drop_split _ _ 65 4 c_0_0_0_0_0_1_12x18
      (any_drop_split _ _ 69 3 c_0_0_0_0_0_1_12x19
      (any_drop_split _ _ 72 5 c_0_0_0_0_0_1_12x20
      (any_drop_split _ _ 77 4 c_0_0_0_0_0_1_12x21
      (any_drop_split _ _ 81 1 c_0_0_0_0_0_1_12x22
      (any_drop_split _ _ 82 3 c_0_0_0_0_0_1_12x23
      (any_drop_split _ _ 85 4 c_0_0_0_0_0_1_12x24
      (c_0_0_0_0_0_1_12x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_1_9x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9])).drop 0).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_9x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9])).drop 7).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_9x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9])).drop 12).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_9x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9])).drop 18).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_9x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9])).drop 25).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_9x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9])).drop 29).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_9x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9])).drop 34).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_9x7 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9])).drop 39).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_9 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 9]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 9] 3
    (any_drop_split _ _ 0 7 c_0_0_0_0_0_1_9x0
      (any_drop_split _ _ 7 5 c_0_0_0_0_0_1_9x1
      (any_drop_split _ _ 12 6 c_0_0_0_0_0_1_9x2
      (any_drop_split _ _ 18 7 c_0_0_0_0_0_1_9x3
      (any_drop_split _ _ 25 4 c_0_0_0_0_0_1_9x4
      (any_drop_split _ _ 29 5 c_0_0_0_0_0_1_9x5
      (any_drop_split _ _ 34 5 c_0_0_0_0_0_1_9x6
      (c_0_0_0_0_0_1_9x7))))))))

theorem c_0_0_0_0_0_2_0x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 3).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 8).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 10).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 16).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 19).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 21).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 30).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 35).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 39).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 42).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 44).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 47).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 50).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 52).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 54).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 62).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 63).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 66).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 72).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 79).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x25 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 80).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x26 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 82).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x27 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 84).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x28 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 85).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_0x29 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0])).drop 86).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_0 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 0]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 0] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_2_0x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 0] 2 3 n_0_0_0_0_0_2_0_2)
      (any_drop_split _ _ 3 5 c_0_0_0_0_0_2_0x2
      (any_drop_split _ _ 8 2 c_0_0_0_0_0_2_0x3
      (any_drop_split _ _ 10 3 c_0_0_0_0_0_2_0x4
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_2_0x5
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_2_0x6
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_2_0x7
      (any_drop_split _ _ 21 4 c_0_0_0_0_0_2_0x8
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_2_0x9
      (any_drop_split _ _ 30 5 c_0_0_0_0_0_2_0x10
      (any_drop_split _ _ 35 4 c_0_0_0_0_0_2_0x11
      (any_drop_split _ _ 39 3 c_0_0_0_0_0_2_0x12
      (any_drop_split _ _ 42 2 c_0_0_0_0_0_2_0x13
      (any_drop_split _ _ 44 3 c_0_0_0_0_0_2_0x14
      (any_drop_split _ _ 47 3 c_0_0_0_0_0_2_0x15
      (any_drop_split _ _ 50 2 c_0_0_0_0_0_2_0x16
      (any_drop_split _ _ 52 1 c_0_0_0_0_0_2_0x17
      (any_drop_split _ _ 53 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 0] 53 3 n_0_0_0_0_0_2_0_53)
      (any_drop_split _ _ 54 8 c_0_0_0_0_0_2_0x19
      (any_drop_split _ _ 62 1 c_0_0_0_0_0_2_0x20
      (any_drop_split _ _ 63 3 c_0_0_0_0_0_2_0x21
      (any_drop_split _ _ 66 6 c_0_0_0_0_0_2_0x22
      (any_drop_split _ _ 72 7 c_0_0_0_0_0_2_0x23
      (any_drop_split _ _ 79 1 c_0_0_0_0_0_2_0x24
      (any_drop_split _ _ 80 2 c_0_0_0_0_0_2_0x25
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_2_0x26
      (any_drop_split _ _ 84 1 c_0_0_0_0_0_2_0x27
      (any_drop_split _ _ 85 1 c_0_0_0_0_0_2_0x28
      (c_0_0_0_0_0_2_0x29))))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_2_10x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 4).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 5).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 9).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 13).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 19).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 22).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 26).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 32).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 40).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 44).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 47).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 49).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 52).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 55).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 58).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 60).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 64).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 66).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 73).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 78).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 84).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 86).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 88).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_10x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_10 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 10]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 10] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_2_10x0
      (any_drop_split _ _ 4 1 c_0_0_0_0_0_2_10x1
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_2_10x2
      (any_drop_split _ _ 9 4 c_0_0_0_0_0_2_10x3
      (any_drop_split _ _ 13 6 c_0_0_0_0_0_2_10x4
      (any_drop_split _ _ 19 3 c_0_0_0_0_0_2_10x5
      (any_drop_split _ _ 22 4 c_0_0_0_0_0_2_10x6
      (any_drop_split _ _ 26 6 c_0_0_0_0_0_2_10x7
      (any_drop_split _ _ 32 3 c_0_0_0_0_0_2_10x8
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_2_10x9
      (any_drop_split _ _ 40 4 c_0_0_0_0_0_2_10x10
      (any_drop_split _ _ 44 3 c_0_0_0_0_0_2_10x11
      (any_drop_split _ _ 47 2 c_0_0_0_0_0_2_10x12
      (any_drop_split _ _ 49 3 c_0_0_0_0_0_2_10x13
      (any_drop_split _ _ 52 3 c_0_0_0_0_0_2_10x14
      (any_drop_split _ _ 55 3 c_0_0_0_0_0_2_10x15
      (any_drop_split _ _ 58 2 c_0_0_0_0_0_2_10x16
      (any_drop_split _ _ 60 4 c_0_0_0_0_0_2_10x17
      (any_drop_split _ _ 64 2 c_0_0_0_0_0_2_10x18
      (any_drop_split _ _ 66 7 c_0_0_0_0_0_2_10x19
      (any_drop_split _ _ 73 5 c_0_0_0_0_0_2_10x20
      (any_drop_split _ _ 78 6 c_0_0_0_0_0_2_10x21
      (any_drop_split _ _ 84 2 c_0_0_0_0_0_2_10x22
      (any_drop_split _ _ 86 2 c_0_0_0_0_0_2_10x23
      (any_drop_split _ _ 88 2 c_0_0_0_0_0_2_10x24
      (c_0_0_0_0_0_2_10x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_2_15x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 5).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 12).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 17).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 21).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 26).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 34).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 38).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 44).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 50).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 54).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 58).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 64).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_15x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15])).drop 69).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_15 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 15]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 15] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_2_15x0
      (any_drop_split _ _ 5 7 c_0_0_0_0_0_2_15x1
      (any_drop_split _ _ 12 5 c_0_0_0_0_0_2_15x2
      (any_drop_split _ _ 17 4 c_0_0_0_0_0_2_15x3
      (any_drop_split _ _ 21 5 c_0_0_0_0_0_2_15x4
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_2_15x5
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_2_15x6
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_2_15x7
      (any_drop_split _ _ 38 6 c_0_0_0_0_0_2_15x8
      (any_drop_split _ _ 44 6 c_0_0_0_0_0_2_15x9
      (any_drop_split _ _ 50 4 c_0_0_0_0_0_2_15x10
      (any_drop_split _ _ 54 4 c_0_0_0_0_0_2_15x11
      (any_drop_split _ _ 58 5 c_0_0_0_0_0_2_15x12
      (any_drop_split _ _ 63 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 15] 63 3 n_0_0_0_0_0_2_15_63)
      (any_drop_split _ _ 64 5 c_0_0_0_0_0_2_15x14
      (c_0_0_0_0_0_2_15x15))))))))))))))))

theorem c_0_0_0_0_0_2_18x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 18])).drop 0).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_18x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 18])).drop 7).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_18x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 18])).drop 15).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_18x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 18])).drop 23).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_18x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 18])).drop 30).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_18x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 18])).drop 36).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_18x6 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 18])).drop 42).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_18 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 18]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 18] 3
    (any_drop_split _ _ 0 7 c_0_0_0_0_0_2_18x0
      (any_drop_split _ _ 7 8 c_0_0_0_0_0_2_18x1
      (any_drop_split _ _ 15 8 c_0_0_0_0_0_2_18x2
      (any_drop_split _ _ 23 7 c_0_0_0_0_0_2_18x3
      (any_drop_split _ _ 30 6 c_0_0_0_0_0_2_18x4
      (any_drop_split _ _ 36 6 c_0_0_0_0_0_2_18x5
      (c_0_0_0_0_0_2_18x6)))))))

theorem c_0_0_0_0_0_4_3x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 2).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 3).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 6).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 8).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 11).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 14).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 17).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 23).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 27).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 31).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 37).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 39).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_3x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_3 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 3]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 3] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_4_3x0
      (any_drop_split _ _ 2 1 c_0_0_0_0_0_4_3x1
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_4_3x2
      (any_drop_split _ _ 6 1 c_0_0_0_0_0_4_3x3
      (any_drop_split _ _ 7 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 4, 3] 7 3 n_0_0_0_0_0_4_3_7)
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_4_3x5
      (any_drop_split _ _ 11 3 c_0_0_0_0_0_4_3x6
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_4_3x7
      (any_drop_split _ _ 17 6 c_0_0_0_0_0_4_3x8
      (any_drop_split _ _ 23 4 c_0_0_0_0_0_4_3x9
      (any_drop_split _ _ 27 4 c_0_0_0_0_0_4_3x10
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_4_3x11
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_4_3x12
      (any_drop_split _ _ 37 2 c_0_0_0_0_0_4_3x13
      (any_drop_split _ _ 39 2 c_0_0_0_0_0_4_3x14
      (c_0_0_0_0_0_4_3x15))))))))))))))))

theorem c_0_0_0_0_0_4_8x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 1).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 4).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 6).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 8).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 9).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 11).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 13).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 15).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 17).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 19).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 22).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 24).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 25).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 27).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 29).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_8x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 31).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_4_8 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8])).drop 34).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_8 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 8]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 8] 3
    (any_drop_split _ _ 0 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 4, 8] 0 3 n_0_0_0_0_0_4_8_0)
      (any_drop_split _ _ 1 3 c_0_0_0_0_0_4_8x1
      (any_drop_split _ _ 4 2 c_0_0_0_0_0_4_8x2
      (any_drop_split _ _ 6 2 c_0_0_0_0_0_4_8x3
      (any_drop_split _ _ 8 1 c_0_0_0_0_0_4_8x4
      (any_drop_split _ _ 9 2 c_0_0_0_0_0_4_8x5
      (any_drop_split _ _ 11 2 c_0_0_0_0_0_4_8x6
      (any_drop_split _ _ 13 2 c_0_0_0_0_0_4_8x7
      (any_drop_split _ _ 15 2 c_0_0_0_0_0_4_8x8
      (any_drop_split _ _ 17 2 c_0_0_0_0_0_4_8x9
      (any_drop_split _ _ 19 3 c_0_0_0_0_0_4_8x10
      (any_drop_split _ _ 22 2 c_0_0_0_0_0_4_8x11
      (any_drop_split _ _ 24 1 c_0_0_0_0_0_4_8x12
      (any_drop_split _ _ 25 2 c_0_0_0_0_0_4_8x13
      (any_drop_split _ _ 27 2 c_0_0_0_0_0_4_8x14
      (any_drop_split _ _ 29 2 c_0_0_0_0_0_4_8x15
      (any_drop_split _ _ 31 2 c_0_0_0_0_0_4_8x16
      (any_drop_split _ _ 33 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 4, 8] 33 3 n_0_0_0_0_0_4_8_33)
      (t_0_0_0_0_0_4_8)))))))))))))))))))

end Zeros4

end PlaneGram

end Conway99
