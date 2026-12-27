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

theorem c_0_0_0_0_2_12_13x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12, 13])).drop 0).take 20).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12_13x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12, 13])).drop 20).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_12_13 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12, 13]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 2, 12, 13] 3
    (any_drop_split _ _ 0 20 c_0_0_0_0_2_12_13x0
      (c_0_0_0_0_2_12_13x1))

theorem c_0_0_0_0_2_12_4x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12, 4])).drop 0).take 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12_4x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12, 4])).drop 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_12_4 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 2, 12, 4] 3
    (any_drop_split _ _ 0 21 c_0_0_0_0_2_12_4x0
      (c_0_0_0_0_2_12_4x1))

theorem c_0_0_0_0_2_41_13x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41, 13])).drop 0).take 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_41_13x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41, 13])).drop 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_41_13 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41, 13]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 2, 41, 13] 3
    (any_drop_split _ _ 0 18 c_0_0_0_0_2_41_13x0
      (c_0_0_0_0_2_41_13x1))

theorem c_0_0_0_0_2_41_4x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41, 4])).drop 0).take 20).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_41_4x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41, 4])).drop 20).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_41_4 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 2, 41, 4] 3
    (any_drop_split _ _ 0 20 c_0_0_0_0_2_41_4x0
      (c_0_0_0_0_2_41_4x1))

theorem c_0_0_0_0_17_63x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 17, 63])).drop 0).take 26).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_17_63x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 17, 63])).drop 26).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_17_63 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 17, 63]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 17, 63] 4
    (any_drop_split _ _ 0 26 c_0_0_0_0_17_63x0
      (c_0_0_0_0_17_63x1))

theorem c_0_0_0_0_2_12x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12])).drop 0).take 4).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x2 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12])).drop 5).take 8).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_12x4 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12])).drop 14).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_12 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 12]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 2, 12] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_2_12x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 2, 12] 4 4 n_0_0_0_0_2_12_4)
      (any_drop_split _ _ 5 8 c_0_0_0_0_2_12x2
      (any_drop_split _ _ 13 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 2, 12] 13 4 n_0_0_0_0_2_12_13)
      (c_0_0_0_0_2_12x4)))))

theorem c_0_0_0_0_2_41x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41])).drop 0).take 4).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_41x2 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41])).drop 5).take 8).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_41x4 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41])).drop 14).take 11).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_41x5 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41])).drop 25).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_41 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 2, 41]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 2, 41] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_2_41x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 2, 41] 4 4 n_0_0_0_0_2_41_4)
      (any_drop_split _ _ 5 8 c_0_0_0_0_2_41x2
      (any_drop_split _ _ 13 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 2, 41] 13 4 n_0_0_0_0_2_41_13)
      (any_drop_split _ _ 14 11 c_0_0_0_0_2_41x4
      (c_0_0_0_0_2_41x5))))))

theorem c_0_0_0_0_4_16x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 4, 16])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_16x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 4, 16])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_16 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 4, 16]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 4, 16] 4
    (any_drop_split _ _ 0 21 c_0_0_0_0_4_16x0
      (c_0_0_0_0_4_16x1))

theorem c_0_0_0_2_16_58x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 16, 58])).drop 0).take 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_16_58x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 16, 58])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_16_58 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 16, 58]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 16, 58] 4
    (any_drop_split _ _ 0 18 c_0_0_0_2_16_58x0
      (c_0_0_0_2_16_58x1))

theorem c_0_0_0_2_5_63x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 5, 63])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_5_63x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 5, 63])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_5_63 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 5, 63]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 5, 63] 4
    (any_drop_split _ _ 0 21 c_0_0_0_2_5_63x0
      (c_0_0_0_2_5_63x1))

theorem c_0_0_0_3_4_68x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 4, 68])).drop 0).take 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_4_68x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 4, 68])).drop 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_4_68 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 4, 68]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 4, 68] 4
    (any_drop_split _ _ 0 23 c_0_0_0_3_4_68x0
      (c_0_0_0_3_4_68x1))

theorem c_0_0_0_4_3_7x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 3, 7])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_4_3_7x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 3, 7])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_4_3_7 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 3, 7]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 3, 7] 4
    (any_drop_split _ _ 0 12 c_0_0_0_4_3_7x0
      (c_0_0_0_4_3_7x1))

theorem c_0_0_0_0_17x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 0).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 6).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 15).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 21).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 28).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 33).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 41).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 47).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 50).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 53).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 58).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_17x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17])).drop 64).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_17 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 17]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 17] 5
    (any_drop_split _ _ 0 6 c_0_0_0_0_17x0
      (any_drop_split _ _ 6 9 c_0_0_0_0_17x1
      (any_drop_split _ _ 15 6 c_0_0_0_0_17x2
      (any_drop_split _ _ 21 7 c_0_0_0_0_17x3
      (any_drop_split _ _ 28 5 c_0_0_0_0_17x4
      (any_drop_split _ _ 33 8 c_0_0_0_0_17x5
      (any_drop_split _ _ 41 6 c_0_0_0_0_17x6
      (any_drop_split _ _ 47 3 c_0_0_0_0_17x7
      (any_drop_split _ _ 50 3 c_0_0_0_0_17x8
      (any_drop_split _ _ 53 5 c_0_0_0_0_17x9
      (any_drop_split _ _ 58 5 c_0_0_0_0_17x10
      (any_drop_split _ _ 63 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 17] 63 5 n_0_0_0_0_17_63)
      (c_0_0_0_0_17x12)))))))))))))

theorem c_0_0_0_0_2x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 7).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 13).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 18).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 21).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 23).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 29).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 33).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 37).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 40).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 42).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 49).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 52).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 55).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 61).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 65).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 74).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 79).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 81).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x22 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 83).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_2x23 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2])).drop 85).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_2 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_2x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_2x1
      (any_drop_split _ _ 7 5 c_0_0_0_0_2x2
      (any_drop_split _ _ 12 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 2] 12 5 n_0_0_0_0_2_12)
      (any_drop_split _ _ 13 5 c_0_0_0_0_2x4
      (any_drop_split _ _ 18 3 c_0_0_0_0_2x5
      (any_drop_split _ _ 21 2 c_0_0_0_0_2x6
      (any_drop_split _ _ 23 6 c_0_0_0_0_2x7
      (any_drop_split _ _ 29 4 c_0_0_0_0_2x8
      (any_drop_split _ _ 33 4 c_0_0_0_0_2x9
      (any_drop_split _ _ 37 3 c_0_0_0_0_2x10
      (any_drop_split _ _ 40 1 c_0_0_0_0_2x11
      (any_drop_split _ _ 41 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 2] 41 5 n_0_0_0_0_2_41)
      (any_drop_split _ _ 42 7 c_0_0_0_0_2x13
      (any_drop_split _ _ 49 3 c_0_0_0_0_2x14
      (any_drop_split _ _ 52 3 c_0_0_0_0_2x15
      (any_drop_split _ _ 55 6 c_0_0_0_0_2x16
      (any_drop_split _ _ 61 4 c_0_0_0_0_2x17
      (any_drop_split _ _ 65 9 c_0_0_0_0_2x18
      (any_drop_split _ _ 74 5 c_0_0_0_0_2x19
      (any_drop_split _ _ 79 2 c_0_0_0_0_2x20
      (any_drop_split _ _ 81 2 c_0_0_0_0_2x21
      (any_drop_split _ _ 83 2 c_0_0_0_0_2x22
      (c_0_0_0_0_2x23))))))))))))))))))))))))

theorem c_0_0_0_0_4x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 2).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 5).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 7).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 8).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 9).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 14).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 17).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 19).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 21).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 24).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 28).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_4x13 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4])).drop 32).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_4 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 4] 5
    (any_drop_split _ _ 0 2 c_0_0_0_0_4x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_4x1
      (any_drop_split _ _ 5 2 c_0_0_0_0_4x2
      (any_drop_split _ _ 7 1 c_0_0_0_0_4x3
      (any_drop_split _ _ 8 1 c_0_0_0_0_4x4
      (any_drop_split _ _ 9 5 c_0_0_0_0_4x5
      (any_drop_split _ _ 14 2 c_0_0_0_0_4x6
      (any_drop_split _ _ 16 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 4] 16 5 n_0_0_0_0_4_16)
      (any_drop_split _ _ 17 2 c_0_0_0_0_4x8
      (any_drop_split _ _ 19 2 c_0_0_0_0_4x9
      (any_drop_split _ _ 21 3 c_0_0_0_0_4x10
      (any_drop_split _ _ 24 4 c_0_0_0_0_4x11
      (any_drop_split _ _ 28 4 c_0_0_0_0_4x12
      (c_0_0_0_0_4x13))))))))))))))

theorem c_0_0_0_0_6x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 8).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 16).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 22).take 10).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 32).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 40).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 47).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 56).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 64).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 72).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 81).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_6x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6])).drop 86).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_6 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 6]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 6] 5
    (any_drop_split _ _ 0 8 c_0_0_0_0_6x0
      (any_drop_split _ _ 8 8 c_0_0_0_0_6x1
      (any_drop_split _ _ 16 6 c_0_0_0_0_6x2
      (any_drop_split _ _ 22 10 c_0_0_0_0_6x3
      (any_drop_split _ _ 32 8 c_0_0_0_0_6x4
      (any_drop_split _ _ 40 7 c_0_0_0_0_6x5
      (any_drop_split _ _ 47 9 c_0_0_0_0_6x6
      (any_drop_split _ _ 56 8 c_0_0_0_0_6x7
      (any_drop_split _ _ 64 8 c_0_0_0_0_6x8
      (any_drop_split _ _ 72 9 c_0_0_0_0_6x9
      (any_drop_split _ _ 81 5 c_0_0_0_0_6x10
      (c_0_0_0_0_6x11))))))))))))

theorem c_0_0_0_1_6x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 0).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 5).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 12).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 17).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 21).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 28).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 36).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 40).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 41).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 47).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 53).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 58).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 63).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 67).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 73).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 74).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 79).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 80).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 85).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_6x19 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6])).drop 90).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_6 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 6]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 6] 5
    (any_drop_split _ _ 0 5 c_0_0_0_1_6x0
      (any_drop_split _ _ 5 7 c_0_0_0_1_6x1
      (any_drop_split _ _ 12 5 c_0_0_0_1_6x2
      (any_drop_split _ _ 17 4 c_0_0_0_1_6x3
      (any_drop_split _ _ 21 7 c_0_0_0_1_6x4
      (any_drop_split _ _ 28 8 c_0_0_0_1_6x5
      (any_drop_split _ _ 36 4 c_0_0_0_1_6x6
      (any_drop_split _ _ 40 1 c_0_0_0_1_6x7
      (any_drop_split _ _ 41 6 c_0_0_0_1_6x8
      (any_drop_split _ _ 47 6 c_0_0_0_1_6x9
      (any_drop_split _ _ 53 5 c_0_0_0_1_6x10
      (any_drop_split _ _ 58 5 c_0_0_0_1_6x11
      (any_drop_split _ _ 63 4 c_0_0_0_1_6x12
      (any_drop_split _ _ 67 6 c_0_0_0_1_6x13
      (any_drop_split _ _ 73 1 c_0_0_0_1_6x14
      (any_drop_split _ _ 74 5 c_0_0_0_1_6x15
      (any_drop_split _ _ 79 1 c_0_0_0_1_6x16
      (any_drop_split _ _ 80 5 c_0_0_0_1_6x17
      (any_drop_split _ _ 85 5 c_0_0_0_1_6x18
      (c_0_0_0_1_6x19))))))))))))))))))))

theorem c_0_0_0_2_16x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 8).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 13).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 19).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 26).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 32).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 37).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 43).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 49).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 57).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_16x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16])).drop 59).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_16 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 16]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 16] 5
    (any_drop_split _ _ 0 8 c_0_0_0_2_16x0
      (any_drop_split _ _ 8 5 c_0_0_0_2_16x1
      (any_drop_split _ _ 13 6 c_0_0_0_2_16x2
      (any_drop_split _ _ 19 7 c_0_0_0_2_16x3
      (any_drop_split _ _ 26 6 c_0_0_0_2_16x4
      (any_drop_split _ _ 32 5 c_0_0_0_2_16x5
      (any_drop_split _ _ 37 6 c_0_0_0_2_16x6
      (any_drop_split _ _ 43 6 c_0_0_0_2_16x7
      (any_drop_split _ _ 49 8 c_0_0_0_2_16x8
      (any_drop_split _ _ 57 1 c_0_0_0_2_16x9
      (any_drop_split _ _ 58 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 16] 58 5 n_0_0_0_2_16_58)
      (c_0_0_0_2_16x11))))))))))))

theorem c_0_0_0_2_19x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_19x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 4).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_19x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 10).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_19x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 16).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_19x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 20).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_19x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 25).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_19x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 31).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_19x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 36).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_19x8 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19])).drop 40).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_19 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 19]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 19] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_19x0
      (any_drop_split _ _ 4 6 c_0_0_0_2_19x1
      (any_drop_split _ _ 10 6 c_0_0_0_2_19x2
      (any_drop_split _ _ 16 4 c_0_0_0_2_19x3
      (any_drop_split _ _ 20 5 c_0_0_0_2_19x4
      (any_drop_split _ _ 25 6 c_0_0_0_2_19x5
      (any_drop_split _ _ 31 5 c_0_0_0_2_19x6
      (any_drop_split _ _ 36 4 c_0_0_0_2_19x7
      (c_0_0_0_2_19x8)))))))))

theorem c_0_0_0_2_5x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 7).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 10).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 13).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 20).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 26).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 33).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 40).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 45).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 49).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 53).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 56).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 58).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 64).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 69).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 75).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 80).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 87).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 88).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x21 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5])).drop 90).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_5 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 5]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 5] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_5x0
      (any_drop_split _ _ 4 3 c_0_0_0_2_5x1
      (any_drop_split _ _ 7 3 c_0_0_0_2_5x2
      (any_drop_split _ _ 10 3 c_0_0_0_2_5x3
      (any_drop_split _ _ 13 7 c_0_0_0_2_5x4
      (any_drop_split _ _ 20 6 c_0_0_0_2_5x5
      (any_drop_split _ _ 26 7 c_0_0_0_2_5x6
      (any_drop_split _ _ 33 7 c_0_0_0_2_5x7
      (any_drop_split _ _ 40 5 c_0_0_0_2_5x8
      (any_drop_split _ _ 45 4 c_0_0_0_2_5x9
      (any_drop_split _ _ 49 4 c_0_0_0_2_5x10
      (any_drop_split _ _ 53 3 c_0_0_0_2_5x11
      (any_drop_split _ _ 56 2 c_0_0_0_2_5x12
      (any_drop_split _ _ 58 5 c_0_0_0_2_5x13
      (any_drop_split _ _ 63 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 5] 63 5 n_0_0_0_2_5_63)
      (any_drop_split _ _ 64 5 c_0_0_0_2_5x15
      (any_drop_split _ _ 69 6 c_0_0_0_2_5x16
      (any_drop_split _ _ 75 5 c_0_0_0_2_5x17
      (any_drop_split _ _ 80 7 c_0_0_0_2_5x18
      (any_drop_split _ _ 87 1 c_0_0_0_2_5x19
      (any_drop_split _ _ 88 2 c_0_0_0_2_5x20
      (c_0_0_0_2_5x21))))))))))))))))))))))

theorem c_0_0_0_3_14x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_14x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14])).drop 8).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_14x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14])).drop 15).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_14x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14])).drop 19).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_14x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14])).drop 23).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_14x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14])).drop 28).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_14x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14])).drop 35).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_14x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14])).drop 42).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_14 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 14]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 14] 5
    (any_drop_split _ _ 0 8 c_0_0_0_3_14x0
      (any_drop_split _ _ 8 7 c_0_0_0_3_14x1
      (any_drop_split _ _ 15 4 c_0_0_0_3_14x2
      (any_drop_split _ _ 19 4 c_0_0_0_3_14x3
      (any_drop_split _ _ 23 5 c_0_0_0_3_14x4
      (any_drop_split _ _ 28 7 c_0_0_0_3_14x5
      (any_drop_split _ _ 35 7 c_0_0_0_3_14x6
      (c_0_0_0_3_14x7))))))))

theorem c_0_0_0_3_4x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 8).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 14).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 23).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 27).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 32).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 38).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 46).take 10).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 56).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_4x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 63).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_3_4 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4])).drop 69).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_4 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 4] 5
    (any_drop_split _ _ 0 8 c_0_0_0_3_4x0
      (any_drop_split _ _ 8 6 c_0_0_0_3_4x1
      (any_drop_split _ _ 14 9 c_0_0_0_3_4x2
      (any_drop_split _ _ 23 4 c_0_0_0_3_4x3
      (any_drop_split _ _ 27 5 c_0_0_0_3_4x4
      (any_drop_split _ _ 32 6 c_0_0_0_3_4x5
      (any_drop_split _ _ 38 8 c_0_0_0_3_4x6
      (any_drop_split _ _ 46 10 c_0_0_0_3_4x7
      (any_drop_split _ _ 56 7 c_0_0_0_3_4x8
      (any_drop_split _ _ 63 5 c_0_0_0_3_4x9
      (any_drop_split _ _ 68 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 4] 68 5 n_0_0_0_3_4_68)
      (t_0_0_0_3_4))))))))))))

theorem c_0_0_0_4_3x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 0).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 3).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 5).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 8).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 13).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 18).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 24).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 29).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 33).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 35).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_3x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3])).drop 38).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_3 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 3]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 3] 5
    (any_drop_split _ _ 0 3 c_0_0_0_4_3x0
      (any_drop_split _ _ 3 2 c_0_0_0_4_3x1
      (any_drop_split _ _ 5 2 c_0_0_0_4_3x2
      (any_drop_split _ _ 7 1 (heavy_step (specP 2 5) [0, 0, 0, 4, 3] 7 5 n_0_0_0_4_3_7)
      (any_drop_split _ _ 8 5 c_0_0_0_4_3x4
      (any_drop_split _ _ 13 5 c_0_0_0_4_3x5
      (any_drop_split _ _ 18 6 c_0_0_0_4_3x6
      (any_drop_split _ _ 24 5 c_0_0_0_4_3x7
      (any_drop_split _ _ 29 4 c_0_0_0_4_3x8
      (any_drop_split _ _ 33 2 c_0_0_0_4_3x9
      (any_drop_split _ _ 35 3 c_0_0_0_4_3x10
      (c_0_0_0_4_3x11))))))))))))

end Zeros2

end PlaneGram

end Conway99
