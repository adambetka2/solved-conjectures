module

public import Conway99.NineSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem c_0_1_6_0_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 0, 0])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_0_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 0, 0])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_0_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 0, 0, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 0, 0] 4
    (any_drop_split _ _ 0 4 c_0_1_6_0_0_0x0
      (c_0_1_6_0_0_0x1))

theorem c_0_1_6_0_0_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 0, 3])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_0_0_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 0, 3])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_0_0_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 0, 0, 3]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 0, 3] 4
    (any_drop_split _ _ 0 4 c_0_1_6_0_0_3x0
      (c_0_1_6_0_0_3x1))

theorem c_0_1_6_0_1_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 1, 0])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_0_1_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 1, 0])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_0_1_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 0, 1, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 1, 0] 4
    (any_drop_split _ _ 0 4 c_0_1_6_0_1_0x0
      (c_0_1_6_0_1_0x1))

theorem c_0_1_6_0_1_3x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 1, 3])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_0_1_3x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 1, 3])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_0_1_3 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 0, 1, 3]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 1, 3] 4
    (any_drop_split _ _ 0 4 c_0_1_6_0_1_3x0
      (c_0_1_6_0_1_3x1))

theorem c_0_1_6_0_4_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 4, 0])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_0_4_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 4, 0])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_0_4_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 0, 4, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 4, 0] 4
    (any_drop_split _ _ 0 4 c_0_1_6_0_4_0x0
      (c_0_1_6_0_4_0x1))

theorem c_0_1_6_0_4_1x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 4, 1])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_0_4_1x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 0, 4, 1])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_0_4_1 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 0, 4, 1]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 4, 1] 4
    (any_drop_split _ _ 0 4 c_0_1_6_0_4_1x0
      (c_0_1_6_0_4_1x1))

theorem c_0_1_6_2_0_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 2, 0, 2])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_2_0_2x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 2, 0, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_2_0_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 2, 0, 2]) = false :=
  node_of_kids (spec9) [0, 1, 6, 2, 0, 2] 4
    (any_drop_split _ _ 0 4 c_0_1_6_2_0_2x0
      (c_0_1_6_2_0_2x1))

theorem c_0_1_6_2_3_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 2, 3, 0])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_2_3_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 2, 3, 0])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_2_3_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 2, 3, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 2, 3, 0] 4
    (any_drop_split _ _ 0 4 c_0_1_6_2_3_0x0
      (c_0_1_6_2_3_0x1))

theorem c_0_1_6_31_0_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 31, 0, 0])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_31_0_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 31, 0, 0])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_31_0_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 31, 0, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 31, 0, 0] 4
    (any_drop_split _ _ 0 4 c_0_1_6_31_0_0x0
      (c_0_1_6_31_0_0x1))

theorem c_0_1_6_31_1_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 31, 1, 0])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_31_1_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 31, 1, 0])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_31_1_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 31, 1, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 31, 1, 0] 4
    (any_drop_split _ _ 0 4 c_0_1_6_31_1_0x0
      (c_0_1_6_31_1_0x1))

theorem c_0_1_6_8_0_2x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 8, 0, 2])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_8_0_2x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 8, 0, 2])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_8_0_2 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 8, 0, 2]) = false :=
  node_of_kids (spec9) [0, 1, 6, 8, 0, 2] 4
    (any_drop_split _ _ 0 4 c_0_1_6_8_0_2x0
      (c_0_1_6_8_0_2x1))

theorem c_0_1_6_8_3_0x0 :
    (((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 8, 3, 0])).drop 0).take 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem c_0_1_6_8_3_0x1 :
    ((expand (spec9) 6 (nodeAt (spec9) [0, 1, 6, 8, 3, 0])).drop 4).any (dfsOpt (spec9) 4 7) = false := by
  decide +kernel

theorem n_0_1_6_8_3_0 :
    dfsOpt (spec9) 5 6 (nodeAt (spec9) [0, 1, 6, 8, 3, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 8, 3, 0] 4
    (any_drop_split _ _ 0 4 c_0_1_6_8_3_0x0
      (c_0_1_6_8_3_0x1))

theorem c_0_1_6_0_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 0])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_0_0x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 0])).drop 4).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_0_0x4 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 0])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_0_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 0, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 0, 0] 0 5 n_0_1_6_0_0_0)
      (any_drop_split _ _ 1 2 c_0_1_6_0_0x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1, 6, 0, 0] 3 5 n_0_1_6_0_0_3)
      (any_drop_split _ _ 4 1 c_0_1_6_0_0x3
      (c_0_1_6_0_0x4)))))

theorem c_0_1_6_0_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 1])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_0_1x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 1])).drop 4).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_0_1x4 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 1])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_0_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 0, 1]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 1] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 0, 1] 0 5 n_0_1_6_0_1_0)
      (any_drop_split _ _ 1 2 c_0_1_6_0_1x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1, 6, 0, 1] 3 5 n_0_1_6_0_1_3)
      (any_drop_split _ _ 4 1 c_0_1_6_0_1x3
      (c_0_1_6_0_1x4)))))

theorem c_0_1_6_0_4x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 4])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_0_4x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 4])).drop 4).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_0_4x4 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 0, 4])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_0_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 0, 4]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0, 4] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 0, 4] 0 5 n_0_1_6_0_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 6, 0, 4] 1 5 n_0_1_6_0_4_1)
      (any_drop_split _ _ 2 2 c_0_1_6_0_4x2
      (any_drop_split _ _ 4 2 c_0_1_6_0_4x3
      (c_0_1_6_0_4x4)))))

theorem c_0_1_6_20_8x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 4).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 6).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x4 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 8).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x5 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 10).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x6 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 13).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x7 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 15).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x8 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 19).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x9 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 21).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_20_8x10 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 20, 8])).drop 23).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_20_8 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 20, 8]) = false :=
  node_of_kids (spec9) [0, 1, 6, 20, 8] 5
    (any_drop_split _ _ 0 2 c_0_1_6_20_8x0
      (any_drop_split _ _ 2 2 c_0_1_6_20_8x1
      (any_drop_split _ _ 4 2 c_0_1_6_20_8x2
      (any_drop_split _ _ 6 2 c_0_1_6_20_8x3
      (any_drop_split _ _ 8 2 c_0_1_6_20_8x4
      (any_drop_split _ _ 10 3 c_0_1_6_20_8x5
      (any_drop_split _ _ 13 2 c_0_1_6_20_8x6
      (any_drop_split _ _ 15 4 c_0_1_6_20_8x7
      (any_drop_split _ _ 19 2 c_0_1_6_20_8x8
      (any_drop_split _ _ 21 2 c_0_1_6_20_8x9
      (c_0_1_6_20_8x10)))))))))))

theorem c_0_1_6_22_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 0])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 0])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_0x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 0])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_22_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 22, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 22, 0] 5
    (any_drop_split _ _ 0 1 c_0_1_6_22_0x0
      (any_drop_split _ _ 1 2 c_0_1_6_22_0x1
      (any_drop_split _ _ 3 1 c_0_1_6_22_0x2
      (c_0_1_6_22_0x3))))

theorem c_0_1_6_22_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 1])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 1])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_1x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 1])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_1x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_22_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 22, 1]) = false :=
  node_of_kids (spec9) [0, 1, 6, 22, 1] 5
    (any_drop_split _ _ 0 1 c_0_1_6_22_1x0
      (any_drop_split _ _ 1 2 c_0_1_6_22_1x1
      (any_drop_split _ _ 3 1 c_0_1_6_22_1x2
      (c_0_1_6_22_1x3))))

theorem c_0_1_6_22_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 2])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_2x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 2])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_2x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 2])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_2x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_22_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 22, 2]) = false :=
  node_of_kids (spec9) [0, 1, 6, 22, 2] 5
    (any_drop_split _ _ 0 1 c_0_1_6_22_2x0
      (any_drop_split _ _ 1 2 c_0_1_6_22_2x1
      (any_drop_split _ _ 3 1 c_0_1_6_22_2x2
      (c_0_1_6_22_2x3))))

theorem c_0_1_6_22_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 4])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_4x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 4])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_4x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 4])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_4x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 4])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_22_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 22, 4]) = false :=
  node_of_kids (spec9) [0, 1, 6, 22, 4] 5
    (any_drop_split _ _ 0 1 c_0_1_6_22_4x0
      (any_drop_split _ _ 1 1 c_0_1_6_22_4x1
      (any_drop_split _ _ 2 2 c_0_1_6_22_4x2
      (c_0_1_6_22_4x3))))

theorem c_0_1_6_22_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_5x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 5])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_5x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 5])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_22_5x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 22, 5])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_22_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 22, 5]) = false :=
  node_of_kids (spec9) [0, 1, 6, 22, 5] 5
    (any_drop_split _ _ 0 1 c_0_1_6_22_5x0
      (any_drop_split _ _ 1 1 c_0_1_6_22_5x1
      (any_drop_split _ _ 2 2 c_0_1_6_22_5x2
      (c_0_1_6_22_5x3))))

theorem c_0_1_6_28_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 0])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 0])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_0x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 0])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_28_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 28, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 28, 0] 5
    (any_drop_split _ _ 0 1 c_0_1_6_28_0x0
      (any_drop_split _ _ 1 2 c_0_1_6_28_0x1
      (any_drop_split _ _ 3 1 c_0_1_6_28_0x2
      (c_0_1_6_28_0x3))))

theorem c_0_1_6_28_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 1])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 1])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_1x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 1])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_1x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_28_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 28, 1]) = false :=
  node_of_kids (spec9) [0, 1, 6, 28, 1] 5
    (any_drop_split _ _ 0 1 c_0_1_6_28_1x0
      (any_drop_split _ _ 1 2 c_0_1_6_28_1x1
      (any_drop_split _ _ 3 1 c_0_1_6_28_1x2
      (c_0_1_6_28_1x3))))

theorem c_0_1_6_28_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 2])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_2x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 2])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_2x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 2])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_2x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_28_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 28, 2]) = false :=
  node_of_kids (spec9) [0, 1, 6, 28, 2] 5
    (any_drop_split _ _ 0 1 c_0_1_6_28_2x0
      (any_drop_split _ _ 1 2 c_0_1_6_28_2x1
      (any_drop_split _ _ 3 1 c_0_1_6_28_2x2
      (c_0_1_6_28_2x3))))

theorem c_0_1_6_28_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 4])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_4x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 4])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_4x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 4])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_4x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 4])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_28_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 28, 4]) = false :=
  node_of_kids (spec9) [0, 1, 6, 28, 4] 5
    (any_drop_split _ _ 0 1 c_0_1_6_28_4x0
      (any_drop_split _ _ 1 1 c_0_1_6_28_4x1
      (any_drop_split _ _ 2 2 c_0_1_6_28_4x2
      (c_0_1_6_28_4x3))))

theorem c_0_1_6_28_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_5x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 5])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_5x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 5])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_28_5x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 28, 5])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_28_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 28, 5]) = false :=
  node_of_kids (spec9) [0, 1, 6, 28, 5] 5
    (any_drop_split _ _ 0 1 c_0_1_6_28_5x0
      (any_drop_split _ _ 1 1 c_0_1_6_28_5x1
      (any_drop_split _ _ 2 2 c_0_1_6_28_5x2
      (c_0_1_6_28_5x3))))

theorem c_0_1_6_2_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_2_0x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 0])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_2_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_2_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 2, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 2, 0] 5
    (any_drop_split _ _ 0 2 c_0_1_6_2_0x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 6, 2, 0] 2 5 n_0_1_6_2_0_2)
      (any_drop_split _ _ 3 1 c_0_1_6_2_0x2
      (c_0_1_6_2_0x3))))

theorem c_0_1_6_2_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_2_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_2_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 2, 1]) = false :=
  node_of_kids (spec9) [0, 1, 6, 2, 1] 5
    (any_drop_split _ _ 0 2 c_0_1_6_2_1x0
      (c_0_1_6_2_1x1))

theorem c_0_1_6_2_3x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 3])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_2_3x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 3])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_2_3x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 3])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_2_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 2, 3]) = false :=
  node_of_kids (spec9) [0, 1, 6, 2, 3] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 2, 3] 0 5 n_0_1_6_2_3_0)
      (any_drop_split _ _ 1 2 c_0_1_6_2_3x1
      (any_drop_split _ _ 3 1 c_0_1_6_2_3x2
      (c_0_1_6_2_3x3))))

theorem c_0_1_6_2_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_2_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_2_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 2, 4]) = false :=
  node_of_kids (spec9) [0, 1, 6, 2, 4] 5
    (any_drop_split _ _ 0 2 c_0_1_6_2_4x0
      (c_0_1_6_2_4x1))

theorem c_0_1_6_2_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 5])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_2_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 2, 5])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_2_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 2, 5]) = false :=
  node_of_kids (spec9) [0, 1, 6, 2, 5] 5
    (any_drop_split _ _ 0 3 c_0_1_6_2_5x0
      (c_0_1_6_2_5x1))

theorem c_0_1_6_31_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 0])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_31_0x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 0])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_31_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_31_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 31, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 31, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 31, 0] 0 5 n_0_1_6_31_0_0)
      (any_drop_split _ _ 1 2 c_0_1_6_31_0x1
      (any_drop_split _ _ 3 1 c_0_1_6_31_0x2
      (c_0_1_6_31_0x3))))

theorem c_0_1_6_31_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 1])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_31_1x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 1])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_31_1x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 1])).drop 4).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_31_1x4 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 1])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_31_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 31, 1]) = false :=
  node_of_kids (spec9) [0, 1, 6, 31, 1] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 31, 1] 0 5 n_0_1_6_31_1_0)
      (any_drop_split _ _ 1 2 c_0_1_6_31_1x1
      (any_drop_split _ _ 3 1 c_0_1_6_31_1x2
      (any_drop_split _ _ 4 2 c_0_1_6_31_1x3
      (c_0_1_6_31_1x4)))))

theorem c_0_1_6_31_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 2])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_31_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_31_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 31, 2]) = false :=
  node_of_kids (spec9) [0, 1, 6, 31, 2] 5
    (any_drop_split _ _ 0 4 c_0_1_6_31_2x0
      (c_0_1_6_31_2x1))

theorem c_0_1_6_31_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 4])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_31_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 4])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_31_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 31, 4]) = false :=
  node_of_kids (spec9) [0, 1, 6, 31, 4] 5
    (any_drop_split _ _ 0 2 c_0_1_6_31_4x0
      (c_0_1_6_31_4x1))

theorem c_0_1_6_31_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_31_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 31, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_31_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 31, 5]) = false :=
  node_of_kids (spec9) [0, 1, 6, 31, 5] 5
    (any_drop_split _ _ 0 2 c_0_1_6_31_5x0
      (c_0_1_6_31_5x1))

theorem c_0_1_6_50_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 0])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 0])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_0x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 0])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_50_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 50, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 50, 0] 5
    (any_drop_split _ _ 0 1 c_0_1_6_50_0x0
      (any_drop_split _ _ 1 1 c_0_1_6_50_0x1
      (any_drop_split _ _ 2 2 c_0_1_6_50_0x2
      (c_0_1_6_50_0x3))))

theorem c_0_1_6_50_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 1])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 1])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_1x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 1])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_1x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_50_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 50, 1]) = false :=
  node_of_kids (spec9) [0, 1, 6, 50, 1] 5
    (any_drop_split _ _ 0 1 c_0_1_6_50_1x0
      (any_drop_split _ _ 1 1 c_0_1_6_50_1x1
      (any_drop_split _ _ 2 2 c_0_1_6_50_1x2
      (c_0_1_6_50_1x3))))

theorem c_0_1_6_50_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 2])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_2x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 2])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_2x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 2])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_2x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_50_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 50, 2]) = false :=
  node_of_kids (spec9) [0, 1, 6, 50, 2] 5
    (any_drop_split _ _ 0 1 c_0_1_6_50_2x0
      (any_drop_split _ _ 1 1 c_0_1_6_50_2x1
      (any_drop_split _ _ 2 2 c_0_1_6_50_2x2
      (c_0_1_6_50_2x3))))

theorem c_0_1_6_50_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 3])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_3x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 3])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_3x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 3])).drop 2).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_3x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 3])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_50_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 50, 3]) = false :=
  node_of_kids (spec9) [0, 1, 6, 50, 3] 5
    (any_drop_split _ _ 0 1 c_0_1_6_50_3x0
      (any_drop_split _ _ 1 1 c_0_1_6_50_3x1
      (any_drop_split _ _ 2 2 c_0_1_6_50_3x2
      (c_0_1_6_50_3x3))))

theorem c_0_1_6_50_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 5])).drop 0).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_5x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 5])).drop 1).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_5x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 5])).drop 2).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_50_5x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 50, 5])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_50_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 50, 5]) = false :=
  node_of_kids (spec9) [0, 1, 6, 50, 5] 5
    (any_drop_split _ _ 0 1 c_0_1_6_50_5x0
      (any_drop_split _ _ 1 1 c_0_1_6_50_5x1
      (any_drop_split _ _ 2 1 c_0_1_6_50_5x2
      (c_0_1_6_50_5x3))))

theorem c_0_1_6_8_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_8_0x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 0])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_8_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_8_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 8, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 8, 0] 5
    (any_drop_split _ _ 0 2 c_0_1_6_8_0x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 6, 8, 0] 2 5 n_0_1_6_8_0_2)
      (any_drop_split _ _ 3 1 c_0_1_6_8_0x2
      (c_0_1_6_8_0x3))))

theorem c_0_1_6_8_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 1])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_8_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 1])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_8_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 8, 1]) = false :=
  node_of_kids (spec9) [0, 1, 6, 8, 1] 5
    (any_drop_split _ _ 0 2 c_0_1_6_8_1x0
      (c_0_1_6_8_1x1))

theorem c_0_1_6_8_3x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 3])).drop 1).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_8_3x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 3])).drop 3).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_8_3x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 3])).drop 4).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_8_3x4 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 3])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_8_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 8, 3]) = false :=
  node_of_kids (spec9) [0, 1, 6, 8, 3] 5
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 8, 3] 0 5 n_0_1_6_8_3_0)
      (any_drop_split _ _ 1 2 c_0_1_6_8_3x1
      (any_drop_split _ _ 3 1 c_0_1_6_8_3x2
      (any_drop_split _ _ 4 2 c_0_1_6_8_3x3
      (c_0_1_6_8_3x4)))))

theorem c_0_1_6_8_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 4])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_8_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 4])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_8_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 8, 4]) = false :=
  node_of_kids (spec9) [0, 1, 6, 8, 4] 5
    (any_drop_split _ _ 0 3 c_0_1_6_8_4x0
      (c_0_1_6_8_4x1))

theorem c_0_1_6_8_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_6_8_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 6, 8, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_6_8_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 6, 8, 5]) = false :=
  node_of_kids (spec9) [0, 1, 6, 8, 5] 5
    (any_drop_split _ _ 0 2 c_0_1_6_8_5x0
      (c_0_1_6_8_5x1))

theorem c_0_2_11_16_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 11, 16, 3])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_11_16_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 11, 16, 3])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_11_16_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 11, 16, 3]) = false :=
  node_of_kids (spec9) [0, 2, 11, 16, 3] 5
    (any_drop_split _ _ 0 4 c_0_2_11_16_3x0
      (c_0_2_11_16_3x1))

theorem c_0_2_15_0_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 15, 0, 1])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_15_0_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 15, 0, 1])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_15_0_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 15, 0, 1]) = false :=
  node_of_kids (spec9) [0, 2, 15, 0, 1] 5
    (any_drop_split _ _ 0 3 c_0_2_15_0_1x0
      (c_0_2_15_0_1x1))

theorem c_0_0_15_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 15, 0])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_15_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 15, 0])).drop 5).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_15_0x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 15, 0])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_15_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 15, 0]) = false :=
  node_of_kids (spec9) [0, 0, 15, 0] 6
    (any_drop_split _ _ 0 5 c_0_0_15_0x0
      (any_drop_split _ _ 5 1 c_0_0_15_0x1
      (c_0_0_15_0x2)))

theorem c_0_0_20_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 20, 0])).drop 0).take 11).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_20_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 20, 0])).drop 11).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_20_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 20, 0]) = false :=
  node_of_kids (spec9) [0, 0, 20, 0] 6
    (any_drop_split _ _ 0 11 c_0_0_20_0x0
      (c_0_0_20_0x1))

theorem c_0_0_8_13x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 8, 13])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_8_13x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 8, 13])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_8_13 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 8, 13]) = false :=
  node_of_kids (spec9) [0, 0, 8, 13] 6
    (any_drop_split _ _ 0 2 c_0_0_8_13x0
      (c_0_0_8_13x1))

theorem c_0_1_6_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 0])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_0x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 0])).drop 5).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_0x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 0])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 0]) = false :=
  node_of_kids (spec9) [0, 1, 6, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 0] 0 6 n_0_1_6_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 6, 0] 1 6 n_0_1_6_0_1)
      (any_drop_split _ _ 2 2 c_0_1_6_0x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 6, 0] 4 6 n_0_1_6_0_4)
      (any_drop_split _ _ 5 1 c_0_1_6_0x4
      (c_0_1_6_0x5))))))

theorem c_0_1_6_10x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 10])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_10x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 10])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_10 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 10]) = false :=
  node_of_kids (spec9) [0, 1, 6, 10] 6
    (any_drop_split _ _ 0 2 c_0_1_6_10x0
      (c_0_1_6_10x1))

theorem c_0_1_6_2x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 2])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_2x6 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 2])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 2]) = false :=
  node_of_kids (spec9) [0, 1, 6, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 2] 0 6 n_0_1_6_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 6, 2] 1 6 n_0_1_6_2_1)
      (any_drop_split _ _ 2 1 c_0_1_6_2x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1, 6, 2] 3 6 n_0_1_6_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 6, 2] 4 6 n_0_1_6_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 6, 2] 5 6 n_0_1_6_2_5)
      (c_0_1_6_2x6)))))))

theorem c_0_1_6_20x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 4).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 6).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x5 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 9).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x6 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 11).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x7 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 14).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x8 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 16).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x9 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 20).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x10 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 22).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_20x11 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 20])).drop 24).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_20 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 20]) = false :=
  node_of_kids (spec9) [0, 1, 6, 20] 6
    (any_drop_split _ _ 0 2 c_0_1_6_20x0
      (any_drop_split _ _ 2 2 c_0_1_6_20x1
      (any_drop_split _ _ 4 2 c_0_1_6_20x2
      (any_drop_split _ _ 6 2 c_0_1_6_20x3
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 1, 6, 20] 8 6 n_0_1_6_20_8)
      (any_drop_split _ _ 9 2 c_0_1_6_20x5
      (any_drop_split _ _ 11 3 c_0_1_6_20x6
      (any_drop_split _ _ 14 2 c_0_1_6_20x7
      (any_drop_split _ _ 16 4 c_0_1_6_20x8
      (any_drop_split _ _ 20 2 c_0_1_6_20x9
      (any_drop_split _ _ 22 2 c_0_1_6_20x10
      (c_0_1_6_20x11))))))))))))

theorem c_0_1_6_22x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 22])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_22x6 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 22])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_22 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 22]) = false :=
  node_of_kids (spec9) [0, 1, 6, 22] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 22] 0 6 n_0_1_6_22_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 6, 22] 1 6 n_0_1_6_22_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 6, 22] 2 6 n_0_1_6_22_2)
      (any_drop_split _ _ 3 1 c_0_1_6_22x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 6, 22] 4 6 n_0_1_6_22_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 6, 22] 5 6 n_0_1_6_22_5)
      (c_0_1_6_22x6)))))))

theorem c_0_1_6_28x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 28])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_28x6 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 28])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_28 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 28]) = false :=
  node_of_kids (spec9) [0, 1, 6, 28] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 28] 0 6 n_0_1_6_28_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 6, 28] 1 6 n_0_1_6_28_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 6, 28] 2 6 n_0_1_6_28_2)
      (any_drop_split _ _ 3 1 c_0_1_6_28x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 6, 28] 4 6 n_0_1_6_28_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 6, 28] 5 6 n_0_1_6_28_5)
      (c_0_1_6_28x6)))))))

theorem c_0_1_6_31x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 31])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_31x6 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 31])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_31 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 31]) = false :=
  node_of_kids (spec9) [0, 1, 6, 31] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 31] 0 6 n_0_1_6_31_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 6, 31] 1 6 n_0_1_6_31_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 6, 31] 2 6 n_0_1_6_31_2)
      (any_drop_split _ _ 3 1 c_0_1_6_31x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 6, 31] 4 6 n_0_1_6_31_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 6, 31] 5 6 n_0_1_6_31_5)
      (c_0_1_6_31x6)))))))

theorem c_0_1_6_33x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 33])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_33x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 33])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_33 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 33]) = false :=
  node_of_kids (spec9) [0, 1, 6, 33] 6
    (any_drop_split _ _ 0 2 c_0_1_6_33x0
      (c_0_1_6_33x1))

theorem c_0_1_6_39x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 39])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_39x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 39])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_39 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 39]) = false :=
  node_of_kids (spec9) [0, 1, 6, 39] 6
    (any_drop_split _ _ 0 2 c_0_1_6_39x0
      (c_0_1_6_39x1))

theorem c_0_1_6_50x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 50])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_50x6 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 50])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_50 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 50]) = false :=
  node_of_kids (spec9) [0, 1, 6, 50] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 50] 0 6 n_0_1_6_50_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 6, 50] 1 6 n_0_1_6_50_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 6, 50] 2 6 n_0_1_6_50_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1, 6, 50] 3 6 n_0_1_6_50_3)
      (any_drop_split _ _ 4 1 c_0_1_6_50x4
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 6, 50] 5 6 n_0_1_6_50_5)
      (c_0_1_6_50x6)))))))

theorem c_0_1_6_8x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 8])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_6_8x6 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 6, 8])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_6_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 6, 8]) = false :=
  node_of_kids (spec9) [0, 1, 6, 8] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6, 8] 0 6 n_0_1_6_8_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 6, 8] 1 6 n_0_1_6_8_1)
      (any_drop_split _ _ 2 1 c_0_1_6_8x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1, 6, 8] 3 6 n_0_1_6_8_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 6, 8] 4 6 n_0_1_6_8_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 6, 8] 5 6 n_0_1_6_8_5)
      (c_0_1_6_8x6)))))))

theorem c_0_2_11_10x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 11, 10])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_11_10x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 11, 10])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_11_10 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 11, 10]) = false :=
  node_of_kids (spec9) [0, 2, 11, 10] 6
    (any_drop_split _ _ 0 5 c_0_2_11_10x0
      (c_0_2_11_10x1))

theorem c_0_2_11_16x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 11, 16])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_11_16x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 11, 16])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_11_16x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 11, 16])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_11_16 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 11, 16]) = false :=
  node_of_kids (spec9) [0, 2, 11, 16] 6
    (any_drop_split _ _ 0 2 c_0_2_11_16x0
      (any_drop_split _ _ 2 1 c_0_2_11_16x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 2, 11, 16] 3 6 n_0_2_11_16_3)
      (c_0_2_11_16x3))))

theorem c_0_2_11_31x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 11, 31])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_11_31x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 11, 31])).drop 2).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_11_31x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 11, 31])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_11_31 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 11, 31]) = false :=
  node_of_kids (spec9) [0, 2, 11, 31] 6
    (any_drop_split _ _ 0 2 c_0_2_11_31x0
      (any_drop_split _ _ 2 4 c_0_2_11_31x1
      (c_0_2_11_31x2)))

theorem c_0_2_15_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 0])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_15_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 0])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_15_0x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 0])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_15_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 15, 0]) = false :=
  node_of_kids (spec9) [0, 2, 15, 0] 6
    (any_drop_split _ _ 0 1 c_0_2_15_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 15, 0] 1 6 n_0_2_15_0_1)
      (any_drop_split _ _ 2 2 c_0_2_15_0x2
      (c_0_2_15_0x3))))

theorem c_0_2_15_33x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 33])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_15_33x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 33])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_15_33 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 15, 33]) = false :=
  node_of_kids (spec9) [0, 2, 15, 33] 6
    (any_drop_split _ _ 0 3 c_0_2_15_33x0
      (c_0_2_15_33x1))

theorem c_0_2_15_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 6])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_15_6x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 6])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_15_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 15, 6]) = false :=
  node_of_kids (spec9) [0, 2, 15, 6] 6
    (any_drop_split _ _ 0 3 c_0_2_15_6x0
      (c_0_2_15_6x1))

theorem c_0_2_15_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 8])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_15_8x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 8])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_15_8x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 15, 8])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_15_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 15, 8]) = false :=
  node_of_kids (spec9) [0, 2, 15, 8] 6
    (any_drop_split _ _ 0 2 c_0_2_15_8x0
      (any_drop_split _ _ 2 1 c_0_2_15_8x1
      (c_0_2_15_8x2)))

theorem c_0_4_6_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 6, 0])).drop 0).take 13).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_6_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 6, 0])).drop 13).take 14).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_6_0x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 6, 0])).drop 27).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_6_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 6, 0]) = false :=
  node_of_kids (spec9) [0, 4, 6, 0] 6
    (any_drop_split _ _ 0 13 c_0_4_6_0x0
      (any_drop_split _ _ 13 14 c_0_4_6_0x1
      (c_0_4_6_0x2)))

theorem c_0_4_6_14x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 6, 14])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_6_14x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 6, 14])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_6_14 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 6, 14]) = false :=
  node_of_kids (spec9) [0, 4, 6, 14] 6
    (any_drop_split _ _ 0 5 c_0_4_6_14x0
      (c_0_4_6_14x1))

theorem c_0_4_8_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 8, 1])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_8_1x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 8, 1])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_8_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 8, 1]) = false :=
  node_of_kids (spec9) [0, 4, 8, 1] 6
    (any_drop_split _ _ 0 5 c_0_4_8_1x0
      (c_0_4_8_1x1))

theorem c_0_4_8_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 8, 7])).drop 0).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_8_7x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 8, 7])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_8_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 8, 7]) = false :=
  node_of_kids (spec9) [0, 4, 8, 7] 6
    (any_drop_split _ _ 0 6 c_0_4_8_7x0
      (c_0_4_8_7x1))

theorem c_0_0_15x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 15])).drop 1).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_15x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 15])).drop 8).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_15x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 15])).drop 15).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_15x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 15])).drop 22).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_15x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 15])).drop 30).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_15x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 15])).drop 34).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_15x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 15])).drop 38).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_15 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 15]) = false :=
  node_of_kids (spec9) [0, 0, 15] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 15] 0 7 n_0_0_15_0)
      (any_drop_split _ _ 1 7 c_0_0_15x1
      (any_drop_split _ _ 8 7 c_0_0_15x2
      (any_drop_split _ _ 15 7 c_0_0_15x3
      (any_drop_split _ _ 22 8 c_0_0_15x4
      (any_drop_split _ _ 30 4 c_0_0_15x5
      (any_drop_split _ _ 34 4 c_0_0_15x6
      (c_0_0_15x7))))))))

theorem c_0_0_20x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 20])).drop 1).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_20x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 20])).drop 6).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_20x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 20])).drop 10).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_20x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 20])).drop 14).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_20x5 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 20])).drop 22).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_20 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 20]) = false :=
  node_of_kids (spec9) [0, 0, 20] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 20] 0 7 n_0_0_20_0)
      (any_drop_split _ _ 1 5 c_0_0_20x1
      (any_drop_split _ _ 6 4 c_0_0_20x2
      (any_drop_split _ _ 10 4 c_0_0_20x3
      (any_drop_split _ _ 14 8 c_0_0_20x4
      (c_0_0_20x5))))))

theorem c_0_0_8x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 8])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 8])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_8x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 8])).drop 2).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_8x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 8])).drop 11).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_8x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 8])).drop 14).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_8x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 8])).drop 21).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_8x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 8])).drop 25).take 13).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_8x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 8])).drop 38).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 8]) = false :=
  node_of_kids (spec9) [0, 0, 8] 7
    (any_drop_split _ _ 0 1 c_0_0_8x0
      (any_drop_split _ _ 1 1 c_0_0_8x1
      (any_drop_split _ _ 2 9 c_0_0_8x2
      (any_drop_split _ _ 11 2 c_0_0_8x3
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 0, 8] 13 7 n_0_0_8_13)
      (any_drop_split _ _ 14 7 c_0_0_8x5
      (any_drop_split _ _ 21 4 c_0_0_8x6
      (any_drop_split _ _ 25 13 c_0_0_8x7
      (c_0_0_8x8)))))))))

theorem c_0_1_17x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 17])).drop 0).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_17x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 17])).drop 3).take 14).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_17x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 17])).drop 17).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_17x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 17])).drop 19).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_17x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 17])).drop 21).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_17x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 17])).drop 24).take 21).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_17x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 17])).drop 45).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_17 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 17]) = false :=
  node_of_kids (spec9) [0, 1, 17] 7
    (any_drop_split _ _ 0 3 c_0_1_17x0
      (any_drop_split _ _ 3 14 c_0_1_17x1
      (any_drop_split _ _ 17 2 c_0_1_17x2
      (any_drop_split _ _ 19 2 c_0_1_17x3
      (any_drop_split _ _ 21 3 c_0_1_17x4
      (any_drop_split _ _ 24 21 c_0_1_17x5
      (c_0_1_17x6)))))))

theorem c_0_1_6x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 3).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 6).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 7).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 9).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 11).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 13).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 15).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 17).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 18).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x15 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 21).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x17 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 23).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 27).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 29).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x22 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 32).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x24 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 34).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x25 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 35).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x27 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 40).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x28 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 45).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x29 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 48).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_6x31 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 6])).drop 51).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 6]) = false :=
  node_of_kids (spec9) [0, 1, 6] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 6] 0 7 n_0_1_6_0)
      (any_drop_split _ _ 1 1 c_0_1_6x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 6] 2 7 n_0_1_6_2)
      (any_drop_split _ _ 3 3 c_0_1_6x3
      (any_drop_split _ _ 6 1 c_0_1_6x4
      (any_drop_split _ _ 7 1 c_0_1_6x5
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 1, 6] 8 7 n_0_1_6_8)
      (any_drop_split _ _ 9 1 c_0_1_6x7
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 1, 6] 10 7 n_0_1_6_10)
      (any_drop_split _ _ 11 2 c_0_1_6x9
      (any_drop_split _ _ 13 2 c_0_1_6x10
      (any_drop_split _ _ 15 2 c_0_1_6x11
      (any_drop_split _ _ 17 1 c_0_1_6x12
      (any_drop_split _ _ 18 2 c_0_1_6x13
      (any_drop_split _ _ 20 1 (heavy_step (spec9) [0, 1, 6] 20 7 n_0_1_6_20)
      (any_drop_split _ _ 21 1 c_0_1_6x15
      (any_drop_split _ _ 22 1 (heavy_step (spec9) [0, 1, 6] 22 7 n_0_1_6_22)
      (any_drop_split _ _ 23 4 c_0_1_6x17
      (any_drop_split _ _ 27 1 c_0_1_6x18
      (any_drop_split _ _ 28 1 (heavy_step (spec9) [0, 1, 6] 28 7 n_0_1_6_28)
      (any_drop_split _ _ 29 2 c_0_1_6x20
      (any_drop_split _ _ 31 1 (heavy_step (spec9) [0, 1, 6] 31 7 n_0_1_6_31)
      (any_drop_split _ _ 32 1 c_0_1_6x22
      (any_drop_split _ _ 33 1 (heavy_step (spec9) [0, 1, 6] 33 7 n_0_1_6_33)
      (any_drop_split _ _ 34 1 c_0_1_6x24
      (any_drop_split _ _ 35 4 c_0_1_6x25
      (any_drop_split _ _ 39 1 (heavy_step (spec9) [0, 1, 6] 39 7 n_0_1_6_39)
      (any_drop_split _ _ 40 5 c_0_1_6x27
      (any_drop_split _ _ 45 3 c_0_1_6x28
      (any_drop_split _ _ 48 2 c_0_1_6x29
      (any_drop_split _ _ 50 1 (heavy_step (spec9) [0, 1, 6] 50 7 n_0_1_6_50)
      (c_0_1_6x31))))))))))))))))))))))))))))))))

theorem c_0_2_11x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 0).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 5).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 8).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_11x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 11).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_11x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 17).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_11x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 22).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_11x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 26).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_11x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 32).take 13).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_11x11 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 11])).drop 45).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 11]) = false :=
  node_of_kids (spec9) [0, 2, 11] 7
    (any_drop_split _ _ 0 5 c_0_2_11x0
      (any_drop_split _ _ 5 3 c_0_2_11x1
      (any_drop_split _ _ 8 2 c_0_2_11x2
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 2, 11] 10 7 n_0_2_11_10)
      (any_drop_split _ _ 11 5 c_0_2_11x4
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 2, 11] 16 7 n_0_2_11_16)
      (any_drop_split _ _ 17 5 c_0_2_11x6
      (any_drop_split _ _ 22 4 c_0_2_11x7
      (any_drop_split _ _ 26 5 c_0_2_11x8
      (any_drop_split _ _ 31 1 (heavy_step (spec9) [0, 2, 11] 31 7 n_0_2_11_31)
      (any_drop_split _ _ 32 13 c_0_2_11x10
      (c_0_2_11x11))))))))))))

theorem c_0_2_15x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 15])).drop 1).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_15x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 15])).drop 7).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_15x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 15])).drop 9).take 20).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_15x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 15])).drop 29).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_15x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 15])).drop 34).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_15 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 15]) = false :=
  node_of_kids (spec9) [0, 2, 15] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 15] 0 7 n_0_2_15_0)
      (any_drop_split _ _ 1 5 c_0_2_15x1
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 2, 15] 6 7 n_0_2_15_6)
      (any_drop_split _ _ 7 1 c_0_2_15x3
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 2, 15] 8 7 n_0_2_15_8)
      (any_drop_split _ _ 9 20 c_0_2_15x5
      (any_drop_split _ _ 29 4 c_0_2_15x6
      (any_drop_split _ _ 33 1 (heavy_step (spec9) [0, 2, 15] 33 7 n_0_2_15_33)
      (c_0_2_15x8)))))))))

theorem c_0_3_9x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 9])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_9x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 9])).drop 1).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_9x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 9])).drop 5).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_9x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 9])).drop 6).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_9x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 9])).drop 14).take 20).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_9x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 9])).drop 34).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_9x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 9])).drop 37).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_9 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 9]) = false :=
  node_of_kids (spec9) [0, 3, 9] 7
    (any_drop_split _ _ 0 1 c_0_3_9x0
      (any_drop_split _ _ 1 4 c_0_3_9x1
      (any_drop_split _ _ 5 1 c_0_3_9x2
      (any_drop_split _ _ 6 8 c_0_3_9x3
      (any_drop_split _ _ 14 20 c_0_3_9x4
      (any_drop_split _ _ 34 3 c_0_3_9x5
      (c_0_3_9x6)))))))

theorem c_0_4_6x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 6])).drop 1).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_6x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 6])).drop 5).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_6x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 6])).drop 11).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_6x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 6])).drop 15).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_6x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 6])).drop 25).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_6 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 6]) = false :=
  node_of_kids (spec9) [0, 4, 6] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 4, 6] 0 7 n_0_4_6_0)
      (any_drop_split _ _ 1 4 c_0_4_6x1
      (any_drop_split _ _ 5 6 c_0_4_6x2
      (any_drop_split _ _ 11 3 c_0_4_6x3
      (any_drop_split _ _ 14 1 (heavy_step (spec9) [0, 4, 6] 14 7 n_0_4_6_14)
      (any_drop_split _ _ 15 10 c_0_4_6x5
      (c_0_4_6x6)))))))

theorem c_0_4_8x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 4).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 8).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 10).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 12).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 14).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 15).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 18).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 19).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_8x12 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 8])).drop 20).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_8 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 8]) = false :=
  node_of_kids (spec9) [0, 4, 8] 7
    (any_drop_split _ _ 0 1 c_0_4_8x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 4, 8] 1 7 n_0_4_8_1)
      (any_drop_split _ _ 2 2 c_0_4_8x2
      (any_drop_split _ _ 4 3 c_0_4_8x3
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 4, 8] 7 7 n_0_4_8_7)
      (any_drop_split _ _ 8 2 c_0_4_8x5
      (any_drop_split _ _ 10 2 c_0_4_8x6
      (any_drop_split _ _ 12 2 c_0_4_8x7
      (any_drop_split _ _ 14 1 c_0_4_8x8
      (any_drop_split _ _ 15 3 c_0_4_8x9
      (any_drop_split _ _ 18 1 c_0_4_8x10
      (any_drop_split _ _ 19 1 c_0_4_8x11
      (c_0_4_8x12)))))))))))))

end Cyclic

end NineGram

end Conway99
