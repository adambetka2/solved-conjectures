module

public import Conway99.NineSearch.CyclicF

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem c_0_0_10_15_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 10, 15, 2])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_10_15_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 10, 15, 2])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_10_15_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 10, 15, 2]) = false :=
  node_of_kids (spec9) [0, 0, 10, 15, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_10_15_2x0
      (c_0_0_10_15_2x1))

theorem c_0_0_10_1_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 10, 1, 4])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_10_1_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 10, 1, 4])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_10_1_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 10, 1, 4]) = false :=
  node_of_kids (spec9) [0, 0, 10, 1, 4] 5
    (any_drop_split _ _ 0 3 c_0_0_10_1_4x0
      (c_0_0_10_1_4x1))

theorem c_0_0_10_34_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 10, 34, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_10_34_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 10, 34, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_10_34_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 10, 34, 0]) = false :=
  node_of_kids (spec9) [0, 0, 10, 34, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_10_34_0x0
      (c_0_0_10_34_0x1))

theorem c_0_0_10_6_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 10, 6, 3])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_10_6_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 10, 6, 3])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_10_6_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 10, 6, 3]) = false :=
  node_of_kids (spec9) [0, 0, 10, 6, 3] 5
    (any_drop_split _ _ 0 4 c_0_0_10_6_3x0
      (c_0_0_10_6_3x1))

theorem c_0_0_11_16_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 16, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_11_16_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 16, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_11_16_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 11, 16, 1]) = false :=
  node_of_kids (spec9) [0, 0, 11, 16, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_11_16_1x0
      (c_0_0_11_16_1x1))

theorem c_0_0_11_22_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 22, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_11_22_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 22, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_11_22_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 11, 22, 1]) = false :=
  node_of_kids (spec9) [0, 0, 11, 22, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_11_22_1x0
      (c_0_0_11_22_1x1))

theorem c_0_0_11_2_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 2, 1])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_11_2_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 2, 1])).drop 3).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_11_2_1x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 2, 1])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_11_2_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 11, 2, 1]) = false :=
  node_of_kids (spec9) [0, 0, 11, 2, 1] 5
    (any_drop_split _ _ 0 3 c_0_0_11_2_1x0
      (any_drop_split _ _ 3 2 c_0_0_11_2_1x1
      (c_0_0_11_2_1x2)))

theorem c_0_0_11_2_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 2, 2])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_11_2_2x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 2, 2])).drop 3).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_0_11_2_2x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 0, 11, 2, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_0_11_2_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 0, 11, 2, 2]) = false :=
  node_of_kids (spec9) [0, 0, 11, 2, 2] 5
    (any_drop_split _ _ 0 3 c_0_0_11_2_2x0
      (any_drop_split _ _ 3 2 c_0_0_11_2_2x1
      (c_0_0_11_2_2x2)))

theorem c_0_1_16_4_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 16, 4, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_16_4_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 16, 4, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_16_4_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 16, 4, 0]) = false :=
  node_of_kids (spec9) [0, 1, 16, 4, 0] 5
    (any_drop_split _ _ 0 4 c_0_1_16_4_0x0
      (c_0_1_16_4_0x1))

theorem c_0_2_0_15_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 0, 15, 2])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_0_15_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 0, 15, 2])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_0_15_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 0, 15, 2]) = false :=
  node_of_kids (spec9) [0, 2, 0, 15, 2] 5
    (any_drop_split _ _ 0 3 c_0_2_0_15_2x0
      (c_0_2_0_15_2x1))

theorem c_0_2_0_32_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 0, 32, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_0_32_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 0, 32, 0])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_0_32_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 0, 32, 0]) = false :=
  node_of_kids (spec9) [0, 2, 0, 32, 0] 5
    (any_drop_split _ _ 0 4 c_0_2_0_32_0x0
      (c_0_2_0_32_0x1))

theorem c_0_2_0_3_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 0, 3, 4])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_0_3_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 0, 3, 4])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_0_3_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 0, 3, 4]) = false :=
  node_of_kids (spec9) [0, 2, 0, 3, 4] 5
    (any_drop_split _ _ 0 3 c_0_2_0_3_4x0
      (c_0_2_0_3_4x1))

theorem c_0_2_0_8_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 0, 8, 3])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_0_8_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 0, 8, 3])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_0_8_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 0, 8, 3]) = false :=
  node_of_kids (spec9) [0, 2, 0, 8, 3] 5
    (any_drop_split _ _ 0 4 c_0_2_0_8_3x0
      (c_0_2_0_8_3x1))

theorem c_0_2_3_0_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 3, 0, 4])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_3_0_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 3, 0, 4])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_3_0_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 3, 0, 4]) = false :=
  node_of_kids (spec9) [0, 2, 3, 0, 4] 5
    (any_drop_split _ _ 0 3 c_0_2_3_0_4x0
      (c_0_2_3_0_4x1))

theorem c_0_2_7_4_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 7, 4, 0])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_7_4_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 7, 4, 0])).drop 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_7_4_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 7, 4, 0]) = false :=
  node_of_kids (spec9) [0, 2, 7, 4, 0] 5
    (any_drop_split _ _ 0 3 c_0_2_7_4_0x0
      (c_0_2_7_4_0x1))

theorem c_0_0_10_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 1])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_1x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 1])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_1x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 1])).drop 5).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_1x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 1])).drop 6).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_1x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 1])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 1]) = false :=
  node_of_kids (spec9) [0, 0, 10, 1] 6
    (any_drop_split _ _ 0 3 c_0_0_10_1x0
      (any_drop_split _ _ 3 1 c_0_0_10_1x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0, 10, 1] 4 6 n_0_0_10_1_4)
      (any_drop_split _ _ 5 1 c_0_0_10_1x3
      (any_drop_split _ _ 6 1 c_0_0_10_1x4
      (c_0_0_10_1x5))))))

theorem c_0_0_10_15x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 15])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_15x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 15])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_15x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 15])).drop 3).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_15x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 15])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 15]) = false :=
  node_of_kids (spec9) [0, 0, 10, 15] 6
    (any_drop_split _ _ 0 1 c_0_0_10_15x0
      (any_drop_split _ _ 1 1 c_0_0_10_15x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 10, 15] 2 6 n_0_0_10_15_2)
      (any_drop_split _ _ 3 4 c_0_0_10_15x3
      (c_0_0_10_15x4)))))

theorem c_0_0_10_18x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 18])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_18x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 18])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_18 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 18]) = false :=
  node_of_kids (spec9) [0, 0, 10, 18] 6
    (any_drop_split _ _ 0 4 c_0_0_10_18x0
      (c_0_0_10_18x1))

theorem c_0_0_10_20x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 20])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_20x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 20])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_20 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 20]) = false :=
  node_of_kids (spec9) [0, 0, 10, 20] 6
    (any_drop_split _ _ 0 3 c_0_0_10_20x0
      (c_0_0_10_20x1))

theorem c_0_0_10_25x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 25])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_25x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 25])).drop 1).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_25x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 25])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_25 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 25]) = false :=
  node_of_kids (spec9) [0, 0, 10, 25] 6
    (any_drop_split _ _ 0 1 c_0_0_10_25x0
      (any_drop_split _ _ 1 4 c_0_0_10_25x1
      (c_0_0_10_25x2)))

theorem c_0_0_10_3x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 3])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_3x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 3])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_3 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 3]) = false :=
  node_of_kids (spec9) [0, 0, 10, 3] 6
    (any_drop_split _ _ 0 4 c_0_0_10_3x0
      (c_0_0_10_3x1))

theorem c_0_0_10_34x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 34])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_34x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 34])).drop 3).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_34x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 34])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_34 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 34]) = false :=
  node_of_kids (spec9) [0, 0, 10, 34] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 10, 34] 0 6 n_0_0_10_34_0)
      (any_drop_split _ _ 1 2 c_0_0_10_34x1
      (any_drop_split _ _ 3 3 c_0_0_10_34x2
      (c_0_0_10_34x3))))

theorem c_0_0_10_39x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 39])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_39x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 39])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_39x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 39])).drop 5).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_39x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 39])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_39 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 39]) = false :=
  node_of_kids (spec9) [0, 0, 10, 39] 6
    (any_drop_split _ _ 0 3 c_0_0_10_39x0
      (any_drop_split _ _ 3 2 c_0_0_10_39x1
      (any_drop_split _ _ 5 1 c_0_0_10_39x2
      (c_0_0_10_39x3))))

theorem c_0_0_10_46x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 46])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_46x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 46])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_46 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 46]) = false :=
  node_of_kids (spec9) [0, 0, 10, 46] 6
    (any_drop_split _ _ 0 3 c_0_0_10_46x0
      (c_0_0_10_46x1))

theorem c_0_0_10_47x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 47])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_47x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 47])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_47 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 47]) = false :=
  node_of_kids (spec9) [0, 0, 10, 47] 6
    (any_drop_split _ _ 0 4 c_0_0_10_47x0
      (c_0_0_10_47x1))

theorem c_0_0_10_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 6])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_6x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 6])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_6x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 6])).drop 4).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_10_6x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 10, 6])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_10_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 10, 6]) = false :=
  node_of_kids (spec9) [0, 0, 10, 6] 6
    (any_drop_split _ _ 0 2 c_0_0_10_6x0
      (any_drop_split _ _ 2 1 c_0_0_10_6x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 10, 6] 3 6 n_0_0_10_6_3)
      (any_drop_split _ _ 4 2 c_0_0_10_6x3
      (c_0_0_10_6x4)))))

theorem c_0_0_11_16x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 16])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_16x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 16])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_16x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 16])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_16x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 16])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_11_16 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 11, 16]) = false :=
  node_of_kids (spec9) [0, 0, 11, 16] 6
    (any_drop_split _ _ 0 1 c_0_0_11_16x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 11, 16] 1 6 n_0_0_11_16_1)
      (any_drop_split _ _ 2 2 c_0_0_11_16x2
      (any_drop_split _ _ 4 1 c_0_0_11_16x3
      (c_0_0_11_16x4)))))

theorem c_0_0_11_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 2])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_2x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 2])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_2x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 2])).drop 5).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_2x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 2])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_11_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 11, 2]) = false :=
  node_of_kids (spec9) [0, 0, 11, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_11_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 11, 2] 1 6 n_0_0_11_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 11, 2] 2 6 n_0_0_11_2_2)
      (any_drop_split _ _ 3 2 c_0_0_11_2x3
      (any_drop_split _ _ 5 1 c_0_0_11_2x4
      (c_0_0_11_2x5))))))

theorem c_0_0_11_22x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 22])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_22x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 22])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_22x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 22])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_22x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 22])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_11_22 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 11, 22]) = false :=
  node_of_kids (spec9) [0, 0, 11, 22] 6
    (any_drop_split _ _ 0 1 c_0_0_11_22x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 11, 22] 1 6 n_0_0_11_22_1)
      (any_drop_split _ _ 2 2 c_0_0_11_22x2
      (any_drop_split _ _ 4 1 c_0_0_11_22x3
      (c_0_0_11_22x4)))))

theorem c_0_0_11_37x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 37])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_11_37x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 11, 37])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_11_37 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 11, 37]) = false :=
  node_of_kids (spec9) [0, 0, 11, 37] 6
    (any_drop_split _ _ 0 5 c_0_0_11_37x0
      (c_0_0_11_37x1))

theorem c_0_0_16_5x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 16, 5])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_16_5x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 16, 5])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_16_5 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 16, 5]) = false :=
  node_of_kids (spec9) [0, 0, 16, 5] 6
    (any_drop_split _ _ 0 4 c_0_0_16_5x0
      (c_0_0_16_5x1))

theorem c_0_1_11_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 11, 2])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_11_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 11, 2])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_11_2x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 11, 2])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_11_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 11, 2]) = false :=
  node_of_kids (spec9) [0, 1, 11, 2] 6
    (any_drop_split _ _ 0 2 c_0_1_11_2x0
      (any_drop_split _ _ 2 2 c_0_1_11_2x1
      (c_0_1_11_2x2)))

theorem c_0_1_11_30x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 11, 30])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_11_30x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 11, 30])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_11_30 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 11, 30]) = false :=
  node_of_kids (spec9) [0, 1, 11, 30] 6
    (any_drop_split _ _ 0 2 c_0_1_11_30x0
      (c_0_1_11_30x1))

theorem c_0_1_14_15x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 14, 15])).drop 0).take 18).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_14_15x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 14, 15])).drop 18).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_14_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 14, 15]) = false :=
  node_of_kids (spec9) [0, 1, 14, 15] 6
    (any_drop_split _ _ 0 18 c_0_1_14_15x0
      (c_0_1_14_15x1))

theorem c_0_1_16_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 0])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 0])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 0]) = false :=
  node_of_kids (spec9) [0, 1, 16, 0] 6
    (any_drop_split _ _ 0 4 c_0_1_16_0x0
      (c_0_1_16_0x1))

theorem c_0_1_16_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 1])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_1x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 1])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 1]) = false :=
  node_of_kids (spec9) [0, 1, 16, 1] 6
    (any_drop_split _ _ 0 5 c_0_1_16_1x0
      (c_0_1_16_1x1))

theorem c_0_1_16_12x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 12])).drop 0).take 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_12x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 12])).drop 8).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_12 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 12]) = false :=
  node_of_kids (spec9) [0, 1, 16, 12] 6
    (any_drop_split _ _ 0 8 c_0_1_16_12x0
      (c_0_1_16_12x1))

theorem c_0_1_16_16x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 16])).drop 0).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_16x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 16])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_16 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 16]) = false :=
  node_of_kids (spec9) [0, 1, 16, 16] 6
    (any_drop_split _ _ 0 6 c_0_1_16_16x0
      (c_0_1_16_16x1))

theorem c_0_1_16_18x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 18])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_18x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 18])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_18x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 18])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_18 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 18]) = false :=
  node_of_kids (spec9) [0, 1, 16, 18] 6
    (any_drop_split _ _ 0 3 c_0_1_16_18x0
      (any_drop_split _ _ 3 1 c_0_1_16_18x1
      (c_0_1_16_18x2)))

theorem c_0_1_16_24x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 24])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_24x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 24])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_24x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 24])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_24 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 24]) = false :=
  node_of_kids (spec9) [0, 1, 16, 24] 6
    (any_drop_split _ _ 0 3 c_0_1_16_24x0
      (any_drop_split _ _ 3 1 c_0_1_16_24x1
      (c_0_1_16_24x2)))

theorem c_0_1_16_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 32])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_32x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 32])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 32]) = false :=
  node_of_kids (spec9) [0, 1, 16, 32] 6
    (any_drop_split _ _ 0 3 c_0_1_16_32x0
      (c_0_1_16_32x1))

theorem c_0_1_16_4x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 4])).drop 1).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_4x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 4])).drop 4).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_4x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 4])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 4]) = false :=
  node_of_kids (spec9) [0, 1, 16, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 16, 4] 0 6 n_0_1_16_4_0)
      (any_drop_split _ _ 1 3 c_0_1_16_4x1
      (any_drop_split _ _ 4 1 c_0_1_16_4x2
      (c_0_1_16_4x3))))

theorem c_0_1_16_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 9])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_9x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 9])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_16_9x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 16, 9])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_16_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 16, 9]) = false :=
  node_of_kids (spec9) [0, 1, 16, 9] 6
    (any_drop_split _ _ 0 3 c_0_1_16_9x0
      (any_drop_split _ _ 3 1 c_0_1_16_9x1
      (c_0_1_16_9x2)))

theorem c_0_1_4_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 4, 0])).drop 0).take 10).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_4_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 4, 0])).drop 10).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_4_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 4, 0]) = false :=
  node_of_kids (spec9) [0, 1, 4, 0] 6
    (any_drop_split _ _ 0 10 c_0_1_4_0x0
      (c_0_1_4_0x1))

theorem c_0_2_0_11x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 11])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_11x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 11])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_11 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 11]) = false :=
  node_of_kids (spec9) [0, 2, 0, 11] 6
    (any_drop_split _ _ 0 4 c_0_2_0_11x0
      (c_0_2_0_11x1))

theorem c_0_2_0_15x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 15])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_15x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 15])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_15x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 15])).drop 3).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_15x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 15])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 15]) = false :=
  node_of_kids (spec9) [0, 2, 0, 15] 6
    (any_drop_split _ _ 0 1 c_0_2_0_15x0
      (any_drop_split _ _ 1 1 c_0_2_0_15x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 0, 15] 2 6 n_0_2_0_15_2)
      (any_drop_split _ _ 3 4 c_0_2_0_15x3
      (c_0_2_0_15x4)))))

theorem c_0_2_0_20x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 20])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_20x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 20])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_20 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 20]) = false :=
  node_of_kids (spec9) [0, 2, 0, 20] 6
    (any_drop_split _ _ 0 3 c_0_2_0_20x0
      (c_0_2_0_20x1))

theorem c_0_2_0_25x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 25])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_25x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 25])).drop 1).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_25x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 25])).drop 2).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_25x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 25])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_25 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 25]) = false :=
  node_of_kids (spec9) [0, 2, 0, 25] 6
    (any_drop_split _ _ 0 1 c_0_2_0_25x0
      (any_drop_split _ _ 1 1 c_0_2_0_25x1
      (any_drop_split _ _ 2 4 c_0_2_0_25x2
      (c_0_2_0_25x3))))

theorem c_0_2_0_27x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 27])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_27x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 27])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_27 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 27]) = false :=
  node_of_kids (spec9) [0, 2, 0, 27] 6
    (any_drop_split _ _ 0 5 c_0_2_0_27x0
      (c_0_2_0_27x1))

theorem c_0_2_0_3x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 3])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_3x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 3])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_3x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 3])).drop 5).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_3x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 3])).drop 6).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_3x5 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 3])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_3 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 3]) = false :=
  node_of_kids (spec9) [0, 2, 0, 3] 6
    (any_drop_split _ _ 0 2 c_0_2_0_3x0
      (any_drop_split _ _ 2 2 c_0_2_0_3x1
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 0, 3] 4 6 n_0_2_0_3_4)
      (any_drop_split _ _ 5 1 c_0_2_0_3x3
      (any_drop_split _ _ 6 1 c_0_2_0_3x4
      (c_0_2_0_3x5))))))

theorem c_0_2_0_32x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 32])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_32x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 32])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_32x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 32])).drop 4).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_32x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 32])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 32]) = false :=
  node_of_kids (spec9) [0, 2, 0, 32] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 0, 32] 0 6 n_0_2_0_32_0)
      (any_drop_split _ _ 1 2 c_0_2_0_32x1
      (any_drop_split _ _ 3 1 c_0_2_0_32x2
      (any_drop_split _ _ 4 3 c_0_2_0_32x3
      (c_0_2_0_32x4)))))

theorem c_0_2_0_37x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 37])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_37x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 37])).drop 2).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_37x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 37])).drop 5).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_37x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 37])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_37 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 37]) = false :=
  node_of_kids (spec9) [0, 2, 0, 37] 6
    (any_drop_split _ _ 0 2 c_0_2_0_37x0
      (any_drop_split _ _ 2 3 c_0_2_0_37x1
      (any_drop_split _ _ 5 1 c_0_2_0_37x2
      (c_0_2_0_37x3))))

theorem c_0_2_0_46x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 46])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_46x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 46])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_46 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 46]) = false :=
  node_of_kids (spec9) [0, 2, 0, 46] 6
    (any_drop_split _ _ 0 2 c_0_2_0_46x0
      (c_0_2_0_46x1))

theorem c_0_2_0_50x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 50])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_50x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 50])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_50 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 50]) = false :=
  node_of_kids (spec9) [0, 2, 0, 50] 6
    (any_drop_split _ _ 0 3 c_0_2_0_50x0
      (c_0_2_0_50x1))

theorem c_0_2_0_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 8])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_8x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 8])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_8x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 8])).drop 4).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_0_8x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 0, 8])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_0_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 0, 8]) = false :=
  node_of_kids (spec9) [0, 2, 0, 8] 6
    (any_drop_split _ _ 0 2 c_0_2_0_8x0
      (any_drop_split _ _ 2 1 c_0_2_0_8x1
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 2, 0, 8] 3 6 n_0_2_0_8_3)
      (any_drop_split _ _ 4 3 c_0_2_0_8x3
      (c_0_2_0_8x4)))))

theorem c_0_2_14_5x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 14, 5])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_14_5x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 14, 5])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_14_5 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 14, 5]) = false :=
  node_of_kids (spec9) [0, 2, 14, 5] 6
    (any_drop_split _ _ 0 2 c_0_2_14_5x0
      (c_0_2_14_5x1))

theorem c_0_2_14_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 14, 7])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_14_7x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 14, 7])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_14_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 14, 7]) = false :=
  node_of_kids (spec9) [0, 2, 14, 7] 6
    (any_drop_split _ _ 0 2 c_0_2_14_7x0
      (c_0_2_14_7x1))

theorem c_0_2_3_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 0])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_3_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 0])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_3_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 0])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_3_0x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 0])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_3_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 3, 0]) = false :=
  node_of_kids (spec9) [0, 2, 3, 0] 6
    (any_drop_split _ _ 0 2 c_0_2_3_0x0
      (any_drop_split _ _ 2 1 c_0_2_3_0x1
      (any_drop_split _ _ 3 1 c_0_2_3_0x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 3, 0] 4 6 n_0_2_3_0_4)
      (c_0_2_3_0x4)))))

theorem c_0_2_3_15x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 15])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_3_15x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 15])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_3_15 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 3, 15]) = false :=
  node_of_kids (spec9) [0, 2, 3, 15] 6
    (any_drop_split _ _ 0 3 c_0_2_3_15x0
      (c_0_2_3_15x1))

theorem c_0_2_3_21x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 21])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_3_21x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 21])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_3_21 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 3, 21]) = false :=
  node_of_kids (spec9) [0, 2, 3, 21] 6
    (any_drop_split _ _ 0 3 c_0_2_3_21x0
      (c_0_2_3_21x1))

theorem c_0_2_3_26x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 26])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_3_26x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 26])).drop 2).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_3_26x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 3, 26])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_3_26 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 3, 26]) = false :=
  node_of_kids (spec9) [0, 2, 3, 26] 6
    (any_drop_split _ _ 0 2 c_0_2_3_26x0
      (any_drop_split _ _ 2 1 c_0_2_3_26x1
      (c_0_2_3_26x2)))

theorem c_0_2_7_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 7, 32])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_7_32x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 7, 32])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_7_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 7, 32]) = false :=
  node_of_kids (spec9) [0, 2, 7, 32] 6
    (any_drop_split _ _ 0 3 c_0_2_7_32x0
      (c_0_2_7_32x1))

theorem c_0_2_7_4x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 7, 4])).drop 1).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_7_4x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 7, 4])).drop 3).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_7_4x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 7, 4])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_7_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 7, 4]) = false :=
  node_of_kids (spec9) [0, 2, 7, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 7, 4] 0 6 n_0_2_7_4_0)
      (any_drop_split _ _ 1 2 c_0_2_7_4x1
      (any_drop_split _ _ 3 1 c_0_2_7_4x2
      (c_0_2_7_4x3))))

theorem c_0_2_7_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 7, 8])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_7_8x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 7, 8])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_7_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 7, 8]) = false :=
  node_of_kids (spec9) [0, 2, 7, 8] 6
    (any_drop_split _ _ 0 3 c_0_2_7_8x0
      (c_0_2_7_8x1))

theorem c_0_3_0_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 0, 0])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_0_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 0, 0])).drop 5).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_0_0x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 0, 0])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_0_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 0, 0]) = false :=
  node_of_kids (spec9) [0, 3, 0, 0] 6
    (any_drop_split _ _ 0 5 c_0_3_0_0x0
      (any_drop_split _ _ 5 1 c_0_3_0_0x1
      (c_0_3_0_0x2)))

theorem c_0_0_10x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 2).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 4).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 7).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 12).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 16).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 19).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 21).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x15 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 26).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 29).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 35).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 40).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x23 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 48).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_10x24 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 10])).drop 53).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 10]) = false :=
  node_of_kids (spec9) [0, 0, 10] 7
    (any_drop_split _ _ 0 1 c_0_0_10x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0, 10] 1 7 n_0_0_10_1)
      (any_drop_split _ _ 2 1 c_0_0_10x2
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0, 10] 3 7 n_0_0_10_3)
      (any_drop_split _ _ 4 2 c_0_0_10x4
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0, 10] 6 7 n_0_0_10_6)
      (any_drop_split _ _ 7 5 c_0_0_10x6
      (any_drop_split _ _ 12 3 c_0_0_10x7
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 0, 10] 15 7 n_0_0_10_15)
      (any_drop_split _ _ 16 2 c_0_0_10x9
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 0, 10] 18 7 n_0_0_10_18)
      (any_drop_split _ _ 19 1 c_0_0_10x11
      (any_drop_split _ _ 20 1 (heavy_step (spec9) [0, 0, 10] 20 7 n_0_0_10_20)
      (any_drop_split _ _ 21 4 c_0_0_10x13
      (any_drop_split _ _ 25 1 (heavy_step (spec9) [0, 0, 10] 25 7 n_0_0_10_25)
      (any_drop_split _ _ 26 3 c_0_0_10x15
      (any_drop_split _ _ 29 5 c_0_0_10x16
      (any_drop_split _ _ 34 1 (heavy_step (spec9) [0, 0, 10] 34 7 n_0_0_10_34)
      (any_drop_split _ _ 35 4 c_0_0_10x18
      (any_drop_split _ _ 39 1 (heavy_step (spec9) [0, 0, 10] 39 7 n_0_0_10_39)
      (any_drop_split _ _ 40 6 c_0_0_10x20
      (any_drop_split _ _ 46 1 (heavy_step (spec9) [0, 0, 10] 46 7 n_0_0_10_46)
      (any_drop_split _ _ 47 1 (heavy_step (spec9) [0, 0, 10] 47 7 n_0_0_10_47)
      (any_drop_split _ _ 48 5 c_0_0_10x23
      (c_0_0_10x24)))))))))))))))))))))))))

theorem c_0_0_11x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 11])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_11x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 11])).drop 3).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_11x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 11])).drop 10).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_11x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 11])).drop 17).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_11x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 11])).drop 23).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_11x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 11])).drop 34).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_11x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 11])).drop 38).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_11x11 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 11])).drop 47).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 11]) = false :=
  node_of_kids (spec9) [0, 0, 11] 7
    (any_drop_split _ _ 0 2 c_0_0_11x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 11] 2 7 n_0_0_11_2)
      (any_drop_split _ _ 3 7 c_0_0_11x2
      (any_drop_split _ _ 10 6 c_0_0_11x3
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 0, 11] 16 7 n_0_0_11_16)
      (any_drop_split _ _ 17 5 c_0_0_11x5
      (any_drop_split _ _ 22 1 (heavy_step (spec9) [0, 0, 11] 22 7 n_0_0_11_22)
      (any_drop_split _ _ 23 11 c_0_0_11x7
      (any_drop_split _ _ 34 3 c_0_0_11x8
      (any_drop_split _ _ 37 1 (heavy_step (spec9) [0, 0, 11] 37 7 n_0_0_11_37)
      (any_drop_split _ _ 38 9 c_0_0_11x10
      (c_0_0_11x11))))))))))))

theorem c_0_0_16x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 16])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_16x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 16])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_16x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 16])).drop 2).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_16x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 16])).drop 6).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_16x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 16])).drop 17).take 16).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_16x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 16])).drop 33).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_16x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 16])).drop 36).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_16 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 16]) = false :=
  node_of_kids (spec9) [0, 0, 16] 7
    (any_drop_split _ _ 0 1 c_0_0_16x0
      (any_drop_split _ _ 1 1 c_0_0_16x1
      (any_drop_split _ _ 2 3 c_0_0_16x2
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0, 16] 5 7 n_0_0_16_5)
      (any_drop_split _ _ 6 11 c_0_0_16x4
      (any_drop_split _ _ 17 16 c_0_0_16x5
      (any_drop_split _ _ 33 3 c_0_0_16x6
      (c_0_0_16x7))))))))

theorem c_0_1_11x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 11])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_11x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 11])).drop 3).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_11x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 11])).drop 10).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_11x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 11])).drop 14).take 16).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_11x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 11])).drop 31).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_11x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 11])).drop 38).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_11x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 11])).drop 42).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 11]) = false :=
  node_of_kids (spec9) [0, 1, 11] 7
    (any_drop_split _ _ 0 2 c_0_1_11x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1, 11] 2 7 n_0_1_11_2)
      (any_drop_split _ _ 3 7 c_0_1_11x2
      (any_drop_split _ _ 10 4 c_0_1_11x3
      (any_drop_split _ _ 14 16 c_0_1_11x4
      (any_drop_split _ _ 30 1 (heavy_step (spec9) [0, 1, 11] 30 7 n_0_1_11_30)
      (any_drop_split _ _ 31 7 c_0_1_11x6
      (any_drop_split _ _ 38 4 c_0_1_11x7
      (c_0_1_11x8)))))))))

theorem c_0_1_14x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 14])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_14x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 14])).drop 2).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_14x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 14])).drop 5).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_14x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 14])).drop 7).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_14x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 14])).drop 10).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_14x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 14])).drop 13).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_14x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 14])).drop 16).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_14x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 14])).drop 27).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_14 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 14]) = false :=
  node_of_kids (spec9) [0, 1, 14] 7
    (any_drop_split _ _ 0 2 c_0_1_14x0
      (any_drop_split _ _ 2 3 c_0_1_14x1
      (any_drop_split _ _ 5 2 c_0_1_14x2
      (any_drop_split _ _ 7 3 c_0_1_14x3
      (any_drop_split _ _ 10 3 c_0_1_14x4
      (any_drop_split _ _ 13 2 c_0_1_14x5
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 1, 14] 15 7 n_0_1_14_15)
      (any_drop_split _ _ 16 11 c_0_1_14x7
      (c_0_1_14x8)))))))))

theorem c_0_1_16x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 2).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 5).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 8).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 10).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 13).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 17).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 19).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 23).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 25).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x17 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 31).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x19 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 33).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 36).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x21 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 38).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x22 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 45).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_16x23 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 16])).drop 47).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_16 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 16]) = false :=
  node_of_kids (spec9) [0, 1, 16] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 16] 0 7 n_0_1_16_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 16] 1 7 n_0_1_16_1)
      (any_drop_split _ _ 2 2 c_0_1_16x2
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 16] 4 7 n_0_1_16_4)
      (any_drop_split _ _ 5 3 c_0_1_16x4
      (any_drop_split _ _ 8 1 c_0_1_16x5
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 1, 16] 9 7 n_0_1_16_9)
      (any_drop_split _ _ 10 2 c_0_1_16x7
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 1, 16] 12 7 n_0_1_16_12)
      (any_drop_split _ _ 13 3 c_0_1_16x9
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 1, 16] 16 7 n_0_1_16_16)
      (any_drop_split _ _ 17 1 c_0_1_16x11
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 1, 16] 18 7 n_0_1_16_18)
      (any_drop_split _ _ 19 4 c_0_1_16x13
      (any_drop_split _ _ 23 1 c_0_1_16x14
      (any_drop_split _ _ 24 1 (heavy_step (spec9) [0, 1, 16] 24 7 n_0_1_16_24)
      (any_drop_split _ _ 25 6 c_0_1_16x16
      (any_drop_split _ _ 31 1 c_0_1_16x17
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 1, 16] 32 7 n_0_1_16_32)
      (any_drop_split _ _ 33 3 c_0_1_16x19
      (any_drop_split _ _ 36 2 c_0_1_16x20
      (any_drop_split _ _ 38 7 c_0_1_16x21
      (any_drop_split _ _ 45 2 c_0_1_16x22
      (c_0_1_16x23))))))))))))))))))))))))

theorem c_0_1_4x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 4])).drop 1).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 4])).drop 3).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 4])).drop 7).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_4x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 4])).drop 12).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_4x5 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 4])).drop 18).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 4]) = false :=
  node_of_kids (spec9) [0, 1, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 4] 0 7 n_0_1_4_0)
      (any_drop_split _ _ 1 2 c_0_1_4x1
      (any_drop_split _ _ 3 4 c_0_1_4x2
      (any_drop_split _ _ 7 5 c_0_1_4x3
      (any_drop_split _ _ 12 6 c_0_1_4x4
      (c_0_1_4x5))))))

theorem c_0_2_0x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 0).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 4).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 9).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 12).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 16).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 21).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 26).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 28).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x16 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 33).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x18 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 38).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x20 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 47).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_0x22 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 0])).drop 51).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 0]) = false :=
  node_of_kids (spec9) [0, 2, 0] 7
    (any_drop_split _ _ 0 3 c_0_2_0x0
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 2, 0] 3 7 n_0_2_0_3)
      (any_drop_split _ _ 4 4 c_0_2_0x2
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 2, 0] 8 7 n_0_2_0_8)
      (any_drop_split _ _ 9 2 c_0_2_0x4
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 2, 0] 11 7 n_0_2_0_11)
      (any_drop_split _ _ 12 3 c_0_2_0x6
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 2, 0] 15 7 n_0_2_0_15)
      (any_drop_split _ _ 16 4 c_0_2_0x8
      (any_drop_split _ _ 20 1 (heavy_step (spec9) [0, 2, 0] 20 7 n_0_2_0_20)
      (any_drop_split _ _ 21 4 c_0_2_0x10
      (any_drop_split _ _ 25 1 (heavy_step (spec9) [0, 2, 0] 25 7 n_0_2_0_25)
      (any_drop_split _ _ 26 1 c_0_2_0x12
      (any_drop_split _ _ 27 1 (heavy_step (spec9) [0, 2, 0] 27 7 n_0_2_0_27)
      (any_drop_split _ _ 28 4 c_0_2_0x14
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 2, 0] 32 7 n_0_2_0_32)
      (any_drop_split _ _ 33 4 c_0_2_0x16
      (any_drop_split _ _ 37 1 (heavy_step (spec9) [0, 2, 0] 37 7 n_0_2_0_37)
      (any_drop_split _ _ 38 8 c_0_2_0x18
      (any_drop_split _ _ 46 1 (heavy_step (spec9) [0, 2, 0] 46 7 n_0_2_0_46)
      (any_drop_split _ _ 47 3 c_0_2_0x20
      (any_drop_split _ _ 50 1 (heavy_step (spec9) [0, 2, 0] 50 7 n_0_2_0_50)
      (c_0_2_0x22)))))))))))))))))))))))

theorem c_0_2_14x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 2).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 3).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 4).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 6).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 8).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 11).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 12).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 13).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x12 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 14).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_14x13 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 14])).drop 15).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_14 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 14]) = false :=
  node_of_kids (spec9) [0, 2, 14] 7
    (any_drop_split _ _ 0 1 c_0_2_14x0
      (any_drop_split _ _ 1 1 c_0_2_14x1
      (any_drop_split _ _ 2 1 c_0_2_14x2
      (any_drop_split _ _ 3 1 c_0_2_14x3
      (any_drop_split _ _ 4 1 c_0_2_14x4
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2, 14] 5 7 n_0_2_14_5)
      (any_drop_split _ _ 6 1 c_0_2_14x6
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 2, 14] 7 7 n_0_2_14_7)
      (any_drop_split _ _ 8 3 c_0_2_14x8
      (any_drop_split _ _ 11 1 c_0_2_14x9
      (any_drop_split _ _ 12 1 c_0_2_14x10
      (any_drop_split _ _ 13 1 c_0_2_14x11
      (any_drop_split _ _ 14 1 c_0_2_14x12
      (c_0_2_14x13))))))))))))))

theorem c_0_2_16x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 16])).drop 0).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_16x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 16])).drop 3).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_16x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 16])).drop 5).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_16x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 16])).drop 9).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_16x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 16])).drop 18).take 13).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_16x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 16])).drop 31).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_16x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 16])).drop 34).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_16 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 16]) = false :=
  node_of_kids (spec9) [0, 2, 16] 7
    (any_drop_split _ _ 0 3 c_0_2_16x0
      (any_drop_split _ _ 3 2 c_0_2_16x1
      (any_drop_split _ _ 5 4 c_0_2_16x2
      (any_drop_split _ _ 9 9 c_0_2_16x3
      (any_drop_split _ _ 18 13 c_0_2_16x4
      (any_drop_split _ _ 31 3 c_0_2_16x5
      (c_0_2_16x6)))))))

theorem c_0_2_3x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 3])).drop 1).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_3x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 3])).drop 10).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_3x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 3])).drop 16).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_3x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 3])).drop 22).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_3x8 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 3])).drop 27).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 3]) = false :=
  node_of_kids (spec9) [0, 2, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2, 3] 0 7 n_0_2_3_0)
      (any_drop_split _ _ 1 9 c_0_2_3x1
      (any_drop_split _ _ 10 5 c_0_2_3x2
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 2, 3] 15 7 n_0_2_3_15)
      (any_drop_split _ _ 16 5 c_0_2_3x4
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 2, 3] 21 7 n_0_2_3_21)
      (any_drop_split _ _ 22 4 c_0_2_3x6
      (any_drop_split _ _ 26 1 (heavy_step (spec9) [0, 2, 3] 26 7 n_0_2_3_26)
      (c_0_2_3x8)))))))))

theorem c_0_2_7x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 0).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 5).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_7x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 9).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_7x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 18).take 12).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_7x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 30).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_7x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 33).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_7x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 36).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_7x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 40).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_7x11 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 7])).drop 49).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 7]) = false :=
  node_of_kids (spec9) [0, 2, 7] 7
    (any_drop_split _ _ 0 4 c_0_2_7x0
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2, 7] 4 7 n_0_2_7_4)
      (any_drop_split _ _ 5 3 c_0_2_7x2
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 2, 7] 8 7 n_0_2_7_8)
      (any_drop_split _ _ 9 9 c_0_2_7x4
      (any_drop_split _ _ 18 12 c_0_2_7x5
      (any_drop_split _ _ 30 2 c_0_2_7x6
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 2, 7] 32 7 n_0_2_7_32)
      (any_drop_split _ _ 33 3 c_0_2_7x8
      (any_drop_split _ _ 36 4 c_0_2_7x9
      (any_drop_split _ _ 40 9 c_0_2_7x10
      (c_0_2_7x11))))))))))))

theorem c_0_3_0x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 0])).drop 1).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 0])).drop 5).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_0x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 0])).drop 15).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_0x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 0])).drop 23).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_0x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 0])).drop 31).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_0x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 0])).drop 36).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_0x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 0])).drop 41).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 0]) = false :=
  node_of_kids (spec9) [0, 3, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 0] 0 7 n_0_3_0_0)
      (any_drop_split _ _ 1 4 c_0_3_0x1
      (any_drop_split _ _ 5 10 c_0_3_0x2
      (any_drop_split _ _ 15 8 c_0_3_0x3
      (any_drop_split _ _ 23 8 c_0_3_0x4
      (any_drop_split _ _ 31 5 c_0_3_0x5
      (any_drop_split _ _ 36 5 c_0_3_0x6
      (c_0_3_0x7))))))))

theorem c_0_3_3x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 3])).drop 0).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_3x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 3])).drop 4).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_3x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 3])).drop 11).take 19).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_3x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 3])).drop 30).take 13).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_3x4 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 3])).drop 43).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_3 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 3]) = false :=
  node_of_kids (spec9) [0, 3, 3] 7
    (any_drop_split _ _ 0 4 c_0_3_3x0
      (any_drop_split _ _ 4 7 c_0_3_3x1
      (any_drop_split _ _ 11 19 c_0_3_3x2
      (any_drop_split _ _ 30 13 c_0_3_3x3
      (c_0_3_3x4)))))

end Cyclic

end NineGram

end Conway99
