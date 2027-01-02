module

public import Conway99.NineSearch.CyclicA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem c_0_1_0_0_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 0, 0])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_0_0_0x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 0, 0])).drop 4).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_0_0_0x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 0, 0])).drop 5).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_0_0_0x3 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 0, 0])).drop 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_0_0_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 0, 0, 0]) = false :=
  node_of_kids (spec9) [0, 1, 0, 0, 0] 5
    (any_drop_split _ _ 0 4 c_0_1_0_0_0x0
      (any_drop_split _ _ 4 1 c_0_1_0_0_0x1
      (any_drop_split _ _ 5 1 c_0_1_0_0_0x2
      (c_0_1_0_0_0x3))))

theorem c_0_1_0_0_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 0, 5])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_0_0_5x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 0, 5])).drop 4).take 1).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_0_0_5x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 0, 5])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_0_0_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 0, 0, 5]) = false :=
  node_of_kids (spec9) [0, 1, 0, 0, 5] 5
    (any_drop_split _ _ 0 4 c_0_1_0_0_5x0
      (any_drop_split _ _ 4 1 c_0_1_0_0_5x1
      (c_0_1_0_0_5x2)))

theorem c_0_1_0_1_4x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 1, 4])).drop 0).take 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_1_0_1_4x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 1, 4])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_0_1_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 0, 1, 4]) = false :=
  node_of_kids (spec9) [0, 1, 0, 1, 4] 5
    (any_drop_split _ _ 0 5 c_0_1_0_1_4x0
      (c_0_1_0_1_4x1))

theorem c_0_1_0_1_5x0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 1, 5])).drop 0).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_0_1_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 0, 1, 5]) = false :=
  node_of_kids (spec9) [0, 1, 0, 1, 5] 5
    (c_0_1_0_1_5x0)

theorem c_0_1_0_39_4x0 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 1, 0, 39, 4])).drop 0).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_1_0_39_4 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 1, 0, 39, 4]) = false :=
  node_of_kids (spec9) [0, 1, 0, 39, 4] 5
    (c_0_1_0_39_4x0)

theorem c_0_2_1_16_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 16, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_1_16_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 16, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_1_16_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 1, 16, 1]) = false :=
  node_of_kids (spec9) [0, 2, 1, 16, 1] 5
    (any_drop_split _ _ 0 4 c_0_2_1_16_1x0
      (c_0_2_1_16_1x1))

theorem c_0_2_1_22_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 22, 1])).drop 0).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_1_22_1x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 22, 1])).drop 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_1_22_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 1, 22, 1]) = false :=
  node_of_kids (spec9) [0, 2, 1, 22, 1] 5
    (any_drop_split _ _ 0 4 c_0_2_1_22_1x0
      (c_0_2_1_22_1x1))

theorem c_0_2_1_7_1x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 7, 1])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_1_7_1x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 7, 1])).drop 3).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_1_7_1x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 7, 1])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_1_7_1 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 1, 7, 1]) = false :=
  node_of_kids (spec9) [0, 2, 1, 7, 1] 5
    (any_drop_split _ _ 0 3 c_0_2_1_7_1x0
      (any_drop_split _ _ 3 2 c_0_2_1_7_1x1
      (c_0_2_1_7_1x2)))

theorem c_0_2_1_7_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 7, 2])).drop 0).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_1_7_2x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 7, 2])).drop 3).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_2_1_7_2x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 2, 1, 7, 2])).drop 5).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_2_1_7_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 2, 1, 7, 2]) = false :=
  node_of_kids (spec9) [0, 2, 1, 7, 2] 5
    (any_drop_split _ _ 0 3 c_0_2_1_7_2x0
      (any_drop_split _ _ 3 2 c_0_2_1_7_2x1
      (c_0_2_1_7_2x2)))

theorem c_0_3_15_1_14x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 14])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_1_14x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 14])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_1_14 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 1, 14]) = false :=
  node_of_kids (spec9) [0, 3, 15, 1, 14] 5
    (any_drop_split _ _ 0 2 c_0_3_15_1_14x0
      (c_0_3_15_1_14x1))

theorem c_0_3_15_1_17x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 17])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_1_17x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 17])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_1_17 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 1, 17]) = false :=
  node_of_kids (spec9) [0, 3, 15, 1, 17] 5
    (any_drop_split _ _ 0 2 c_0_3_15_1_17x0
      (c_0_3_15_1_17x1))

theorem c_0_3_15_1_21x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 21])).drop 0).take 9).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_1_21x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 21])).drop 9).take 7).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_1_21x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 21])).drop 16).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_1_21 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 1, 21]) = false :=
  node_of_kids (spec9) [0, 3, 15, 1, 21] 5
    (any_drop_split _ _ 0 9 c_0_3_15_1_21x0
      (any_drop_split _ _ 9 7 c_0_3_15_1_21x1
      (c_0_3_15_1_21x2)))

theorem c_0_3_15_1_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_1_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_1_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 1, 3]) = false :=
  node_of_kids (spec9) [0, 3, 15, 1, 3] 5
    (any_drop_split _ _ 0 2 c_0_3_15_1_3x0
      (c_0_3_15_1_3x1))

theorem c_0_3_15_1_9x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 9])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_1_9x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 1, 9])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_1_9 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 1, 9]) = false :=
  node_of_kids (spec9) [0, 3, 15, 1, 9] 5
    (any_drop_split _ _ 0 2 c_0_3_15_1_9x0
      (c_0_3_15_1_9x1))

theorem c_0_3_15_2_11x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 11])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_2_11x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 11])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_2_11 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 2, 11]) = false :=
  node_of_kids (spec9) [0, 3, 15, 2, 11] 5
    (any_drop_split _ _ 0 2 c_0_3_15_2_11x0
      (c_0_3_15_2_11x1))

theorem c_0_3_15_2_12x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 12])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_2_12x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 12])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_2_12 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 2, 12]) = false :=
  node_of_kids (spec9) [0, 3, 15, 2, 12] 5
    (any_drop_split _ _ 0 2 c_0_3_15_2_12x0
      (c_0_3_15_2_12x1))

theorem c_0_3_15_2_18x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 18])).drop 0).take 11).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_2_18x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 18])).drop 11).take 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_2_18x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 18])).drop 17).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_2_18 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 2, 18]) = false :=
  node_of_kids (spec9) [0, 3, 15, 2, 18] 5
    (any_drop_split _ _ 0 11 c_0_3_15_2_18x0
      (any_drop_split _ _ 11 6 c_0_3_15_2_18x1
      (c_0_3_15_2_18x2)))

theorem c_0_3_15_2_21x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 21])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_2_21x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 21])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_2_21 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 2, 21]) = false :=
  node_of_kids (spec9) [0, 3, 15, 2, 21] 5
    (any_drop_split _ _ 0 2 c_0_3_15_2_21x0
      (c_0_3_15_2_21x1))

theorem c_0_3_15_2_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_2_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 2, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_2_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 2, 3]) = false :=
  node_of_kids (spec9) [0, 3, 15, 2, 3] 5
    (any_drop_split _ _ 0 2 c_0_3_15_2_3x0
      (c_0_3_15_2_3x1))

theorem c_0_3_15_4_0x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 0])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_4_0x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 0])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_4_0 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 4, 0]) = false :=
  node_of_kids (spec9) [0, 3, 15, 4, 0] 5
    (any_drop_split _ _ 0 2 c_0_3_15_4_0x0
      (c_0_3_15_4_0x1))

theorem c_0_3_15_4_12x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 12])).drop 0).take 7).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_4_12x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 12])).drop 7).take 10).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_4_12x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 12])).drop 17).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_4_12 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 4, 12]) = false :=
  node_of_kids (spec9) [0, 3, 15, 4, 12] 5
    (any_drop_split _ _ 0 7 c_0_3_15_4_12x0
      (any_drop_split _ _ 7 10 c_0_3_15_4_12x1
      (c_0_3_15_4_12x2)))

theorem c_0_3_15_4_13x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 13])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_4_13x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 13])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_4_13 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 4, 13]) = false :=
  node_of_kids (spec9) [0, 3, 15, 4, 13] 5
    (any_drop_split _ _ 0 2 c_0_3_15_4_13x0
      (c_0_3_15_4_13x1))

theorem c_0_3_15_4_18x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 18])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_4_18x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 18])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_4_18 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 4, 18]) = false :=
  node_of_kids (spec9) [0, 3, 15, 4, 18] 5
    (any_drop_split _ _ 0 2 c_0_3_15_4_18x0
      (c_0_3_15_4_18x1))

theorem c_0_3_15_4_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_4_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 4, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_4_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 4, 5]) = false :=
  node_of_kids (spec9) [0, 3, 15, 4, 5] 5
    (any_drop_split _ _ 0 2 c_0_3_15_4_5x0
      (c_0_3_15_4_5x1))

theorem c_0_3_15_5_15x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 15])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_15x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 15])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_5_15 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 5, 15]) = false :=
  node_of_kids (spec9) [0, 3, 15, 5, 15] 5
    (any_drop_split _ _ 0 2 c_0_3_15_5_15x0
      (c_0_3_15_5_15x1))

theorem c_0_3_15_5_16x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 16])).drop 0).take 9).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_16x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 16])).drop 9).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_5_16 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 5, 16]) = false :=
  node_of_kids (spec9) [0, 3, 15, 5, 16] 5
    (any_drop_split _ _ 0 9 c_0_3_15_5_16x0
      (c_0_3_15_5_16x1))

theorem c_0_3_15_5_17x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 17])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_17x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 17])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_5_17 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 5, 17]) = false :=
  node_of_kids (spec9) [0, 3, 15, 5, 17] 5
    (any_drop_split _ _ 0 2 c_0_3_15_5_17x0
      (c_0_3_15_5_17x1))

theorem c_0_3_15_5_18x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 18])).drop 0).take 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_18x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 18])).drop 6).take 6).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_18x2 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 18])).drop 12).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_18x3 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 18])).drop 15).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_18x4 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 18])).drop 17).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_18x5 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 18])).drop 20).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_18x6 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 18])).drop 23).take 3).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_5_18x7 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 5, 18])).drop 26).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_5_18 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 5, 18]) = false :=
  node_of_kids (spec9) [0, 3, 15, 5, 18] 5
    (any_drop_split _ _ 0 6 c_0_3_15_5_18x0
      (any_drop_split _ _ 6 6 c_0_3_15_5_18x1
      (any_drop_split _ _ 12 3 c_0_3_15_5_18x2
      (any_drop_split _ _ 15 2 c_0_3_15_5_18x3
      (any_drop_split _ _ 17 3 c_0_3_15_5_18x4
      (any_drop_split _ _ 20 3 c_0_3_15_5_18x5
      (any_drop_split _ _ 23 3 c_0_3_15_5_18x6
      (c_0_3_15_5_18x7))))))))

theorem c_0_3_15_6_15x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 15])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_6_15x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 15])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_6_15 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 6, 15]) = false :=
  node_of_kids (spec9) [0, 3, 15, 6, 15] 5
    (any_drop_split _ _ 0 2 c_0_3_15_6_15x0
      (c_0_3_15_6_15x1))

theorem c_0_3_15_6_16x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 16])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_6_16x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 16])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_6_16 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 6, 16]) = false :=
  node_of_kids (spec9) [0, 3, 15, 6, 16] 5
    (any_drop_split _ _ 0 2 c_0_3_15_6_16x0
      (c_0_3_15_6_16x1))

theorem c_0_3_15_6_2x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 2])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_6_2x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 2])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_6_2 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 6, 2]) = false :=
  node_of_kids (spec9) [0, 3, 15, 6, 2] 5
    (any_drop_split _ _ 0 2 c_0_3_15_6_2x0
      (c_0_3_15_6_2x1))

theorem c_0_3_15_6_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 3])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_6_3x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 3])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_6_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 6, 3]) = false :=
  node_of_kids (spec9) [0, 3, 15, 6, 3] 5
    (any_drop_split _ _ 0 2 c_0_3_15_6_3x0
      (c_0_3_15_6_3x1))

theorem c_0_3_15_6_9x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 9])).drop 0).take 7).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_6_9x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 9])).drop 7).take 8).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_6_9x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 6, 9])).drop 15).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_6_9 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 6, 9]) = false :=
  node_of_kids (spec9) [0, 3, 15, 6, 9] 5
    (any_drop_split _ _ 0 7 c_0_3_15_6_9x0
      (any_drop_split _ _ 7 8 c_0_3_15_6_9x1
      (c_0_3_15_6_9x2)))

theorem c_0_3_15_7_10x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 10])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_7_10x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 10])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_7_10 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 7, 10]) = false :=
  node_of_kids (spec9) [0, 3, 15, 7, 10] 5
    (any_drop_split _ _ 0 2 c_0_3_15_7_10x0
      (c_0_3_15_7_10x1))

theorem c_0_3_15_7_15x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 15])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_7_15x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 15])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_7_15 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 7, 15]) = false :=
  node_of_kids (spec9) [0, 3, 15, 7, 15] 5
    (any_drop_split _ _ 0 2 c_0_3_15_7_15x0
      (c_0_3_15_7_15x1))

theorem c_0_3_15_7_19x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 19])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_7_19x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 19])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_7_19 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 7, 19]) = false :=
  node_of_kids (spec9) [0, 3, 15, 7, 19] 5
    (any_drop_split _ _ 0 2 c_0_3_15_7_19x0
      (c_0_3_15_7_19x1))

theorem c_0_3_15_7_5x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 5])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_7_5x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 5])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_7_5 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 7, 5]) = false :=
  node_of_kids (spec9) [0, 3, 15, 7, 5] 5
    (any_drop_split _ _ 0 2 c_0_3_15_7_5x0
      (c_0_3_15_7_5x1))

theorem c_0_3_15_7_9x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 9])).drop 0).take 9).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_7_9x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 9])).drop 9).take 7).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_7_9x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 7, 9])).drop 16).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_7_9 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 7, 9]) = false :=
  node_of_kids (spec9) [0, 3, 15, 7, 9] 5
    (any_drop_split _ _ 0 9 c_0_3_15_7_9x0
      (any_drop_split _ _ 9 7 c_0_3_15_7_9x1
      (c_0_3_15_7_9x2)))

theorem c_0_3_15_8_12x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 12])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_8_12x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 12])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_8_12 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 8, 12]) = false :=
  node_of_kids (spec9) [0, 3, 15, 8, 12] 5
    (any_drop_split _ _ 0 2 c_0_3_15_8_12x0
      (c_0_3_15_8_12x1))

theorem c_0_3_15_8_13x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 13])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_8_13x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 13])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_8_13 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 8, 13]) = false :=
  node_of_kids (spec9) [0, 3, 15, 8, 13] 5
    (any_drop_split _ _ 0 2 c_0_3_15_8_13x0
      (c_0_3_15_8_13x1))

theorem c_0_3_15_8_16x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 16])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_8_16x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 16])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_8_16 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 8, 16]) = false :=
  node_of_kids (spec9) [0, 3, 15, 8, 16] 5
    (any_drop_split _ _ 0 2 c_0_3_15_8_16x0
      (c_0_3_15_8_16x1))

theorem c_0_3_15_8_3x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 3])).drop 0).take 11).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_8_3x1 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 3])).drop 11).take 4).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_8_3x2 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 3])).drop 15).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_8_3 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 8, 3]) = false :=
  node_of_kids (spec9) [0, 3, 15, 8, 3] 5
    (any_drop_split _ _ 0 11 c_0_3_15_8_3x0
      (any_drop_split _ _ 11 4 c_0_3_15_8_3x1
      (c_0_3_15_8_3x2)))

theorem c_0_3_15_8_6x0 :
    (((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 6])).drop 0).take 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem c_0_3_15_8_6x1 :
    ((expand (spec9) 5 (nodeAt (spec9) [0, 3, 15, 8, 6])).drop 2).any (dfsOpt (spec9) 5 6) = false := by
  decide +kernel

theorem n_0_3_15_8_6 :
    dfsOpt (spec9) 6 5 (nodeAt (spec9) [0, 3, 15, 8, 6]) = false :=
  node_of_kids (spec9) [0, 3, 15, 8, 6] 5
    (any_drop_split _ _ 0 2 c_0_3_15_8_6x0
      (c_0_3_15_8_6x1))

theorem c_0_0_3_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 3, 0])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 3, 0])).drop 4).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_0x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 3, 0])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 3, 0]) = false :=
  node_of_kids (spec9) [0, 0, 3, 0] 6
    (any_drop_split _ _ 0 4 c_0_0_3_0x0
      (any_drop_split _ _ 4 2 c_0_0_3_0x1
      (c_0_0_3_0x2)))

theorem c_0_0_6_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 6, 0])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_6_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 6, 0])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_6_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 6, 0]) = false :=
  node_of_kids (spec9) [0, 0, 6, 0] 6
    (any_drop_split _ _ 0 4 c_0_0_6_0x0
      (c_0_0_6_0x1))

theorem c_0_0_6_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 6, 2])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_6_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 6, 2])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_6_2x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 6, 2])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_6_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 6, 2]) = false :=
  node_of_kids (spec9) [0, 0, 6, 2] 6
    (any_drop_split _ _ 0 2 c_0_0_6_2x0
      (any_drop_split _ _ 2 2 c_0_0_6_2x1
      (c_0_0_6_2x2)))

theorem c_0_0_6_38x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 0, 6, 38])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_0_6_38x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 0, 6, 38])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_0_6_38 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 0, 6, 38]) = false :=
  node_of_kids (spec9) [0, 0, 6, 38] 6
    (any_drop_split _ _ 0 3 c_0_0_6_38x0
      (c_0_0_6_38x1))

theorem c_0_1_0_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 0])).drop 1).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_0_0x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 0])).drop 6).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_0_0x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 0])).drop 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_0_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 0, 0]) = false :=
  node_of_kids (spec9) [0, 1, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 0, 0] 0 6 n_0_1_0_0_0)
      (any_drop_split _ _ 1 4 c_0_1_0_0x1
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 0, 0] 5 6 n_0_1_0_0_5)
      (any_drop_split _ _ 6 1 c_0_1_0_0x3
      (c_0_1_0_0x4)))))

theorem c_0_1_0_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 1])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_0_1x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 1])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_0_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 0, 1]) = false :=
  node_of_kids (spec9) [0, 1, 0, 1] 6
    (any_drop_split _ _ 0 4 c_0_1_0_1x0
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 0, 1] 4 6 n_0_1_0_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1, 0, 1] 5 6 n_0_1_0_1_5)
      (c_0_1_0_1x3))))

theorem c_0_1_0_39x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 39])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_0_39x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 39])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_0_39 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 0, 39]) = false :=
  node_of_kids (spec9) [0, 1, 0, 39] 6
    (any_drop_split _ _ 0 4 c_0_1_0_39x0
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1, 0, 39] 4 6 n_0_1_0_39_4)
      (c_0_1_0_39x2)))

theorem c_0_1_0_40x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 40])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_1_0_40x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 1, 0, 40])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_1_0_40 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 1, 0, 40]) = false :=
  node_of_kids (spec9) [0, 1, 0, 40] 6
    (any_drop_split _ _ 0 4 c_0_1_0_40x0
      (c_0_1_0_40x1))

theorem c_0_2_13_25x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 13, 25])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_13_25x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 13, 25])).drop 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_13_25 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 13, 25]) = false :=
  node_of_kids (spec9) [0, 2, 13, 25] 6
    (any_drop_split _ _ 0 2 c_0_2_13_25x0
      (c_0_2_13_25x1))

theorem c_0_2_19_13x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 19, 13])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_19_13x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 19, 13])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_19_13 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 19, 13]) = false :=
  node_of_kids (spec9) [0, 2, 19, 13] 6
    (any_drop_split _ _ 0 5 c_0_2_19_13x0
      (c_0_2_19_13x1))

theorem c_0_2_19_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 19, 2])).drop 0).take 12).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_19_2x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 19, 2])).drop 12).take 13).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_19_2x2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 19, 2])).drop 25).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_19_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 19, 2]) = false :=
  node_of_kids (spec9) [0, 2, 19, 2] 6
    (any_drop_split _ _ 0 12 c_0_2_19_2x0
      (any_drop_split _ _ 12 13 c_0_2_19_2x1
      (c_0_2_19_2x2)))

theorem c_0_2_1_16x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 16])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_1_16x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 16])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_1_16x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 16])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_1_16 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 1, 16]) = false :=
  node_of_kids (spec9) [0, 2, 1, 16] 6
    (any_drop_split _ _ 0 1 c_0_2_1_16x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 1, 16] 1 6 n_0_2_1_16_1)
      (any_drop_split _ _ 2 2 c_0_2_1_16x2
      (c_0_2_1_16x3))))

theorem c_0_2_1_22x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 22])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_1_22x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 22])).drop 2).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_1_22x3 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 22])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_1_22 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 1, 22]) = false :=
  node_of_kids (spec9) [0, 2, 1, 22] 6
    (any_drop_split _ _ 0 1 c_0_2_1_22x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 1, 22] 1 6 n_0_2_1_22_1)
      (any_drop_split _ _ 2 2 c_0_2_1_22x2
      (c_0_2_1_22x3))))

theorem c_0_2_1_32x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 32])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_1_32x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 32])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_1_32 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 1, 32]) = false :=
  node_of_kids (spec9) [0, 2, 1, 32] 6
    (any_drop_split _ _ 0 5 c_0_2_1_32x0
      (c_0_2_1_32x1))

theorem c_0_2_1_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 7])).drop 0).take 1).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_1_7x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 7])).drop 3).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_1_7x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 1, 7])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_1_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 1, 7]) = false :=
  node_of_kids (spec9) [0, 2, 1, 7] 6
    (any_drop_split _ _ 0 1 c_0_2_1_7x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 1, 7] 1 6 n_0_2_1_7_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 1, 7] 2 6 n_0_2_1_7_2)
      (any_drop_split _ _ 3 2 c_0_2_1_7x3
      (c_0_2_1_7x4)))))

theorem c_0_2_21_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 21, 1])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_21_1x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 21, 1])).drop 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_21_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 21, 1]) = false :=
  node_of_kids (spec9) [0, 2, 21, 1] 6
    (any_drop_split _ _ 0 4 c_0_2_21_1x0
      (c_0_2_21_1x1))

theorem c_0_2_21_9x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 2, 21, 9])).drop 0).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_2_21_9x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 2, 21, 9])).drop 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_2_21_9 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 2, 21, 9]) = false :=
  node_of_kids (spec9) [0, 2, 21, 9] 6
    (any_drop_split _ _ 0 6 c_0_2_21_9x0
      (c_0_2_21_9x1))

theorem c_0_3_15_1x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 1])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_1x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 1])).drop 4).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_1x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 1])).drop 10).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_1x6 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 1])).drop 15).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_1x8 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 1])).drop 18).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem t_0_3_15_1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 1])).drop 22).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_15_1 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 15, 1]) = false :=
  node_of_kids (spec9) [0, 3, 15, 1] 6
    (any_drop_split _ _ 0 3 c_0_3_15_1x0
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 15, 1] 3 6 n_0_3_15_1_3)
      (any_drop_split _ _ 4 5 c_0_3_15_1x2
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 3, 15, 1] 9 6 n_0_3_15_1_9)
      (any_drop_split _ _ 10 4 c_0_3_15_1x4
      (any_drop_split _ _ 14 1 (heavy_step (spec9) [0, 3, 15, 1] 14 6 n_0_3_15_1_14)
      (any_drop_split _ _ 15 2 c_0_3_15_1x6
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 3, 15, 1] 17 6 n_0_3_15_1_17)
      (any_drop_split _ _ 18 3 c_0_3_15_1x8
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 3, 15, 1] 21 6 n_0_3_15_1_21)
      (t_0_3_15_1)))))))))))

theorem c_0_3_15_2x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 2])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_2x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 2])).drop 4).take 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_2x5 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 2])).drop 13).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_2x7 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 2])).drop 19).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem t_0_3_15_2 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 2])).drop 22).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_15_2 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 15, 2]) = false :=
  node_of_kids (spec9) [0, 3, 15, 2] 6
    (any_drop_split _ _ 0 3 c_0_3_15_2x0
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 15, 2] 3 6 n_0_3_15_2_3)
      (any_drop_split _ _ 4 7 c_0_3_15_2x2
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 3, 15, 2] 11 6 n_0_3_15_2_11)
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 3, 15, 2] 12 6 n_0_3_15_2_12)
      (any_drop_split _ _ 13 5 c_0_3_15_2x5
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 3, 15, 2] 18 6 n_0_3_15_2_18)
      (any_drop_split _ _ 19 2 c_0_3_15_2x7
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 3, 15, 2] 21 6 n_0_3_15_2_21)
      (t_0_3_15_2))))))))))

theorem c_0_3_15_4x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 4])).drop 1).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_4x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 4])).drop 6).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_4x6 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 4])).drop 14).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_4x8 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 4])).drop 19).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_15_4 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 15, 4]) = false :=
  node_of_kids (spec9) [0, 3, 15, 4] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3, 15, 4] 0 6 n_0_3_15_4_0)
      (any_drop_split _ _ 1 4 c_0_3_15_4x1
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 3, 15, 4] 5 6 n_0_3_15_4_5)
      (any_drop_split _ _ 6 6 c_0_3_15_4x3
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 3, 15, 4] 12 6 n_0_3_15_4_12)
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 3, 15, 4] 13 6 n_0_3_15_4_13)
      (any_drop_split _ _ 14 4 c_0_3_15_4x6
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 3, 15, 4] 18 6 n_0_3_15_4_18)
      (c_0_3_15_4x8)))))))))

theorem c_0_3_15_5x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 5])).drop 0).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_5x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 5])).drop 6).take 6).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_5x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 5])).drop 12).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_5x7 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 5])).drop 19).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_5x8 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 5])).drop 22).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_5x9 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 5])).drop 25).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_15_5 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 15, 5]) = false :=
  node_of_kids (spec9) [0, 3, 15, 5] 6
    (any_drop_split _ _ 0 6 c_0_3_15_5x0
      (any_drop_split _ _ 6 6 c_0_3_15_5x1
      (any_drop_split _ _ 12 3 c_0_3_15_5x2
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 3, 15, 5] 15 6 n_0_3_15_5_15)
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 3, 15, 5] 16 6 n_0_3_15_5_16)
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 3, 15, 5] 17 6 n_0_3_15_5_17)
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 3, 15, 5] 18 6 n_0_3_15_5_18)
      (any_drop_split _ _ 19 3 c_0_3_15_5x7
      (any_drop_split _ _ 22 3 c_0_3_15_5x8
      (c_0_3_15_5x9))))))))))

theorem c_0_3_15_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 6])).drop 0).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_6x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 6])).drop 4).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_6x5 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 6])).drop 10).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_6x8 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 6])).drop 17).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_15_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 15, 6]) = false :=
  node_of_kids (spec9) [0, 3, 15, 6] 6
    (any_drop_split _ _ 0 2 c_0_3_15_6x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 15, 6] 2 6 n_0_3_15_6_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 15, 6] 3 6 n_0_3_15_6_3)
      (any_drop_split _ _ 4 5 c_0_3_15_6x3
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 3, 15, 6] 9 6 n_0_3_15_6_9)
      (any_drop_split _ _ 10 5 c_0_3_15_6x5
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 3, 15, 6] 15 6 n_0_3_15_6_15)
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 3, 15, 6] 16 6 n_0_3_15_6_16)
      (c_0_3_15_6x8)))))))))

theorem c_0_3_15_7x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 7])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_7x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 7])).drop 6).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_7x5 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 7])).drop 11).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_7x7 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 7])).drop 16).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_7x9 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 7])).drop 20).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_15_7 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 15, 7]) = false :=
  node_of_kids (spec9) [0, 3, 15, 7] 6
    (any_drop_split _ _ 0 5 c_0_3_15_7x0
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 3, 15, 7] 5 6 n_0_3_15_7_5)
      (any_drop_split _ _ 6 3 c_0_3_15_7x2
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 3, 15, 7] 9 6 n_0_3_15_7_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 3, 15, 7] 10 6 n_0_3_15_7_10)
      (any_drop_split _ _ 11 4 c_0_3_15_7x5
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 3, 15, 7] 15 6 n_0_3_15_7_15)
      (any_drop_split _ _ 16 3 c_0_3_15_7x7
      (any_drop_split _ _ 19 1 (heavy_step (spec9) [0, 3, 15, 7] 19 6 n_0_3_15_7_19)
      (c_0_3_15_7x9))))))))))

theorem c_0_3_15_8x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 8])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_8x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 8])).drop 4).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_8x4 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 8])).drop 7).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_8x7 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 8])).drop 14).take 2).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_15_8x9 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 15, 8])).drop 17).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_15_8 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 15, 8]) = false :=
  node_of_kids (spec9) [0, 3, 15, 8] 6
    (any_drop_split _ _ 0 3 c_0_3_15_8x0
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3, 15, 8] 3 6 n_0_3_15_8_3)
      (any_drop_split _ _ 4 2 c_0_3_15_8x2
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 3, 15, 8] 6 6 n_0_3_15_8_6)
      (any_drop_split _ _ 7 5 c_0_3_15_8x4
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 3, 15, 8] 12 6 n_0_3_15_8_12)
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 3, 15, 8] 13 6 n_0_3_15_8_13)
      (any_drop_split _ _ 14 2 c_0_3_15_8x7
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 3, 15, 8] 16 6 n_0_3_15_8_16)
      (c_0_3_15_8x9))))))))))

theorem c_0_3_4_16x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 3, 4, 16])).drop 0).take 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_3_4_16x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 3, 4, 16])).drop 3).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_3_4_16 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 3, 4, 16]) = false :=
  node_of_kids (spec9) [0, 3, 4, 16] 6
    (any_drop_split _ _ 0 3 c_0_3_4_16x0
      (c_0_3_4_16x1))

theorem c_0_4_4_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 0])).drop 0).take 4).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_4_0x1 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 0])).drop 4).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_4_0x2 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 0])).drop 9).take 7).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_4_0x3 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 0])).drop 16).take 9).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_4_0x4 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 0])).drop 25).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_4_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 4, 0]) = false :=
  node_of_kids (spec9) [0, 4, 4, 0] 6
    (any_drop_split _ _ 0 4 c_0_4_4_0x0
      (any_drop_split _ _ 4 5 c_0_4_4_0x1
      (any_drop_split _ _ 9 7 c_0_4_4_0x2
      (any_drop_split _ _ 16 9 c_0_4_4_0x3
      (c_0_4_4_0x4)))))

theorem c_0_4_4_22x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 22])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_4_22x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 22])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_4_22 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 4, 22]) = false :=
  node_of_kids (spec9) [0, 4, 4, 22] 6
    (any_drop_split _ _ 0 5 c_0_4_4_22x0
      (c_0_4_4_22x1))

theorem c_0_4_4_6x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 6])).drop 0).take 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_4_6x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 4, 6])).drop 5).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_4_6 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 4, 6]) = false :=
  node_of_kids (spec9) [0, 4, 4, 6] 6
    (any_drop_split _ _ 0 5 c_0_4_4_6x0
      (c_0_4_4_6x1))

theorem c_0_4_5_0x0 :
    (((expand (spec9) 4 (nodeAt (spec9) [0, 4, 5, 0])).drop 0).take 20).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem c_0_4_5_0x1 :
    ((expand (spec9) 4 (nodeAt (spec9) [0, 4, 5, 0])).drop 20).any (dfsOpt (spec9) 6 5) = false := by
  decide +kernel

theorem n_0_4_5_0 :
    dfsOpt (spec9) 7 4 (nodeAt (spec9) [0, 4, 5, 0]) = false :=
  node_of_kids (spec9) [0, 4, 5, 0] 6
    (any_drop_split _ _ 0 20 c_0_4_5_0x0
      (c_0_4_5_0x1))

theorem c_0_0_3x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 3])).drop 1).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 3])).drop 7).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_3x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 3])).drop 10).take 13).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_3x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 3])).drop 23).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_3x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 3])).drop 28).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_3x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 3])).drop 32).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_3x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 3])).drop 36).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 3]) = false :=
  node_of_kids (spec9) [0, 0, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 3] 0 7 n_0_0_3_0)
      (any_drop_split _ _ 1 6 c_0_0_3x1
      (any_drop_split _ _ 7 3 c_0_0_3x2
      (any_drop_split _ _ 10 13 c_0_0_3x3
      (any_drop_split _ _ 23 5 c_0_0_3x4
      (any_drop_split _ _ 28 4 c_0_0_3x5
      (any_drop_split _ _ 32 4 c_0_0_3x6
      (c_0_0_3x7))))))))

theorem c_0_0_6x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 6])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_6x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 6])).drop 3).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_6x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 6])).drop 6).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_6x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 6])).drop 13).take 18).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_6x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 6])).drop 31).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_6x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 6])).drop 39).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_6x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 0, 6])).drop 41).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_0_6x10 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 0, 6])).drop 49).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 0, 6]) = false :=
  node_of_kids (spec9) [0, 0, 6] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0, 6] 0 7 n_0_0_6_0)
      (any_drop_split _ _ 1 1 c_0_0_6x1
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0, 6] 2 7 n_0_0_6_2)
      (any_drop_split _ _ 3 3 c_0_0_6x3
      (any_drop_split _ _ 6 7 c_0_0_6x4
      (any_drop_split _ _ 13 18 c_0_0_6x5
      (any_drop_split _ _ 31 7 c_0_0_6x6
      (any_drop_split _ _ 38 1 (heavy_step (spec9) [0, 0, 6] 38 7 n_0_0_6_38)
      (any_drop_split _ _ 39 2 c_0_0_6x8
      (any_drop_split _ _ 41 8 c_0_0_6x9
      (c_0_0_6x10)))))))))))

theorem c_0_1_0x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 2).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 7).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 8).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 9).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 19).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x7 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 26).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 28).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 31).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 32).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x13 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 41).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x14 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 48).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_1_0x15 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 1, 0])).drop 50).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 1, 0]) = false :=
  node_of_kids (spec9) [0, 1, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1, 0] 0 7 n_0_1_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1, 0] 1 7 n_0_1_0_1)
      (any_drop_split _ _ 2 5 c_0_1_0x2
      (any_drop_split _ _ 7 1 c_0_1_0x3
      (any_drop_split _ _ 8 1 c_0_1_0x4
      (any_drop_split _ _ 9 10 c_0_1_0x5
      (any_drop_split _ _ 19 7 c_0_1_0x6
      (any_drop_split _ _ 26 2 c_0_1_0x7
      (any_drop_split _ _ 28 3 c_0_1_0x8
      (any_drop_split _ _ 31 1 c_0_1_0x9
      (any_drop_split _ _ 32 7 c_0_1_0x10
      (any_drop_split _ _ 39 1 (heavy_step (spec9) [0, 1, 0] 39 7 n_0_1_0_39)
      (any_drop_split _ _ 40 1 (heavy_step (spec9) [0, 1, 0] 40 7 n_0_1_0_40)
      (any_drop_split _ _ 41 7 c_0_1_0x13
      (any_drop_split _ _ 48 2 c_0_1_0x14
      (c_0_1_0x15))))))))))))))))

theorem c_0_2_1x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 1])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 1])).drop 2).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 1])).drop 8).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 1])).drop 15).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_1x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 1])).drop 17).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_1x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 1])).drop 23).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_1x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 1])).drop 33).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_1x11 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 1])).drop 44).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 1]) = false :=
  node_of_kids (spec9) [0, 2, 1] 7
    (any_drop_split _ _ 0 2 c_0_2_1x0
      (any_drop_split _ _ 2 5 c_0_2_1x1
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 2, 1] 7 7 n_0_2_1_7)
      (any_drop_split _ _ 8 7 c_0_2_1x3
      (any_drop_split _ _ 15 1 c_0_2_1x4
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 2, 1] 16 7 n_0_2_1_16)
      (any_drop_split _ _ 17 5 c_0_2_1x6
      (any_drop_split _ _ 22 1 (heavy_step (spec9) [0, 2, 1] 22 7 n_0_2_1_22)
      (any_drop_split _ _ 23 9 c_0_2_1x8
      (any_drop_split _ _ 32 1 (heavy_step (spec9) [0, 2, 1] 32 7 n_0_2_1_32)
      (any_drop_split _ _ 33 11 c_0_2_1x10
      (c_0_2_1x11))))))))))))

theorem c_0_2_13x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 13])).drop 0).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_13x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 13])).drop 7).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_13x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 13])).drop 14).take 11).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_13x4 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 13])).drop 26).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_13 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 13]) = false :=
  node_of_kids (spec9) [0, 2, 13] 7
    (any_drop_split _ _ 0 7 c_0_2_13x0
      (any_drop_split _ _ 7 7 c_0_2_13x1
      (any_drop_split _ _ 14 11 c_0_2_13x2
      (any_drop_split _ _ 25 1 (heavy_step (spec9) [0, 2, 13] 25 7 n_0_2_13_25)
      (c_0_2_13x4)))))

theorem c_0_2_19x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 19])).drop 0).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_19x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 19])).drop 3).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_19x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 19])).drop 9).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_19x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 19])).drop 12).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_19x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 19])).drop 14).take 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_19x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 19])).drop 23).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_19 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 19]) = false :=
  node_of_kids (spec9) [0, 2, 19] 7
    (any_drop_split _ _ 0 2 c_0_2_19x0
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2, 19] 2 7 n_0_2_19_2)
      (any_drop_split _ _ 3 6 c_0_2_19x2
      (any_drop_split _ _ 9 3 c_0_2_19x3
      (any_drop_split _ _ 12 1 c_0_2_19x4
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 2, 19] 13 7 n_0_2_19_13)
      (any_drop_split _ _ 14 9 c_0_2_19x6
      (c_0_2_19x7))))))))

theorem c_0_2_21x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 2).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 3).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 4).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 7).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 8).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 10).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x9 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 12).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x10 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 13).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x11 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 17).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_21x12 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 21])).drop 18).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_21 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 21]) = false :=
  node_of_kids (spec9) [0, 2, 21] 7
    (any_drop_split _ _ 0 1 c_0_2_21x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2, 21] 1 7 n_0_2_21_1)
      (any_drop_split _ _ 2 1 c_0_2_21x2
      (any_drop_split _ _ 3 1 c_0_2_21x3
      (any_drop_split _ _ 4 3 c_0_2_21x4
      (any_drop_split _ _ 7 1 c_0_2_21x5
      (any_drop_split _ _ 8 1 c_0_2_21x6
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 2, 21] 9 7 n_0_2_21_9)
      (any_drop_split _ _ 10 2 c_0_2_21x8
      (any_drop_split _ _ 12 1 c_0_2_21x9
      (any_drop_split _ _ 13 4 c_0_2_21x10
      (any_drop_split _ _ 17 1 c_0_2_21x11
      (c_0_2_21x12)))))))))))))

theorem c_0_2_8x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 8])).drop 0).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 8])).drop 3).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_8x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 8])).drop 10).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_8x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 8])).drop 14).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_8x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 8])).drop 19).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_8x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 2, 8])).drop 27).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_2_8x6 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 2, 8])).drop 37).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 2, 8]) = false :=
  node_of_kids (spec9) [0, 2, 8] 7
    (any_drop_split _ _ 0 3 c_0_2_8x0
      (any_drop_split _ _ 3 7 c_0_2_8x1
      (any_drop_split _ _ 10 4 c_0_2_8x2
      (any_drop_split _ _ 14 5 c_0_2_8x3
      (any_drop_split _ _ 19 8 c_0_2_8x4
      (any_drop_split _ _ 27 10 c_0_2_8x5
      (c_0_2_8x6)))))))

theorem c_0_3_15x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 15])).drop 0).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_15x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 15])).drop 3).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_15x9 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 15])).drop 9).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_15 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 15]) = false :=
  node_of_kids (spec9) [0, 3, 15] 7
    (any_drop_split _ _ 0 1 c_0_3_15x0
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3, 15] 1 7 n_0_3_15_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3, 15] 2 7 n_0_3_15_2)
      (any_drop_split _ _ 3 1 c_0_3_15x3
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 3, 15] 4 7 n_0_3_15_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 3, 15] 5 7 n_0_3_15_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 3, 15] 6 7 n_0_3_15_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 3, 15] 7 7 n_0_3_15_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 3, 15] 8 7 n_0_3_15_8)
      (c_0_3_15x9))))))))))

theorem c_0_3_4x0 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 4])).drop 0).take 10).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 4])).drop 10).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 4])).drop 15).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_4x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 4])).drop 17).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_4x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 4])).drop 24).take 2).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_4x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 3, 4])).drop 26).take 16).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_3_4x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 3, 4])).drop 42).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 3, 4]) = false :=
  node_of_kids (spec9) [0, 3, 4] 7
    (any_drop_split _ _ 0 10 c_0_3_4x0
      (any_drop_split _ _ 10 5 c_0_3_4x1
      (any_drop_split _ _ 15 1 c_0_3_4x2
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 3, 4] 16 7 n_0_3_4_16)
      (any_drop_split _ _ 17 7 c_0_3_4x4
      (any_drop_split _ _ 24 2 c_0_3_4x5
      (any_drop_split _ _ 26 16 c_0_3_4x6
      (c_0_3_4x7))))))))

theorem c_0_4_4x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 4])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_4x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 4])).drop 2).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_4x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 4])).drop 7).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_4x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 4])).drop 10).take 4).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_4x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 4])).drop 14).take 8).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_4x8 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 4])).drop 23).take 6).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_4x9 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 4])).drop 29).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_4 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 4]) = false :=
  node_of_kids (spec9) [0, 4, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 4, 4] 0 7 n_0_4_4_0)
      (any_drop_split _ _ 1 1 c_0_4_4x1
      (any_drop_split _ _ 2 4 c_0_4_4x2
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 4, 4] 6 7 n_0_4_4_6)
      (any_drop_split _ _ 7 3 c_0_4_4x4
      (any_drop_split _ _ 10 4 c_0_4_4x5
      (any_drop_split _ _ 14 8 c_0_4_4x6
      (any_drop_split _ _ 22 1 (heavy_step (spec9) [0, 4, 4] 22 7 n_0_4_4_22)
      (any_drop_split _ _ 23 6 c_0_4_4x8
      (c_0_4_4x9))))))))))

theorem c_0_4_5x1 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 5])).drop 1).take 1).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_5x2 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 5])).drop 2).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_5x3 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 5])).drop 5).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_5x4 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 5])).drop 10).take 3).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_5x5 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 5])).drop 13).take 7).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_5x6 :
    (((expand (spec9) 3 (nodeAt (spec9) [0, 4, 5])).drop 20).take 5).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem c_0_4_5x7 :
    ((expand (spec9) 3 (nodeAt (spec9) [0, 4, 5])).drop 25).any (dfsOpt (spec9) 7 4) = false := by
  decide +kernel

theorem n_0_4_5 :
    dfsOpt (spec9) 8 3 (nodeAt (spec9) [0, 4, 5]) = false :=
  node_of_kids (spec9) [0, 4, 5] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 4, 5] 0 7 n_0_4_5_0)
      (any_drop_split _ _ 1 1 c_0_4_5x1
      (any_drop_split _ _ 2 3 c_0_4_5x2
      (any_drop_split _ _ 5 5 c_0_4_5x3
      (any_drop_split _ _ 10 3 c_0_4_5x4
      (any_drop_split _ _ 13 7 c_0_4_5x5
      (any_drop_split _ _ 20 5 c_0_4_5x6
      (c_0_4_5x7))))))))

end Cyclic

end NineGram

end Conway99
