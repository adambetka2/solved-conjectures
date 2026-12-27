module

public import Conway99.LineSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple0None

open GramSearch

theorem c_0_0_14_5x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 14, 5])).drop 0).take 8).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_14_5x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 14, 5])).drop 8).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_14_5 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 14, 5]) = false :=
  node_of_kids (specL 0 0) [0, 0, 14, 5] 5
    (any_drop_split _ _ 0 8 c_0_0_14_5x0
      (c_0_0_14_5x1))

theorem c_0_0_1_10x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 1, 10])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_10x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 1, 10])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_1_10 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 1, 10]) = false :=
  node_of_kids (specL 0 0) [0, 0, 1, 10] 5
    (any_drop_split _ _ 0 9 c_0_0_1_10x0
      (c_0_0_1_10x1))

theorem c_0_0_1_14x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 1, 14])).drop 0).take 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_14x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 1, 14])).drop 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_1_14 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 1, 14]) = false :=
  node_of_kids (specL 0 0) [0, 0, 1, 14] 5
    (any_drop_split _ _ 0 10 c_0_0_1_14x0
      (c_0_0_1_14x1))

theorem c_0_0_1_16x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 1, 16])).drop 0).take 2).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_16x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 1, 16])).drop 2).take 3).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_16x2 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 1, 16])).drop 5).take 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_16x3 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 1, 16])).drop 15).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_1_16 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 1, 16]) = false :=
  node_of_kids (specL 0 0) [0, 0, 1, 16] 5
    (any_drop_split _ _ 0 2 c_0_0_1_16x0
      (any_drop_split _ _ 2 3 c_0_0_1_16x1
      (any_drop_split _ _ 5 10 c_0_0_1_16x2
      (c_0_0_1_16x3))))

theorem c_0_1_10_13x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 10, 13])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_10_13x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 10, 13])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_10_13 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 10, 13]) = false :=
  node_of_kids (specL 0 0) [0, 1, 10, 13] 5
    (any_drop_split _ _ 0 1 c_0_1_10_13x0
      (c_0_1_10_13x1))

theorem c_0_1_10_15x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 10, 15])).drop 0).take 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_10_15x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 10, 15])).drop 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_10_15 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 10, 15]) = false :=
  node_of_kids (specL 0 0) [0, 1, 10, 15] 5
    (any_drop_split _ _ 0 10 c_0_1_10_15x0
      (c_0_1_10_15x1))

theorem c_0_1_10_16x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 10, 16])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_10_16x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 10, 16])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_10_16 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 10, 16]) = false :=
  node_of_kids (specL 0 0) [0, 1, 10, 16] 5
    (any_drop_split _ _ 0 1 c_0_1_10_16x0
      (c_0_1_10_16x1))

theorem c_0_1_10_7x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 10, 7])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_10_7x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 10, 7])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_10_7 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 10, 7]) = false :=
  node_of_kids (specL 0 0) [0, 1, 10, 7] 5
    (any_drop_split _ _ 0 9 c_0_1_10_7x0
      (c_0_1_10_7x1))

theorem c_0_1_11_9x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 11, 9])).drop 0).take 5).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_11_9x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 11, 9])).drop 5).take 16).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_11_9x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 11, 9])).drop 21).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_11_9 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 11, 9]) = false :=
  node_of_kids (specL 0 0) [0, 1, 11, 9] 5
    (any_drop_split _ _ 0 5 c_0_1_11_9x0
      (any_drop_split _ _ 5 16 c_0_1_11_9x1
      (c_0_1_11_9x2)))

theorem c_0_2_12_5x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 12, 5])).drop 0).take 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_12_5x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 12, 5])).drop 10).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_12_5x2 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 12, 5])).drop 11).take 3).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_12_5x3 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 12, 5])).drop 14).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_12_5 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 12, 5]) = false :=
  node_of_kids (specL 0 0) [0, 2, 12, 5] 5
    (any_drop_split _ _ 0 10 c_0_2_12_5x0
      (any_drop_split _ _ 10 1 c_0_2_12_5x1
      (any_drop_split _ _ 11 3 c_0_2_12_5x2
      (c_0_2_12_5x3))))

theorem c_0_3_3_11x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 3, 11])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_3_11x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 3, 11])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_3_3_11 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 3, 3, 11]) = false :=
  node_of_kids (specL 0 0) [0, 3, 3, 11] 5
    (any_drop_split _ _ 0 1 c_0_3_3_11x0
      (c_0_3_3_11x1))

theorem c_0_3_6_14x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 6, 14])).drop 0).take 6).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_6_14x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 6, 14])).drop 6).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_3_6_14 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 3, 6, 14]) = false :=
  node_of_kids (specL 0 0) [0, 3, 6, 14] 5
    (any_drop_split _ _ 0 6 c_0_3_6_14x0
      (c_0_3_6_14x1))

theorem c_0_0_1x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 4).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 5).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 8).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 9).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 11).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x8 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 15).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x10 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 17).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x11 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 20).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x12 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 21).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x13 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 22).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x14 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 1])).drop 24).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 1]) = false :=
  node_of_kids (specL 0 0) [0, 0, 1] 6
    (any_drop_split _ _ 0 4 c_0_0_1x0
      (any_drop_split _ _ 4 1 c_0_0_1x1
      (any_drop_split _ _ 5 3 c_0_0_1x2
      (any_drop_split _ _ 8 1 c_0_0_1x3
      (any_drop_split _ _ 9 1 c_0_0_1x4
      (any_drop_split _ _ 10 1 (heavy_step (specL 0 0) [0, 0, 1] 10 6 n_0_0_1_10)
      (any_drop_split _ _ 11 3 c_0_0_1x6
      (any_drop_split _ _ 14 1 (heavy_step (specL 0 0) [0, 0, 1] 14 6 n_0_0_1_14)
      (any_drop_split _ _ 15 1 c_0_0_1x8
      (any_drop_split _ _ 16 1 (heavy_step (specL 0 0) [0, 0, 1] 16 6 n_0_0_1_16)
      (any_drop_split _ _ 17 3 c_0_0_1x10
      (any_drop_split _ _ 20 1 c_0_0_1x11
      (any_drop_split _ _ 21 1 c_0_0_1x12
      (any_drop_split _ _ 22 2 c_0_0_1x13
      (c_0_0_1x14)))))))))))))))

theorem c_0_0_14x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 14])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 14])).drop 4).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 14])).drop 6).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 14])).drop 10).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 14])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_14 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 14]) = false :=
  node_of_kids (specL 0 0) [0, 0, 14] 6
    (any_drop_split _ _ 0 4 c_0_0_14x0
      (any_drop_split _ _ 4 1 c_0_0_14x1
      (any_drop_split _ _ 5 1 (heavy_step (specL 0 0) [0, 0, 14] 5 6 n_0_0_14_5)
      (any_drop_split _ _ 6 4 c_0_0_14x3
      (any_drop_split _ _ 10 4 c_0_0_14x4
      (c_0_0_14x5))))))

theorem c_0_0_5x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 5])).drop 0).take 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 5])).drop 6).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 5])).drop 10).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 5])).drop 15).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 5])).drop 18).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 5]) = false :=
  node_of_kids (specL 0 0) [0, 0, 5] 6
    (any_drop_split _ _ 0 6 c_0_0_5x0
      (any_drop_split _ _ 6 4 c_0_0_5x1
      (any_drop_split _ _ 10 5 c_0_0_5x2
      (any_drop_split _ _ 15 3 c_0_0_5x3
      (c_0_0_5x4)))))

theorem c_0_0_9x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 3).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 6).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 8).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 10).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 12).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 15).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 18).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x8 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 9])).drop 20).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_9 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 9]) = false :=
  node_of_kids (specL 0 0) [0, 0, 9] 6
    (any_drop_split _ _ 0 3 c_0_0_9x0
      (any_drop_split _ _ 3 3 c_0_0_9x1
      (any_drop_split _ _ 6 2 c_0_0_9x2
      (any_drop_split _ _ 8 2 c_0_0_9x3
      (any_drop_split _ _ 10 2 c_0_0_9x4
      (any_drop_split _ _ 12 3 c_0_0_9x5
      (any_drop_split _ _ 15 3 c_0_0_9x6
      (any_drop_split _ _ 18 2 c_0_0_9x7
      (c_0_0_9x8)))))))))

theorem c_0_1_10x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 0).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 1).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 2).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 6).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 8).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 11).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 12).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x9 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 14).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem t_0_1_10 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 10])).drop 17).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 10]) = false :=
  node_of_kids (specL 0 0) [0, 1, 10] 6
    (any_drop_split _ _ 0 1 c_0_1_10x0
      (any_drop_split _ _ 1 1 c_0_1_10x1
      (any_drop_split _ _ 2 4 c_0_1_10x2
      (any_drop_split _ _ 6 1 c_0_1_10x3
      (any_drop_split _ _ 7 1 (heavy_step (specL 0 0) [0, 1, 10] 7 6 n_0_1_10_7)
      (any_drop_split _ _ 8 3 c_0_1_10x5
      (any_drop_split _ _ 11 1 c_0_1_10x6
      (any_drop_split _ _ 12 1 c_0_1_10x7
      (any_drop_split _ _ 13 1 (heavy_step (specL 0 0) [0, 1, 10] 13 6 n_0_1_10_13)
      (any_drop_split _ _ 14 1 c_0_1_10x9
      (any_drop_split _ _ 15 1 (heavy_step (specL 0 0) [0, 1, 10] 15 6 n_0_1_10_15)
      (any_drop_split _ _ 16 1 (heavy_step (specL 0 0) [0, 1, 10] 16 6 n_0_1_10_16)
      (t_0_1_10)))))))))))))

theorem c_0_1_11x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 11])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 11])).drop 4).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 11])).drop 8).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem t_0_1_11 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 11])).drop 10).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 11]) = false :=
  node_of_kids (specL 0 0) [0, 1, 11] 6
    (any_drop_split _ _ 0 4 c_0_1_11x0
      (any_drop_split _ _ 4 4 c_0_1_11x1
      (any_drop_split _ _ 8 1 c_0_1_11x2
      (any_drop_split _ _ 9 1 (heavy_step (specL 0 0) [0, 1, 11] 9 6 n_0_1_11_9)
      (t_0_1_11)))))

theorem c_0_2_0x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 0])).drop 0).take 7).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 0])).drop 7).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 0])).drop 11).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 0])).drop 16).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 0])).drop 20).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 0])).drop 23).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 0]) = false :=
  node_of_kids (specL 0 0) [0, 2, 0] 6
    (any_drop_split _ _ 0 7 c_0_2_0x0
      (any_drop_split _ _ 7 4 c_0_2_0x1
      (any_drop_split _ _ 11 5 c_0_2_0x2
      (any_drop_split _ _ 16 4 c_0_2_0x3
      (any_drop_split _ _ 20 3 c_0_2_0x4
      (c_0_2_0x5))))))

theorem c_0_2_12x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 12])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 12])).drop 4).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x3 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 12])).drop 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 12]) = false :=
  node_of_kids (specL 0 0) [0, 2, 12] 6
    (any_drop_split _ _ 0 4 c_0_2_12x0
      (any_drop_split _ _ 4 1 c_0_2_12x1
      (any_drop_split _ _ 5 1 (heavy_step (specL 0 0) [0, 2, 12] 5 6 n_0_2_12_5)
      (c_0_2_12x3))))

theorem c_0_2_2x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 2])).drop 0).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 2])).drop 5).take 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 2])).drop 11).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 2])).drop 15).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 2])).drop 19).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 2]) = false :=
  node_of_kids (specL 0 0) [0, 2, 2] 6
    (any_drop_split _ _ 0 5 c_0_2_2x0
      (any_drop_split _ _ 5 6 c_0_2_2x1
      (any_drop_split _ _ 11 4 c_0_2_2x2
      (any_drop_split _ _ 15 4 c_0_2_2x3
      (c_0_2_2x4)))))

theorem c_0_2_4x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 4])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 4])).drop 4).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 4])).drop 6).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 4])).drop 9).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 4])).drop 12).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 4])).drop 16).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 4])).drop 18).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x7 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 4])).drop 20).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_4 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 4]) = false :=
  node_of_kids (specL 0 0) [0, 2, 4] 6
    (any_drop_split _ _ 0 4 c_0_2_4x0
      (any_drop_split _ _ 4 2 c_0_2_4x1
      (any_drop_split _ _ 6 3 c_0_2_4x2
      (any_drop_split _ _ 9 3 c_0_2_4x3
      (any_drop_split _ _ 12 4 c_0_2_4x4
      (any_drop_split _ _ 16 2 c_0_2_4x5
      (any_drop_split _ _ 18 2 c_0_2_4x6
      (c_0_2_4x7))))))))

theorem c_0_2_5x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 5])).drop 0).take 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 5])).drop 6).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 5])).drop 11).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 5])).drop 15).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 5])).drop 18).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 5]) = false :=
  node_of_kids (specL 0 0) [0, 2, 5] 6
    (any_drop_split _ _ 0 6 c_0_2_5x0
      (any_drop_split _ _ 6 5 c_0_2_5x1
      (any_drop_split _ _ 11 4 c_0_2_5x2
      (any_drop_split _ _ 15 3 c_0_2_5x3
      (c_0_2_5x4)))))

theorem c_0_3_3x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 3])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 3])).drop 3).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 3])).drop 7).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 3])).drop 10).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 3])).drop 12).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_3 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 3, 3]) = false :=
  node_of_kids (specL 0 0) [0, 3, 3] 6
    (any_drop_split _ _ 0 3 c_0_3_3x0
      (any_drop_split _ _ 3 4 c_0_3_3x1
      (any_drop_split _ _ 7 3 c_0_3_3x2
      (any_drop_split _ _ 10 1 c_0_3_3x3
      (any_drop_split _ _ 11 1 (heavy_step (specL 0 0) [0, 3, 3] 11 6 n_0_3_3_11)
      (c_0_3_3x5))))))

theorem c_0_3_6x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 6])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 6])).drop 4).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 6])).drop 9).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 6])).drop 13).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem t_0_3_6 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 6])).drop 15).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 3, 6]) = false :=
  node_of_kids (specL 0 0) [0, 3, 6] 6
    (any_drop_split _ _ 0 4 c_0_3_6x0
      (any_drop_split _ _ 4 5 c_0_3_6x1
      (any_drop_split _ _ 9 4 c_0_3_6x2
      (any_drop_split _ _ 13 1 c_0_3_6x3
      (any_drop_split _ _ 14 1 (heavy_step (specL 0 0) [0, 3, 6] 14 6 n_0_3_6_14)
      (t_0_3_6))))))

end Triple0None

end LineGram

end Conway99
