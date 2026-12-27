module

public import Conway99.LineSearch.Triple0NoneA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple0None

open GramSearch

theorem c_0_2_10_0_6_0x0 :
    (((expand (specL 0 0) 6 (nodeAt (specL 0 0) [0, 2, 10, 0, 6, 0])).drop 0).take 29).any (dfsOpt (specL 0 0) 3 7) = false := by
  decide +kernel

theorem c_0_2_10_0_6_0x1 :
    ((expand (specL 0 0) 6 (nodeAt (specL 0 0) [0, 2, 10, 0, 6, 0])).drop 29).any (dfsOpt (specL 0 0) 3 7) = false := by
  decide +kernel

theorem n_0_2_10_0_6_0 :
    dfsOpt (specL 0 0) 4 6 (nodeAt (specL 0 0) [0, 2, 10, 0, 6, 0]) = false :=
  node_of_kids (specL 0 0) [0, 2, 10, 0, 6, 0] 3
    (any_drop_split _ _ 0 29 c_0_2_10_0_6_0x0
      (c_0_2_10_0_6_0x1))

theorem c_0_2_10_9_19_0x0 :
    (((expand (specL 0 0) 6 (nodeAt (specL 0 0) [0, 2, 10, 9, 19, 0])).drop 0).take 29).any (dfsOpt (specL 0 0) 3 7) = false := by
  decide +kernel

theorem c_0_2_10_9_19_0x1 :
    ((expand (specL 0 0) 6 (nodeAt (specL 0 0) [0, 2, 10, 9, 19, 0])).drop 29).any (dfsOpt (specL 0 0) 3 7) = false := by
  decide +kernel

theorem n_0_2_10_9_19_0 :
    dfsOpt (specL 0 0) 4 6 (nodeAt (specL 0 0) [0, 2, 10, 9, 19, 0]) = false :=
  node_of_kids (specL 0 0) [0, 2, 10, 9, 19, 0] 3
    (any_drop_split _ _ 0 29 c_0_2_10_9_19_0x0
      (c_0_2_10_9_19_0x1))

theorem t_0_2_10_0_6 :
    ((expand (specL 0 0) 5 (nodeAt (specL 0 0) [0, 2, 10, 0, 6])).drop 1).any (dfsOpt (specL 0 0) 4 6) = false := by
  decide +kernel

theorem n_0_2_10_0_6 :
    dfsOpt (specL 0 0) 5 5 (nodeAt (specL 0 0) [0, 2, 10, 0, 6]) = false :=
  node_of_kids (specL 0 0) [0, 2, 10, 0, 6] 4
    (any_drop_split _ _ 0 1 (heavy_step (specL 0 0) [0, 2, 10, 0, 6] 0 4 n_0_2_10_0_6_0)
      (t_0_2_10_0_6))

theorem t_0_2_10_9_19 :
    ((expand (specL 0 0) 5 (nodeAt (specL 0 0) [0, 2, 10, 9, 19])).drop 1).any (dfsOpt (specL 0 0) 4 6) = false := by
  decide +kernel

theorem n_0_2_10_9_19 :
    dfsOpt (specL 0 0) 5 5 (nodeAt (specL 0 0) [0, 2, 10, 9, 19]) = false :=
  node_of_kids (specL 0 0) [0, 2, 10, 9, 19] 4
    (any_drop_split _ _ 0 1 (heavy_step (specL 0 0) [0, 2, 10, 9, 19] 0 4 n_0_2_10_9_19_0)
      (t_0_2_10_9_19))

theorem c_0_0_4_20x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 4, 20])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_4_20x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 4, 20])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_4_20 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 4, 20]) = false :=
  node_of_kids (specL 0 0) [0, 0, 4, 20] 5
    (any_drop_split _ _ 0 9 c_0_0_4_20x0
      (c_0_0_4_20x1))

theorem c_0_0_4_22x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 4, 22])).drop 0).take 6).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_4_22x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 4, 22])).drop 6).take 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_4_22x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 4, 22])).drop 16).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_4_22 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 4, 22]) = false :=
  node_of_kids (specL 0 0) [0, 0, 4, 22] 5
    (any_drop_split _ _ 0 6 c_0_0_4_22x0
      (any_drop_split _ _ 6 10 c_0_0_4_22x1
      (c_0_0_4_22x2)))

theorem c_0_0_4_5x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 4, 5])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_4_5x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 4, 5])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_4_5 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 4, 5]) = false :=
  node_of_kids (specL 0 0) [0, 0, 4, 5] 5
    (any_drop_split _ _ 0 9 c_0_0_4_5x0
      (c_0_0_4_5x1))

theorem c_0_2_10_0x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 10, 0])).drop 0).take 6).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_10_0x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 10, 0])).drop 7).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_10_0 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 10, 0]) = false :=
  node_of_kids (specL 0 0) [0, 2, 10, 0] 5
    (any_drop_split _ _ 0 6 c_0_2_10_0x0
      (any_drop_split _ _ 6 1 (heavy_step (specL 0 0) [0, 2, 10, 0] 6 5 n_0_2_10_0_6)
      (c_0_2_10_0x2)))

theorem c_0_2_10_9x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 10, 9])).drop 0).take 19).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_10_9x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 10, 9])).drop 20).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_10_9 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 10, 9]) = false :=
  node_of_kids (specL 0 0) [0, 2, 10, 9] 5
    (any_drop_split _ _ 0 19 c_0_2_10_9x0
      (any_drop_split _ _ 19 1 (heavy_step (specL 0 0) [0, 2, 10, 9] 19 5 n_0_2_10_9_19)
      (c_0_2_10_9x2)))

theorem c_0_2_3_11x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 3, 11])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_3_11x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 3, 11])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_3_11 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 3, 11]) = false :=
  node_of_kids (specL 0 0) [0, 2, 3, 11] 5
    (any_drop_split _ _ 0 9 c_0_2_3_11x0
      (c_0_2_3_11x1))

theorem c_0_2_6_10x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 6, 10])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_6_10x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 6, 10])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_6_10 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 6, 10]) = false :=
  node_of_kids (specL 0 0) [0, 2, 6, 10] 5
    (any_drop_split _ _ 0 1 c_0_2_6_10x0
      (c_0_2_6_10x1))

theorem c_0_2_6_15x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 6, 15])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_6_15x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 6, 15])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_6_15 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 6, 15]) = false :=
  node_of_kids (specL 0 0) [0, 2, 6, 15] 5
    (any_drop_split _ _ 0 1 c_0_2_6_15x0
      (c_0_2_6_15x1))

theorem c_0_2_6_16x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 6, 16])).drop 0).take 11).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_6_16x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 6, 16])).drop 11).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_6_16 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 6, 16]) = false :=
  node_of_kids (specL 0 0) [0, 2, 6, 16] 5
    (any_drop_split _ _ 0 11 c_0_2_6_16x0
      (c_0_2_6_16x1))

theorem c_0_2_6_5x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 6, 5])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_6_5x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 6, 5])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_6_5 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 6, 5]) = false :=
  node_of_kids (specL 0 0) [0, 2, 6, 5] 5
    (any_drop_split _ _ 0 9 c_0_2_6_5x0
      (c_0_2_6_5x1))

theorem c_0_3_1_5x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 1, 5])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_1_5x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 1, 5])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_3_1_5 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 3, 1, 5]) = false :=
  node_of_kids (specL 0 0) [0, 3, 1, 5] 5
    (any_drop_split _ _ 0 1 c_0_3_1_5x0
      (c_0_3_1_5x1))

theorem c_0_3_5_7x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 5, 7])).drop 0).take 6).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_5_7x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 5, 7])).drop 6).take 5).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_5_7x2 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 5, 7])).drop 11).take 5).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_5_7x3 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 5, 7])).drop 16).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_3_5_7 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 3, 5, 7]) = false :=
  node_of_kids (specL 0 0) [0, 3, 5, 7] 5
    (any_drop_split _ _ 0 6 c_0_3_5_7x0
      (any_drop_split _ _ 6 5 c_0_3_5_7x1
      (any_drop_split _ _ 11 5 c_0_3_5_7x2
      (c_0_3_5_7x3))))

theorem c_0_0_4x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 3).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 4).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 6).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 9).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 10).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 11).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x8 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 15).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x9 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 16).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x10 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 17).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x12 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 21).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x14 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 4])).drop 23).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 4]) = false :=
  node_of_kids (specL 0 0) [0, 0, 4] 6
    (any_drop_split _ _ 0 3 c_0_0_4x0
      (any_drop_split _ _ 3 1 c_0_0_4x1
      (any_drop_split _ _ 4 1 c_0_0_4x2
      (any_drop_split _ _ 5 1 (heavy_step (specL 0 0) [0, 0, 4] 5 6 n_0_0_4_5)
      (any_drop_split _ _ 6 3 c_0_0_4x4
      (any_drop_split _ _ 9 1 c_0_0_4x5
      (any_drop_split _ _ 10 1 c_0_0_4x6
      (any_drop_split _ _ 11 4 c_0_0_4x7
      (any_drop_split _ _ 15 1 c_0_0_4x8
      (any_drop_split _ _ 16 1 c_0_0_4x9
      (any_drop_split _ _ 17 3 c_0_0_4x10
      (any_drop_split _ _ 20 1 (heavy_step (specL 0 0) [0, 0, 4] 20 6 n_0_0_4_20)
      (any_drop_split _ _ 21 1 c_0_0_4x12
      (any_drop_split _ _ 22 1 (heavy_step (specL 0 0) [0, 0, 4] 22 6 n_0_0_4_22)
      (c_0_0_4x14)))))))))))))))

theorem c_0_0_8x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 8])).drop 0).take 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 8])).drop 6).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 8])).drop 11).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 8])).drop 16).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 8])).drop 20).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 8])).drop 23).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 8]) = false :=
  node_of_kids (specL 0 0) [0, 0, 8] 6
    (any_drop_split _ _ 0 6 c_0_0_8x0
      (any_drop_split _ _ 6 5 c_0_0_8x1
      (any_drop_split _ _ 11 5 c_0_0_8x2
      (any_drop_split _ _ 16 4 c_0_0_8x3
      (any_drop_split _ _ 20 3 c_0_0_8x4
      (c_0_0_8x5))))))

theorem c_0_1_1x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 1])).drop 0).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 1])).drop 5).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 1])).drop 10).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 1])).drop 14).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 1])).drop 18).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 1]) = false :=
  node_of_kids (specL 0 0) [0, 1, 1] 6
    (any_drop_split _ _ 0 5 c_0_1_1x0
      (any_drop_split _ _ 5 5 c_0_1_1x1
      (any_drop_split _ _ 10 4 c_0_1_1x2
      (any_drop_split _ _ 14 4 c_0_1_1x3
      (c_0_1_1x4)))))

theorem c_0_1_2x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 3).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 6).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 8).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 11).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 14).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 17).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 20).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x8 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 2])).drop 21).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 2]) = false :=
  node_of_kids (specL 0 0) [0, 1, 2] 6
    (any_drop_split _ _ 0 3 c_0_1_2x0
      (any_drop_split _ _ 3 3 c_0_1_2x1
      (any_drop_split _ _ 6 2 c_0_1_2x2
      (any_drop_split _ _ 8 3 c_0_1_2x3
      (any_drop_split _ _ 11 3 c_0_1_2x4
      (any_drop_split _ _ 14 3 c_0_1_2x5
      (any_drop_split _ _ 17 3 c_0_1_2x6
      (any_drop_split _ _ 20 1 c_0_1_2x7
      (c_0_1_2x8)))))))))

theorem c_0_1_7x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 7])).drop 0).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 7])).drop 2).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 7])).drop 5).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 7])).drop 9).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 7])).drop 12).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 7])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 7]) = false :=
  node_of_kids (specL 0 0) [0, 1, 7] 6
    (any_drop_split _ _ 0 2 c_0_1_7x0
      (any_drop_split _ _ 2 3 c_0_1_7x1
      (any_drop_split _ _ 5 4 c_0_1_7x2
      (any_drop_split _ _ 9 3 c_0_1_7x3
      (any_drop_split _ _ 12 2 c_0_1_7x4
      (c_0_1_7x5))))))

theorem c_0_2_10x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 10])).drop 1).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 10])).drop 6).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 10])).drop 10).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 10]) = false :=
  node_of_kids (specL 0 0) [0, 2, 10] 6
    (any_drop_split _ _ 0 1 (heavy_step (specL 0 0) [0, 2, 10] 0 6 n_0_2_10_0)
      (any_drop_split _ _ 1 5 c_0_2_10x1
      (any_drop_split _ _ 6 3 c_0_2_10x2
      (any_drop_split _ _ 9 1 (heavy_step (specL 0 0) [0, 2, 10] 9 6 n_0_2_10_9)
      (c_0_2_10x4)))))

theorem c_0_2_3x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 3])).drop 0).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 3])).drop 5).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 3])).drop 9).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 3])).drop 12).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 3]) = false :=
  node_of_kids (specL 0 0) [0, 2, 3] 6
    (any_drop_split _ _ 0 5 c_0_2_3x0
      (any_drop_split _ _ 5 4 c_0_2_3x1
      (any_drop_split _ _ 9 2 c_0_2_3x2
      (any_drop_split _ _ 11 1 (heavy_step (specL 0 0) [0, 2, 3] 11 6 n_0_2_3_11)
      (c_0_2_3x4)))))

theorem c_0_2_6x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 6])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 6])).drop 3).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 6])).drop 4).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 6])).drop 6).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 6])).drop 9).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 6])).drop 11).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem t_0_2_6 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 6])).drop 17).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 6]) = false :=
  node_of_kids (specL 0 0) [0, 2, 6] 6
    (any_drop_split _ _ 0 3 c_0_2_6x0
      (any_drop_split _ _ 3 1 c_0_2_6x1
      (any_drop_split _ _ 4 1 c_0_2_6x2
      (any_drop_split _ _ 5 1 (heavy_step (specL 0 0) [0, 2, 6] 5 6 n_0_2_6_5)
      (any_drop_split _ _ 6 3 c_0_2_6x4
      (any_drop_split _ _ 9 1 c_0_2_6x5
      (any_drop_split _ _ 10 1 (heavy_step (specL 0 0) [0, 2, 6] 10 6 n_0_2_6_10)
      (any_drop_split _ _ 11 4 c_0_2_6x7
      (any_drop_split _ _ 15 1 (heavy_step (specL 0 0) [0, 2, 6] 15 6 n_0_2_6_15)
      (any_drop_split _ _ 16 1 (heavy_step (specL 0 0) [0, 2, 6] 16 6 n_0_2_6_16)
      (t_0_2_6)))))))))))

theorem c_0_2_8x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 8])).drop 0).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 8])).drop 5).take 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 8])).drop 11).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 8])).drop 15).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 8])).drop 19).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 8]) = false :=
  node_of_kids (specL 0 0) [0, 2, 8] 6
    (any_drop_split _ _ 0 5 c_0_2_8x0
      (any_drop_split _ _ 5 6 c_0_2_8x1
      (any_drop_split _ _ 11 4 c_0_2_8x2
      (any_drop_split _ _ 15 4 c_0_2_8x3
      (c_0_2_8x4)))))

theorem c_0_3_0x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 0])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 0])).drop 4).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 0])).drop 7).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 0])).drop 11).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 0])).drop 13).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 0])).drop 15).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 3, 0]) = false :=
  node_of_kids (specL 0 0) [0, 3, 0] 6
    (any_drop_split _ _ 0 4 c_0_3_0x0
      (any_drop_split _ _ 4 3 c_0_3_0x1
      (any_drop_split _ _ 7 4 c_0_3_0x2
      (any_drop_split _ _ 11 2 c_0_3_0x3
      (any_drop_split _ _ 13 2 c_0_3_0x4
      (c_0_3_0x5))))))

theorem c_0_3_1x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 1])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 1])).drop 4).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 1])).drop 6).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 1])).drop 10).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 1])).drop 15).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 3, 1]) = false :=
  node_of_kids (specL 0 0) [0, 3, 1] 6
    (any_drop_split _ _ 0 4 c_0_3_1x0
      (any_drop_split _ _ 4 1 c_0_3_1x1
      (any_drop_split _ _ 5 1 (heavy_step (specL 0 0) [0, 3, 1] 5 6 n_0_3_1_5)
      (any_drop_split _ _ 6 4 c_0_3_1x3
      (any_drop_split _ _ 10 5 c_0_3_1x4
      (c_0_3_1x5))))))

theorem c_0_3_5x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 5])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 5])).drop 4).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x3 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 5])).drop 8).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 3, 5]) = false :=
  node_of_kids (specL 0 0) [0, 3, 5] 6
    (any_drop_split _ _ 0 4 c_0_3_5x0
      (any_drop_split _ _ 4 3 c_0_3_5x1
      (any_drop_split _ _ 7 1 (heavy_step (specL 0 0) [0, 3, 5] 7 6 n_0_3_5_7)
      (c_0_3_5x3))))

end Triple0None

end LineGram

end Conway99
