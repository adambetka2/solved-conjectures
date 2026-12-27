module

public import Conway99.LineSearch.Triple0NoneB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple0None

open GramSearch

theorem c_0_0_7_13x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 7, 13])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_7_13x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 7, 13])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_7_13 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 7, 13]) = false :=
  node_of_kids (specL 0 0) [0, 0, 7, 13] 5
    (any_drop_split _ _ 0 1 c_0_0_7_13x0
      (c_0_0_7_13x1))

theorem c_0_1_0_19x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 0, 19])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_0_19x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 0, 19])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_0_19 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 0, 19]) = false :=
  node_of_kids (specL 0 0) [0, 1, 0, 19] 5
    (any_drop_split _ _ 0 9 c_0_1_0_19x0
      (c_0_1_0_19x1))

theorem c_0_1_0_24x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 0, 24])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_0_24x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 0, 24])).drop 9).take 12).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_0_24x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 0, 24])).drop 21).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_0_24 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 0, 24]) = false :=
  node_of_kids (specL 0 0) [0, 1, 0, 24] 5
    (any_drop_split _ _ 0 9 c_0_1_0_24x0
      (any_drop_split _ _ 9 12 c_0_1_0_24x1
      (c_0_1_0_24x2)))

theorem c_0_1_0_7x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 0, 7])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_0_7x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 0, 7])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_0_7 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 0, 7]) = false :=
  node_of_kids (specL 0 0) [0, 1, 0, 7] 5
    (any_drop_split _ _ 0 9 c_0_1_0_7x0
      (c_0_1_0_7x1))

theorem c_0_1_14_8x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 14, 8])).drop 0).take 5).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_14_8x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 14, 8])).drop 5).take 12).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_14_8x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 14, 8])).drop 17).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_14_8 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 14, 8]) = false :=
  node_of_kids (specL 0 0) [0, 1, 14, 8] 5
    (any_drop_split _ _ 0 5 c_0_1_14_8x0
      (any_drop_split _ _ 5 12 c_0_1_14_8x1
      (c_0_1_14_8x2)))

theorem c_0_1_3_15x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 3, 15])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_3_15x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 3, 15])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_3_15 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 3, 15]) = false :=
  node_of_kids (specL 0 0) [0, 1, 3, 15] 5
    (any_drop_split _ _ 0 1 c_0_1_3_15x0
      (c_0_1_3_15x1))

theorem c_0_2_11_14x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 11, 14])).drop 0).take 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_11_14x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 11, 14])).drop 9).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_11_14 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 11, 14]) = false :=
  node_of_kids (specL 0 0) [0, 2, 11, 14] 5
    (any_drop_split _ _ 0 9 c_0_2_11_14x0
      (c_0_2_11_14x1))

theorem c_0_2_9_10x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 9, 10])).drop 0).take 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_9_10x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 9, 10])).drop 10).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_9_10 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 9, 10]) = false :=
  node_of_kids (specL 0 0) [0, 2, 9, 10] 5
    (any_drop_split _ _ 0 10 c_0_2_9_10x0
      (c_0_2_9_10x1))

theorem c_0_2_9_13x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 9, 13])).drop 0).take 11).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_9_13x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 9, 13])).drop 11).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_9_13 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 9, 13]) = false :=
  node_of_kids (specL 0 0) [0, 2, 9, 13] 5
    (any_drop_split _ _ 0 11 c_0_2_9_13x0
      (c_0_2_9_13x1))

theorem c_0_2_9_5x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 9, 5])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_9_5x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 9, 5])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_9_5 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 9, 5]) = false :=
  node_of_kids (specL 0 0) [0, 2, 9, 5] 5
    (any_drop_split _ _ 0 1 c_0_2_9_5x0
      (c_0_2_9_5x1))

theorem c_0_2_9_7x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 9, 7])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_9_7x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 9, 7])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_9_7 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 9, 7]) = false :=
  node_of_kids (specL 0 0) [0, 2, 9, 7] 5
    (any_drop_split _ _ 0 1 c_0_2_9_7x0
      (c_0_2_9_7x1))

theorem c_0_3_7_4x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 7, 4])).drop 0).take 8).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_7_4x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 7, 4])).drop 8).take 4).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_7_4x2 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 7, 4])).drop 12).take 3).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_7_4x3 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 7, 4])).drop 15).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_3_7_4 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 3, 7, 4]) = false :=
  node_of_kids (specL 0 0) [0, 3, 7, 4] 5
    (any_drop_split _ _ 0 8 c_0_3_7_4x0
      (any_drop_split _ _ 8 4 c_0_3_7_4x1
      (any_drop_split _ _ 12 3 c_0_3_7_4x2
      (c_0_3_7_4x3))))

theorem c_0_0_0x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 0])).drop 0).take 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 0])).drop 6).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 0])).drop 11).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 0])).drop 15).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 0])).drop 19).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 0])).drop 23).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 0]) = false :=
  node_of_kids (specL 0 0) [0, 0, 0] 6
    (any_drop_split _ _ 0 6 c_0_0_0x0
      (any_drop_split _ _ 6 5 c_0_0_0x1
      (any_drop_split _ _ 11 4 c_0_0_0x2
      (any_drop_split _ _ 15 4 c_0_0_0x3
      (any_drop_split _ _ 19 4 c_0_0_0x4
      (c_0_0_0x5))))))

theorem c_0_0_3x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 3])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 3])).drop 4).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 3])).drop 6).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 3])).drop 8).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 3])).drop 11).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 3])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 3]) = false :=
  node_of_kids (specL 0 0) [0, 0, 3] 6
    (any_drop_split _ _ 0 4 c_0_0_3x0
      (any_drop_split _ _ 4 2 c_0_0_3x1
      (any_drop_split _ _ 6 2 c_0_0_3x2
      (any_drop_split _ _ 8 3 c_0_0_3x3
      (any_drop_split _ _ 11 3 c_0_0_3x4
      (c_0_0_3x5))))))

theorem c_0_0_7x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 7])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 7])).drop 3).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 7])).drop 7).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 7])).drop 11).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 7])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 7]) = false :=
  node_of_kids (specL 0 0) [0, 0, 7] 6
    (any_drop_split _ _ 0 3 c_0_0_7x0
      (any_drop_split _ _ 3 4 c_0_0_7x1
      (any_drop_split _ _ 7 4 c_0_0_7x2
      (any_drop_split _ _ 11 2 c_0_0_7x3
      (any_drop_split _ _ 13 1 (heavy_step (specL 0 0) [0, 0, 7] 13 6 n_0_0_7_13)
      (c_0_0_7x5))))))

theorem c_0_1_0x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 0).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 1).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 2).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 5).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 8).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 11).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 12).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x8 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 13).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x9 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 14).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x10 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 15).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x11 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 18).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x13 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 20).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x14 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 23).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem t_0_1_0 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 0])).drop 25).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 0]) = false :=
  node_of_kids (specL 0 0) [0, 1, 0] 6
    (any_drop_split _ _ 0 1 c_0_1_0x0
      (any_drop_split _ _ 1 1 c_0_1_0x1
      (any_drop_split _ _ 2 3 c_0_1_0x2
      (any_drop_split _ _ 5 2 c_0_1_0x3
      (any_drop_split _ _ 7 1 (heavy_step (specL 0 0) [0, 1, 0] 7 6 n_0_1_0_7)
      (any_drop_split _ _ 8 3 c_0_1_0x5
      (any_drop_split _ _ 11 1 c_0_1_0x6
      (any_drop_split _ _ 12 1 c_0_1_0x7
      (any_drop_split _ _ 13 1 c_0_1_0x8
      (any_drop_split _ _ 14 1 c_0_1_0x9
      (any_drop_split _ _ 15 3 c_0_1_0x10
      (any_drop_split _ _ 18 1 c_0_1_0x11
      (any_drop_split _ _ 19 1 (heavy_step (specL 0 0) [0, 1, 0] 19 6 n_0_1_0_19)
      (any_drop_split _ _ 20 3 c_0_1_0x13
      (any_drop_split _ _ 23 1 c_0_1_0x14
      (any_drop_split _ _ 24 1 (heavy_step (specL 0 0) [0, 1, 0] 24 6 n_0_1_0_24)
      (t_0_1_0)))))))))))))))))

theorem c_0_1_13x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 13])).drop 0).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 13])).drop 2).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 13])).drop 6).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 13])).drop 9).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 13])).drop 12).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_13 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 13]) = false :=
  node_of_kids (specL 0 0) [0, 1, 13] 6
    (any_drop_split _ _ 0 2 c_0_1_13x0
      (any_drop_split _ _ 2 4 c_0_1_13x1
      (any_drop_split _ _ 6 3 c_0_1_13x2
      (any_drop_split _ _ 9 3 c_0_1_13x3
      (c_0_1_13x4)))))

theorem c_0_1_14x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 14])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 14])).drop 4).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x3 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 14])).drop 9).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_14 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 14]) = false :=
  node_of_kids (specL 0 0) [0, 1, 14] 6
    (any_drop_split _ _ 0 4 c_0_1_14x0
      (any_drop_split _ _ 4 4 c_0_1_14x1
      (any_drop_split _ _ 8 1 (heavy_step (specL 0 0) [0, 1, 14] 8 6 n_0_1_14_8)
      (c_0_1_14x3))))

theorem c_0_1_3x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 3])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 3])).drop 3).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 3])).drop 7).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 3])).drop 11).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 3])).drop 16).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 3]) = false :=
  node_of_kids (specL 0 0) [0, 1, 3] 6
    (any_drop_split _ _ 0 3 c_0_1_3x0
      (any_drop_split _ _ 3 4 c_0_1_3x1
      (any_drop_split _ _ 7 4 c_0_1_3x2
      (any_drop_split _ _ 11 4 c_0_1_3x3
      (any_drop_split _ _ 15 1 (heavy_step (specL 0 0) [0, 1, 3] 15 6 n_0_1_3_15)
      (c_0_1_3x5))))))

theorem c_0_1_4x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 4])).drop 0).take 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 4])).drop 6).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 4])).drop 11).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 4])).drop 15).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 4])).drop 19).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 4]) = false :=
  node_of_kids (specL 0 0) [0, 1, 4] 6
    (any_drop_split _ _ 0 6 c_0_1_4x0
      (any_drop_split _ _ 6 5 c_0_1_4x1
      (any_drop_split _ _ 11 4 c_0_1_4x2
      (any_drop_split _ _ 15 4 c_0_1_4x3
      (c_0_1_4x4)))))

theorem c_0_1_6x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 6])).drop 0).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 6])).drop 5).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 6])).drop 8).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 6])).drop 13).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 6])).drop 16).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 6]) = false :=
  node_of_kids (specL 0 0) [0, 1, 6] 6
    (any_drop_split _ _ 0 5 c_0_1_6x0
      (any_drop_split _ _ 5 3 c_0_1_6x1
      (any_drop_split _ _ 8 5 c_0_1_6x2
      (any_drop_split _ _ 13 3 c_0_1_6x3
      (c_0_1_6x4)))))

theorem c_0_1_8x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 8])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 8])).drop 4).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 8])).drop 7).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 8])).drop 9).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 8])).drop 12).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 8])).drop 15).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 8])).drop 18).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x7 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 8])).drop 21).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 8]) = false :=
  node_of_kids (specL 0 0) [0, 1, 8] 6
    (any_drop_split _ _ 0 4 c_0_1_8x0
      (any_drop_split _ _ 4 3 c_0_1_8x1
      (any_drop_split _ _ 7 2 c_0_1_8x2
      (any_drop_split _ _ 9 3 c_0_1_8x3
      (any_drop_split _ _ 12 3 c_0_1_8x4
      (any_drop_split _ _ 15 3 c_0_1_8x5
      (any_drop_split _ _ 18 3 c_0_1_8x6
      (c_0_1_8x7))))))))

theorem c_0_2_11x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 11])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 11])).drop 4).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 11])).drop 8).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 11])).drop 12).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem t_0_2_11 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 11])).drop 15).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 11]) = false :=
  node_of_kids (specL 0 0) [0, 2, 11] 6
    (any_drop_split _ _ 0 4 c_0_2_11x0
      (any_drop_split _ _ 4 4 c_0_2_11x1
      (any_drop_split _ _ 8 4 c_0_2_11x2
      (any_drop_split _ _ 12 2 c_0_2_11x3
      (any_drop_split _ _ 14 1 (heavy_step (specL 0 0) [0, 2, 11] 14 6 n_0_2_11_14)
      (t_0_2_11))))))

theorem c_0_2_9x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 9])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 9])).drop 4).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 9])).drop 6).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 9])).drop 8).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 9])).drop 9).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x8 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 9])).drop 11).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x10 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 9])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_9 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 9]) = false :=
  node_of_kids (specL 0 0) [0, 2, 9] 6
    (any_drop_split _ _ 0 4 c_0_2_9x0
      (any_drop_split _ _ 4 1 c_0_2_9x1
      (any_drop_split _ _ 5 1 (heavy_step (specL 0 0) [0, 2, 9] 5 6 n_0_2_9_5)
      (any_drop_split _ _ 6 1 c_0_2_9x3
      (any_drop_split _ _ 7 1 (heavy_step (specL 0 0) [0, 2, 9] 7 6 n_0_2_9_7)
      (any_drop_split _ _ 8 1 c_0_2_9x5
      (any_drop_split _ _ 9 1 c_0_2_9x6
      (any_drop_split _ _ 10 1 (heavy_step (specL 0 0) [0, 2, 9] 10 6 n_0_2_9_10)
      (any_drop_split _ _ 11 2 c_0_2_9x8
      (any_drop_split _ _ 13 1 (heavy_step (specL 0 0) [0, 2, 9] 13 6 n_0_2_9_13)
      (c_0_2_9x10)))))))))))

theorem c_0_3_7x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 7])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 7])).drop 5).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x3 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 7])).drop 9).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_7 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 3, 7]) = false :=
  node_of_kids (specL 0 0) [0, 3, 7] 6
    (any_drop_split _ _ 0 4 c_0_3_7x0
      (any_drop_split _ _ 4 1 (heavy_step (specL 0 0) [0, 3, 7] 4 6 n_0_3_7_4)
      (any_drop_split _ _ 5 4 c_0_3_7x2
      (c_0_3_7x3))))

end Triple0None

end LineGram

end Conway99
