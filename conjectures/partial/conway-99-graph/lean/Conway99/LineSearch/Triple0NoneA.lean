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

theorem c_0_0_11_8x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 11, 8])).drop 0).take 8).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_11_8x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 11, 8])).drop 8).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_11_8 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 11, 8]) = false :=
  node_of_kids (specL 0 0) [0, 0, 11, 8] 5
    (any_drop_split _ _ 0 8 c_0_0_11_8x0
      (c_0_0_11_8x1))

theorem c_0_0_13_7x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 13, 7])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_13_7x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 0, 13, 7])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_13_7 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 0, 13, 7]) = false :=
  node_of_kids (specL 0 0) [0, 0, 13, 7] 5
    (any_drop_split _ _ 0 1 c_0_0_13_7x0
      (c_0_0_13_7x1))

theorem c_0_1_12_13x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 12, 13])).drop 0).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_12_13x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 12, 13])).drop 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_12_13 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 12, 13]) = false :=
  node_of_kids (specL 0 0) [0, 1, 12, 13] 5
    (any_drop_split _ _ 0 1 c_0_1_12_13x0
      (c_0_1_12_13x1))

theorem c_0_1_5_0x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 0])).drop 0).take 19).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_0x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 0])).drop 19).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_0 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 5, 0]) = false :=
  node_of_kids (specL 0 0) [0, 1, 5, 0] 5
    (any_drop_split _ _ 0 19 c_0_1_5_0x0
      (c_0_1_5_0x1))

theorem c_0_1_5_19x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 19])).drop 0).take 12).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_19x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 19])).drop 12).take 2).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_19x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 19])).drop 14).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_19 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 5, 19]) = false :=
  node_of_kids (specL 0 0) [0, 1, 5, 19] 5
    (any_drop_split _ _ 0 12 c_0_1_5_19x0
      (any_drop_split _ _ 12 2 c_0_1_5_19x1
      (c_0_1_5_19x2)))

theorem c_0_1_5_22x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 22])).drop 0).take 12).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_22x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 22])).drop 12).take 5).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_22x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 22])).drop 17).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_22 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 5, 22]) = false :=
  node_of_kids (specL 0 0) [0, 1, 5, 22] 5
    (any_drop_split _ _ 0 12 c_0_1_5_22x0
      (any_drop_split _ _ 12 5 c_0_1_5_22x1
      (c_0_1_5_22x2)))

theorem c_0_1_5_8x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 8])).drop 0).take 3).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_8x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 8])).drop 3).take 1).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_8x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 1, 5, 8])).drop 4).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_8 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 1, 5, 8]) = false :=
  node_of_kids (specL 0 0) [0, 1, 5, 8] 5
    (any_drop_split _ _ 0 3 c_0_1_5_8x0
      (any_drop_split _ _ 3 1 c_0_1_5_8x1
      (c_0_1_5_8x2)))

theorem c_0_2_7_9x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 7, 9])).drop 0).take 5).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_7_9x1 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 7, 9])).drop 5).take 15).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_2_7_9x2 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 2, 7, 9])).drop 20).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_2_7_9 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 2, 7, 9]) = false :=
  node_of_kids (specL 0 0) [0, 2, 7, 9] 5
    (any_drop_split _ _ 0 5 c_0_2_7_9x0
      (any_drop_split _ _ 5 15 c_0_2_7_9x1
      (c_0_2_7_9x2)))

theorem c_0_3_2_7x0 :
    (((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 2, 7])).drop 0).take 8).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem c_0_3_2_7x1 :
    ((expand (specL 0 0) 4 (nodeAt (specL 0 0) [0, 3, 2, 7])).drop 8).any (dfsOpt (specL 0 0) 5 5) = false := by
  decide +kernel

theorem n_0_3_2_7 :
    dfsOpt (specL 0 0) 6 4 (nodeAt (specL 0 0) [0, 3, 2, 7]) = false :=
  node_of_kids (specL 0 0) [0, 3, 2, 7] 5
    (any_drop_split _ _ 0 8 c_0_3_2_7x0
      (c_0_3_2_7x1))

theorem c_0_0_10x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 10])).drop 0).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 10])).drop 5).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 10])).drop 10).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 10])).drop 14).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 10])).drop 18).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 10]) = false :=
  node_of_kids (specL 0 0) [0, 0, 10] 6
    (any_drop_split _ _ 0 5 c_0_0_10x0
      (any_drop_split _ _ 5 5 c_0_0_10x1
      (any_drop_split _ _ 10 4 c_0_0_10x2
      (any_drop_split _ _ 14 4 c_0_0_10x3
      (c_0_0_10x4)))))

theorem c_0_0_11x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 11])).drop 0).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 11])).drop 5).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 11])).drop 9).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 11])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 11]) = false :=
  node_of_kids (specL 0 0) [0, 0, 11] 6
    (any_drop_split _ _ 0 5 c_0_0_11x0
      (any_drop_split _ _ 5 3 c_0_0_11x1
      (any_drop_split _ _ 8 1 (heavy_step (specL 0 0) [0, 0, 11] 8 6 n_0_0_11_8)
      (any_drop_split _ _ 9 5 c_0_0_11x3
      (c_0_0_11x4)))))

theorem c_0_0_12x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 12])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 12])).drop 4).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 12])).drop 7).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 12])).drop 11).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 12])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 12]) = false :=
  node_of_kids (specL 0 0) [0, 0, 12] 6
    (any_drop_split _ _ 0 4 c_0_0_12x0
      (any_drop_split _ _ 4 3 c_0_0_12x1
      (any_drop_split _ _ 7 4 c_0_0_12x2
      (any_drop_split _ _ 11 3 c_0_0_12x3
      (c_0_0_12x4)))))

theorem c_0_0_13x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 13])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 13])).drop 4).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 13])).drop 8).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 13])).drop 11).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 13])).drop 16).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_13 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 13]) = false :=
  node_of_kids (specL 0 0) [0, 0, 13] 6
    (any_drop_split _ _ 0 4 c_0_0_13x0
      (any_drop_split _ _ 4 3 c_0_0_13x1
      (any_drop_split _ _ 7 1 (heavy_step (specL 0 0) [0, 0, 13] 7 6 n_0_0_13_7)
      (any_drop_split _ _ 8 3 c_0_0_13x3
      (any_drop_split _ _ 11 5 c_0_0_13x4
      (c_0_0_13x5))))))

theorem c_0_0_2x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 2])).drop 0).take 6).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 2])).drop 6).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 2])).drop 10).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 2])).drop 14).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 2])).drop 18).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 2])).drop 22).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 2]) = false :=
  node_of_kids (specL 0 0) [0, 0, 2] 6
    (any_drop_split _ _ 0 6 c_0_0_2x0
      (any_drop_split _ _ 6 4 c_0_0_2x1
      (any_drop_split _ _ 10 4 c_0_0_2x2
      (any_drop_split _ _ 14 4 c_0_0_2x3
      (any_drop_split _ _ 18 4 c_0_0_2x4
      (c_0_0_2x5))))))

theorem c_0_0_6x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 3).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 6).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 10).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 13).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 16).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 18).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 19).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x8 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 0, 6])).drop 21).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 0, 6]) = false :=
  node_of_kids (specL 0 0) [0, 0, 6] 6
    (any_drop_split _ _ 0 3 c_0_0_6x0
      (any_drop_split _ _ 3 3 c_0_0_6x1
      (any_drop_split _ _ 6 4 c_0_0_6x2
      (any_drop_split _ _ 10 3 c_0_0_6x3
      (any_drop_split _ _ 13 3 c_0_0_6x4
      (any_drop_split _ _ 16 2 c_0_0_6x5
      (any_drop_split _ _ 18 1 c_0_0_6x6
      (any_drop_split _ _ 19 2 c_0_0_6x7
      (c_0_0_6x8)))))))))

theorem c_0_1_12x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 12])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 12])).drop 4).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 12])).drop 8).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 12])).drop 11).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 12])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 12]) = false :=
  node_of_kids (specL 0 0) [0, 1, 12] 6
    (any_drop_split _ _ 0 4 c_0_1_12x0
      (any_drop_split _ _ 4 4 c_0_1_12x1
      (any_drop_split _ _ 8 3 c_0_1_12x2
      (any_drop_split _ _ 11 2 c_0_1_12x3
      (any_drop_split _ _ 13 1 (heavy_step (specL 0 0) [0, 1, 12] 13 6 n_0_1_12_13)
      (c_0_1_12x5))))))

theorem c_0_1_5x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 1).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 2).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 3).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 6).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 7).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 9).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x8 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 13).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x9 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 14).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x10 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 17).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x11 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 18).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x13 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 20).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem t_0_1_5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 5])).drop 23).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 5]) = false :=
  node_of_kids (specL 0 0) [0, 1, 5] 6
    (any_drop_split _ _ 0 1 (heavy_step (specL 0 0) [0, 1, 5] 0 6 n_0_1_5_0)
      (any_drop_split _ _ 1 1 c_0_1_5x1
      (any_drop_split _ _ 2 1 c_0_1_5x2
      (any_drop_split _ _ 3 3 c_0_1_5x3
      (any_drop_split _ _ 6 1 c_0_1_5x4
      (any_drop_split _ _ 7 1 c_0_1_5x5
      (any_drop_split _ _ 8 1 (heavy_step (specL 0 0) [0, 1, 5] 8 6 n_0_1_5_8)
      (any_drop_split _ _ 9 4 c_0_1_5x7
      (any_drop_split _ _ 13 1 c_0_1_5x8
      (any_drop_split _ _ 14 3 c_0_1_5x9
      (any_drop_split _ _ 17 1 c_0_1_5x10
      (any_drop_split _ _ 18 1 c_0_1_5x11
      (any_drop_split _ _ 19 1 (heavy_step (specL 0 0) [0, 1, 5] 19 6 n_0_1_5_19)
      (any_drop_split _ _ 20 2 c_0_1_5x13
      (any_drop_split _ _ 22 1 (heavy_step (specL 0 0) [0, 1, 5] 22 6 n_0_1_5_22)
      (t_0_1_5))))))))))))))))

theorem c_0_1_9x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 9])).drop 0).take 5).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 9])).drop 5).take 7).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 9])).drop 12).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 9])).drop 16).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 1, 9])).drop 19).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 1, 9]) = false :=
  node_of_kids (specL 0 0) [0, 1, 9] 6
    (any_drop_split _ _ 0 5 c_0_1_9x0
      (any_drop_split _ _ 5 7 c_0_1_9x1
      (any_drop_split _ _ 12 4 c_0_1_9x2
      (any_drop_split _ _ 16 3 c_0_1_9x3
      (c_0_1_9x4)))))

theorem c_0_2_1x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 0).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 3).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 6).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 8).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 10).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x5 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 12).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x6 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 15).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x7 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 18).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x8 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 1])).drop 21).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 1]) = false :=
  node_of_kids (specL 0 0) [0, 2, 1] 6
    (any_drop_split _ _ 0 3 c_0_2_1x0
      (any_drop_split _ _ 3 3 c_0_2_1x1
      (any_drop_split _ _ 6 2 c_0_2_1x2
      (any_drop_split _ _ 8 2 c_0_2_1x3
      (any_drop_split _ _ 10 2 c_0_2_1x4
      (any_drop_split _ _ 12 3 c_0_2_1x5
      (any_drop_split _ _ 15 3 c_0_2_1x6
      (any_drop_split _ _ 18 3 c_0_2_1x7
      (c_0_2_1x8)))))))))

theorem c_0_2_7x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 7])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 7])).drop 4).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 7])).drop 8).take 1).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem t_0_2_7 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 2, 7])).drop 10).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 2, 7]) = false :=
  node_of_kids (specL 0 0) [0, 2, 7] 6
    (any_drop_split _ _ 0 4 c_0_2_7x0
      (any_drop_split _ _ 4 4 c_0_2_7x1
      (any_drop_split _ _ 8 1 c_0_2_7x2
      (any_drop_split _ _ 9 1 (heavy_step (specL 0 0) [0, 2, 7] 9 6 n_0_2_7_9)
      (t_0_2_7)))))

theorem c_0_3_2x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 2])).drop 0).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 2])).drop 4).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 2])).drop 8).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x4 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 2])).drop 12).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 3, 2]) = false :=
  node_of_kids (specL 0 0) [0, 3, 2] 6
    (any_drop_split _ _ 0 4 c_0_3_2x0
      (any_drop_split _ _ 4 3 c_0_3_2x1
      (any_drop_split _ _ 7 1 (heavy_step (specL 0 0) [0, 3, 2] 7 6 n_0_3_2_7)
      (any_drop_split _ _ 8 4 c_0_3_2x3
      (c_0_3_2x4)))))

theorem c_0_3_4x0 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 4])).drop 0).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 4])).drop 2).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 4])).drop 5).take 3).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x3 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 4])).drop 8).take 4).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x4 :
    (((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 4])).drop 12).take 2).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x5 :
    ((expand (specL 0 0) 3 (nodeAt (specL 0 0) [0, 3, 4])).drop 14).any (dfsOpt (specL 0 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 0 0) 7 3 (nodeAt (specL 0 0) [0, 3, 4]) = false :=
  node_of_kids (specL 0 0) [0, 3, 4] 6
    (any_drop_split _ _ 0 2 c_0_3_4x0
      (any_drop_split _ _ 2 3 c_0_3_4x1
      (any_drop_split _ _ 5 3 c_0_3_4x2
      (any_drop_split _ _ 8 4 c_0_3_4x3
      (any_drop_split _ _ 12 2 c_0_3_4x4
      (c_0_3_4x5))))))

end Triple0None

end LineGram

end Conway99
