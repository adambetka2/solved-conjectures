module

public import Conway99.LineSearch.Triple2Third

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2All

open GramSearch

theorem c_0_0_15_0x0 :
    (((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 0, 15, 0])).drop 0).take 23).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem c_0_0_15_0x1 :
    ((expand (specL 2 7) 4 (nodeAt (specL 2 7) [0, 0, 15, 0])).drop 23).any (dfsOpt (specL 2 7) 5 5) = false := by
  decide +kernel

theorem n_0_0_15_0 :
    dfsOpt (specL 2 7) 6 4 (nodeAt (specL 2 7) [0, 0, 15, 0]) = false :=
  node_of_kids (specL 2 7) [0, 0, 15, 0] 5
    (any_drop_split _ _ 0 23 c_0_0_15_0x0
      (c_0_0_15_0x1))

theorem c_0_0_1x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 1])).drop 0).take 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 1])).drop 18).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 1])).drop 40).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 1])).drop 62).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 1]) = false :=
  node_of_kids (specL 2 7) [0, 0, 1] 6
    (any_drop_split _ _ 0 18 c_0_0_1x0
      (any_drop_split _ _ 18 22 c_0_0_1x1
      (any_drop_split _ _ 40 22 c_0_0_1x2
      (c_0_0_1x3))))

theorem c_0_0_15x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 15])).drop 1).take 23).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_15x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 15])).drop 24).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_15 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 15]) = false :=
  node_of_kids (specL 2 7) [0, 0, 15] 6
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 7) [0, 0, 15] 0 6 n_0_0_15_0)
      (any_drop_split _ _ 1 23 c_0_0_15x1
      (c_0_0_15x2)))

theorem c_0_1_12x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 12])).drop 0).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 12])).drop 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 12]) = false :=
  node_of_kids (specL 2 7) [0, 1, 12] 6
    (any_drop_split _ _ 0 22 c_0_1_12x0
      (c_0_1_12x1))

theorem c_0_1_16x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 16])).drop 0).take 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_16x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 16])).drop 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_16 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 16]) = false :=
  node_of_kids (specL 2 7) [0, 1, 16] 6
    (any_drop_split _ _ 0 18 c_0_1_16x0
      (c_0_1_16x1))

theorem c_0_1_5x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 5])).drop 0).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 5])).drop 22).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 5])).drop 43).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 5])).drop 62).take 17).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 5])).drop 79).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 5]) = false :=
  node_of_kids (specL 2 7) [0, 1, 5] 6
    (any_drop_split _ _ 0 22 c_0_1_5x0
      (any_drop_split _ _ 22 21 c_0_1_5x1
      (any_drop_split _ _ 43 19 c_0_1_5x2
      (any_drop_split _ _ 62 17 c_0_1_5x3
      (c_0_1_5x4)))))

theorem c_0_2_10x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 10])).drop 0).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 10])).drop 21).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 10])).drop 42).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 10]) = false :=
  node_of_kids (specL 2 7) [0, 2, 10] 6
    (any_drop_split _ _ 0 21 c_0_2_10x0
      (any_drop_split _ _ 21 21 c_0_2_10x1
      (c_0_2_10x2)))

theorem c_0_2_11x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 11])).drop 0).take 12).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 11])).drop 12).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 11])).drop 31).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 11]) = false :=
  node_of_kids (specL 2 7) [0, 2, 11] 6
    (any_drop_split _ _ 0 12 c_0_2_11x0
      (any_drop_split _ _ 12 19 c_0_2_11x1
      (c_0_2_11x2)))

theorem c_0_2_3x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 3])).drop 0).take 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 3])).drop 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 3]) = false :=
  node_of_kids (specL 2 7) [0, 2, 3] 6
    (any_drop_split _ _ 0 18 c_0_2_3x0
      (c_0_2_3x1))

theorem c_0_2_5x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 5])).drop 0).take 7).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 5])).drop 7).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 5])).drop 28).take 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 5])).drop 46).take 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x4 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 5])).drop 61).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 5]) = false :=
  node_of_kids (specL 2 7) [0, 2, 5] 6
    (any_drop_split _ _ 0 7 c_0_2_5x0
      (any_drop_split _ _ 7 21 c_0_2_5x1
      (any_drop_split _ _ 28 18 c_0_2_5x2
      (any_drop_split _ _ 46 15 c_0_2_5x3
      (c_0_2_5x4)))))

theorem c_0_2_6x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 6])).drop 0).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 6])).drop 20).take 17).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 6])).drop 37).take 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 6])).drop 52).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 6]) = false :=
  node_of_kids (specL 2 7) [0, 2, 6] 6
    (any_drop_split _ _ 0 20 c_0_2_6x0
      (any_drop_split _ _ 20 17 c_0_2_6x1
      (any_drop_split _ _ 37 15 c_0_2_6x2
      (c_0_2_6x3))))

theorem c_0_3_4x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 4])).drop 0).take 11).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 4])).drop 11).take 11).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 4])).drop 22).take 5).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 4])).drop 27).take 8).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x4 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 4])).drop 35).take 6).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x5 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 4])).drop 41).take 8).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x6 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 4])).drop 49).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 3, 4]) = false :=
  node_of_kids (specL 2 7) [0, 3, 4] 6
    (any_drop_split _ _ 0 11 c_0_3_4x0
      (any_drop_split _ _ 11 11 c_0_3_4x1
      (any_drop_split _ _ 22 5 c_0_3_4x2
      (any_drop_split _ _ 27 8 c_0_3_4x3
      (any_drop_split _ _ 35 6 c_0_3_4x4
      (any_drop_split _ _ 41 8 c_0_3_4x5
      (c_0_3_4x6)))))))

theorem c_0_3_6x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 6])).drop 0).take 9).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 6])).drop 9).take 13).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 6])).drop 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 3, 6]) = false :=
  node_of_kids (specL 2 7) [0, 3, 6] 6
    (any_drop_split _ _ 0 9 c_0_3_6x0
      (any_drop_split _ _ 9 13 c_0_3_6x1
      (c_0_3_6x2)))

end Triple2All

end LineGram

end Conway99
