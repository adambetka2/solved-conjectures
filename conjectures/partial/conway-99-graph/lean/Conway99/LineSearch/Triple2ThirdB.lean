module

public import Conway99.LineSearch.Triple1All

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2Third

open GramSearch

theorem c_0_0_3_7x0 :
    (((expand (specL 2 4) 4 (nodeAt (specL 2 4) [0, 0, 3, 7])).drop 0).take 23).any (dfsOpt (specL 2 4) 5 5) = false := by
  decide +kernel

theorem c_0_0_3_7x1 :
    ((expand (specL 2 4) 4 (nodeAt (specL 2 4) [0, 0, 3, 7])).drop 23).any (dfsOpt (specL 2 4) 5 5) = false := by
  decide +kernel

theorem n_0_0_3_7 :
    dfsOpt (specL 2 4) 6 4 (nodeAt (specL 2 4) [0, 0, 3, 7]) = false :=
  node_of_kids (specL 2 4) [0, 0, 3, 7] 5
    (any_drop_split _ _ 0 23 c_0_0_3_7x0
      (c_0_0_3_7x1))

theorem c_0_4_0_1x0 :
    (((expand (specL 2 4) 4 (nodeAt (specL 2 4) [0, 4, 0, 1])).drop 0).take 14).any (dfsOpt (specL 2 4) 5 5) = false := by
  decide +kernel

theorem c_0_4_0_1x1 :
    ((expand (specL 2 4) 4 (nodeAt (specL 2 4) [0, 4, 0, 1])).drop 14).any (dfsOpt (specL 2 4) 5 5) = false := by
  decide +kernel

theorem n_0_4_0_1 :
    dfsOpt (specL 2 4) 6 4 (nodeAt (specL 2 4) [0, 4, 0, 1]) = false :=
  node_of_kids (specL 2 4) [0, 4, 0, 1] 5
    (any_drop_split _ _ 0 14 c_0_4_0_1x0
      (c_0_4_0_1x1))

theorem c_0_0_3x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 3])).drop 0).take 7).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 3])).drop 8).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 0, 3]) = false :=
  node_of_kids (specL 2 4) [0, 0, 3] 6
    (any_drop_split _ _ 0 7 c_0_0_3x0
      (any_drop_split _ _ 7 1 (heavy_step (specL 2 4) [0, 0, 3] 7 6 n_0_0_3_7)
      (c_0_0_3x2)))

theorem c_0_0_7x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 7])).drop 0).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 7])).drop 19).take 20).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 0, 7])).drop 39).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 0, 7]) = false :=
  node_of_kids (specL 2 4) [0, 0, 7] 6
    (any_drop_split _ _ 0 19 c_0_0_7x0
      (any_drop_split _ _ 19 20 c_0_0_7x1
      (c_0_0_7x2)))

theorem c_0_1_12x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 12])).drop 0).take 22).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 12])).drop 22).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 12]) = false :=
  node_of_kids (specL 2 4) [0, 1, 12] 6
    (any_drop_split _ _ 0 22 c_0_1_12x0
      (c_0_1_12x1))

theorem c_0_1_16x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 16])).drop 0).take 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_16x1 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 16])).drop 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_16 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 16]) = false :=
  node_of_kids (specL 2 4) [0, 1, 16] 6
    (any_drop_split _ _ 0 18 c_0_1_16x0
      (c_0_1_16x1))

theorem c_0_1_5x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 5])).drop 0).take 22).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 5])).drop 22).take 21).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 5])).drop 43).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 5])).drop 62).take 17).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 1, 5])).drop 79).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 1, 5]) = false :=
  node_of_kids (specL 2 4) [0, 1, 5] 6
    (any_drop_split _ _ 0 22 c_0_1_5x0
      (any_drop_split _ _ 22 21 c_0_1_5x1
      (any_drop_split _ _ 43 19 c_0_1_5x2
      (any_drop_split _ _ 62 17 c_0_1_5x3
      (c_0_1_5x4)))))

theorem c_0_2_1x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 1])).drop 0).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 1])).drop 19).take 6).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 1])).drop 25).take 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 1])).drop 43).take 16).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 1])).drop 59).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 1]) = false :=
  node_of_kids (specL 2 4) [0, 2, 1] 6
    (any_drop_split _ _ 0 19 c_0_2_1x0
      (any_drop_split _ _ 19 6 c_0_2_1x1
      (any_drop_split _ _ 25 18 c_0_2_1x2
      (any_drop_split _ _ 43 16 c_0_2_1x3
      (c_0_2_1x4)))))

theorem c_0_2_2x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 2])).drop 0).take 22).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 2])).drop 22).take 19).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 2])).drop 41).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 2]) = false :=
  node_of_kids (specL 2 4) [0, 2, 2] 6
    (any_drop_split _ _ 0 22 c_0_2_2x0
      (any_drop_split _ _ 22 19 c_0_2_2x1
      (c_0_2_2x2)))

theorem c_0_2_3x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 3])).drop 0).take 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 3])).drop 18).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 3]) = false :=
  node_of_kids (specL 2 4) [0, 2, 3] 6
    (any_drop_split _ _ 0 18 c_0_2_3x0
      (c_0_2_3x1))

theorem c_0_2_6x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 6])).drop 0).take 20).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 6])).drop 20).take 17).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 6])).drop 37).take 15).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 2, 6])).drop 52).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 2, 6]) = false :=
  node_of_kids (specL 2 4) [0, 2, 6] 6
    (any_drop_split _ _ 0 20 c_0_2_6x0
      (any_drop_split _ _ 20 17 c_0_2_6x1
      (any_drop_split _ _ 37 15 c_0_2_6x2
      (c_0_2_6x3))))

theorem c_0_3_1x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 1])).drop 0).take 12).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 1])).drop 12).take 10).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 1])).drop 22).take 8).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x3 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 1])).drop 30).take 9).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x4 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 1])).drop 39).take 9).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x5 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 1])).drop 48).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 3, 1]) = false :=
  node_of_kids (specL 2 4) [0, 3, 1] 6
    (any_drop_split _ _ 0 12 c_0_3_1x0
      (any_drop_split _ _ 12 10 c_0_3_1x1
      (any_drop_split _ _ 22 8 c_0_3_1x2
      (any_drop_split _ _ 30 9 c_0_3_1x3
      (any_drop_split _ _ 39 9 c_0_3_1x4
      (c_0_3_1x5))))))

theorem c_0_3_6x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 6])).drop 0).take 11).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 3, 6])).drop 11).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 3, 6]) = false :=
  node_of_kids (specL 2 4) [0, 3, 6] 6
    (any_drop_split _ _ 0 11 c_0_3_6x0
      (c_0_3_6x1))

theorem c_0_4_0x0 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 4, 0])).drop 0).take 1).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_4_0x2 :
    (((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 4, 0])).drop 2).take 1).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem c_0_4_0x3 :
    ((expand (specL 2 4) 3 (nodeAt (specL 2 4) [0, 4, 0])).drop 3).any (dfsOpt (specL 2 4) 6 4) = false := by
  decide +kernel

theorem n_0_4_0 :
    dfsOpt (specL 2 4) 7 3 (nodeAt (specL 2 4) [0, 4, 0]) = false :=
  node_of_kids (specL 2 4) [0, 4, 0] 6
    (any_drop_split _ _ 0 1 c_0_4_0x0
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 4) [0, 4, 0] 1 6 n_0_4_0_1)
      (any_drop_split _ _ 2 1 c_0_4_0x2
      (c_0_4_0x3))))

end Triple2Third

end LineGram

end Conway99
