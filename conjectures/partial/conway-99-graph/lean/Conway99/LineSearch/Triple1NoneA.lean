module

public import Conway99.LineSearch.Triple0None

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1None

open GramSearch

theorem c_0_1_8_1_7x0 :
    (((expand (specL 1 0) 5 (nodeAt (specL 1 0) [0, 1, 8, 1, 7])).drop 0).take 5).any (dfsOpt (specL 1 0) 4 6) = false := by
  decide +kernel

theorem c_0_1_8_1_7x1 :
    ((expand (specL 1 0) 5 (nodeAt (specL 1 0) [0, 1, 8, 1, 7])).drop 5).any (dfsOpt (specL 1 0) 4 6) = false := by
  decide +kernel

theorem n_0_1_8_1_7 :
    dfsOpt (specL 1 0) 5 5 (nodeAt (specL 1 0) [0, 1, 8, 1, 7]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 1, 7] 4
    (any_drop_split _ _ 0 5 c_0_1_8_1_7x0
      (c_0_1_8_1_7x1))

theorem c_0_1_8_5_18x0 :
    (((expand (specL 1 0) 5 (nodeAt (specL 1 0) [0, 1, 8, 5, 18])).drop 0).take 5).any (dfsOpt (specL 1 0) 4 6) = false := by
  decide +kernel

theorem c_0_1_8_5_18x1 :
    ((expand (specL 1 0) 5 (nodeAt (specL 1 0) [0, 1, 8, 5, 18])).drop 5).any (dfsOpt (specL 1 0) 4 6) = false := by
  decide +kernel

theorem n_0_1_8_5_18 :
    dfsOpt (specL 1 0) 5 5 (nodeAt (specL 1 0) [0, 1, 8, 5, 18]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 5, 18] 4
    (any_drop_split _ _ 0 5 c_0_1_8_5_18x0
      (c_0_1_8_5_18x1))

theorem c_0_1_8_0x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 0])).drop 0).take 9).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_0x1 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 0])).drop 9).take 8).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_0x2 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 0])).drop 17).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_8_0 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 1, 8, 0]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 0] 5
    (any_drop_split _ _ 0 9 c_0_1_8_0x0
      (any_drop_split _ _ 9 8 c_0_1_8_0x1
      (c_0_1_8_0x2)))

theorem c_0_1_8_1x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 1])).drop 0).take 4).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_1x1 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 1])).drop 4).take 3).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_1x3 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 1])).drop 8).take 7).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_1x4 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 1])).drop 15).take 3).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_1x5 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 1])).drop 18).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_8_1 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 1, 8, 1]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 1] 5
    (any_drop_split _ _ 0 4 c_0_1_8_1x0
      (any_drop_split _ _ 4 3 c_0_1_8_1x1
      (any_drop_split _ _ 7 1 (heavy_step (specL 1 0) [0, 1, 8, 1] 7 5 n_0_1_8_1_7)
      (any_drop_split _ _ 8 7 c_0_1_8_1x3
      (any_drop_split _ _ 15 3 c_0_1_8_1x4
      (c_0_1_8_1x5))))))

theorem c_0_1_8_3x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 3])).drop 0).take 7).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_3x1 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 3])).drop 7).take 6).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_3x2 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 3])).drop 13).take 7).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_3x3 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 3])).drop 20).take 4).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_3x4 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 3])).drop 24).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_8_3 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 1, 8, 3]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 3] 5
    (any_drop_split _ _ 0 7 c_0_1_8_3x0
      (any_drop_split _ _ 7 6 c_0_1_8_3x1
      (any_drop_split _ _ 13 7 c_0_1_8_3x2
      (any_drop_split _ _ 20 4 c_0_1_8_3x3
      (c_0_1_8_3x4)))))

theorem c_0_1_8_4x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 4])).drop 0).take 14).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_4x1 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 4])).drop 14).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_8_4 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 1, 8, 4]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 4] 5
    (any_drop_split _ _ 0 14 c_0_1_8_4x0
      (c_0_1_8_4x1))

theorem c_0_1_8_5x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 5])).drop 0).take 5).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_5x1 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 5])).drop 5).take 5).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_5x2 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 5])).drop 10).take 5).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_5x3 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 5])).drop 15).take 3).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_5x5 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 5])).drop 19).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_8_5 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 1, 8, 5]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 5] 5
    (any_drop_split _ _ 0 5 c_0_1_8_5x0
      (any_drop_split _ _ 5 5 c_0_1_8_5x1
      (any_drop_split _ _ 10 5 c_0_1_8_5x2
      (any_drop_split _ _ 15 3 c_0_1_8_5x3
      (any_drop_split _ _ 18 1 (heavy_step (specL 1 0) [0, 1, 8, 5] 18 5 n_0_1_8_5_18)
      (c_0_1_8_5x5))))))

theorem c_0_1_8_6x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 6])).drop 0).take 10).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_6x1 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 6])).drop 10).take 8).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_6x2 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 6])).drop 18).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_8_6 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 1, 8, 6]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 6] 5
    (any_drop_split _ _ 0 10 c_0_1_8_6x0
      (any_drop_split _ _ 10 8 c_0_1_8_6x1
      (c_0_1_8_6x2)))

theorem c_0_1_8_7x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 7])).drop 0).take 16).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_1_8_7x1 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 1, 8, 7])).drop 16).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_1_8_7 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 1, 8, 7]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8, 7] 5
    (any_drop_split _ _ 0 16 c_0_1_8_7x0
      (c_0_1_8_7x1))

theorem c_0_0_2x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 2])).drop 0).take 12).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 2])).drop 12).take 14).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 2])).drop 26).take 11).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 2])).drop 37).take 12).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 2])).drop 49).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 2]) = false :=
  node_of_kids (specL 1 0) [0, 0, 2] 6
    (any_drop_split _ _ 0 12 c_0_0_2x0
      (any_drop_split _ _ 12 14 c_0_0_2x1
      (any_drop_split _ _ 26 11 c_0_0_2x2
      (any_drop_split _ _ 37 12 c_0_0_2x3
      (c_0_0_2x4)))))

theorem c_0_1_1x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 1])).drop 0).take 24).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 1])).drop 24).take 17).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 1])).drop 41).take 15).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 1])).drop 56).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 1]) = false :=
  node_of_kids (specL 1 0) [0, 1, 1] 6
    (any_drop_split _ _ 0 24 c_0_1_1x0
      (any_drop_split _ _ 24 17 c_0_1_1x1
      (any_drop_split _ _ 41 15 c_0_1_1x2
      (c_0_1_1x3))))

theorem c_0_1_4x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 0).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 8).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 10).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 12).take 12).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 24).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 28).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 29).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 34).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 36).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x9 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 41).take 10).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x10 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 51).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x11 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 52).take 11).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x12 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 4])).drop 63).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 4]) = false :=
  node_of_kids (specL 1 0) [0, 1, 4] 6
    (any_drop_split _ _ 0 8 c_0_1_4x0
      (any_drop_split _ _ 8 2 c_0_1_4x1
      (any_drop_split _ _ 10 2 c_0_1_4x2
      (any_drop_split _ _ 12 12 c_0_1_4x3
      (any_drop_split _ _ 24 4 c_0_1_4x4
      (any_drop_split _ _ 28 1 c_0_1_4x5
      (any_drop_split _ _ 29 5 c_0_1_4x6
      (any_drop_split _ _ 34 2 c_0_1_4x7
      (any_drop_split _ _ 36 5 c_0_1_4x8
      (any_drop_split _ _ 41 10 c_0_1_4x9
      (any_drop_split _ _ 51 1 c_0_1_4x10
      (any_drop_split _ _ 52 11 c_0_1_4x11
      (c_0_1_4x12)))))))))))))

theorem c_0_1_8x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 8])).drop 2).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x8 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 8])).drop 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 8]) = false :=
  node_of_kids (specL 1 0) [0, 1, 8] 6
    (any_drop_split _ _ 0 1 (heavy_step (specL 1 0) [0, 1, 8] 0 6 n_0_1_8_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 1 0) [0, 1, 8] 1 6 n_0_1_8_1)
      (any_drop_split _ _ 2 1 c_0_1_8x2
      (any_drop_split _ _ 3 1 (heavy_step (specL 1 0) [0, 1, 8] 3 6 n_0_1_8_3)
      (any_drop_split _ _ 4 1 (heavy_step (specL 1 0) [0, 1, 8] 4 6 n_0_1_8_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 1 0) [0, 1, 8] 5 6 n_0_1_8_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 1 0) [0, 1, 8] 6 6 n_0_1_8_6)
      (any_drop_split _ _ 7 1 (heavy_step (specL 1 0) [0, 1, 8] 7 6 n_0_1_8_7)
      (c_0_1_8x8)))))))))

theorem c_0_2_1x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 1])).drop 0).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 1])).drop 13).take 15).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 1])).drop 28).take 18).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 1])).drop 46).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 1])).drop 54).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 2, 1]) = false :=
  node_of_kids (specL 1 0) [0, 2, 1] 6
    (any_drop_split _ _ 0 13 c_0_2_1x0
      (any_drop_split _ _ 13 15 c_0_2_1x1
      (any_drop_split _ _ 28 18 c_0_2_1x2
      (any_drop_split _ _ 46 8 c_0_2_1x3
      (c_0_2_1x4)))))

theorem c_0_3_2x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 2])).drop 0).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 2])).drop 7).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 2])).drop 12).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 2])).drop 16).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 2])).drop 21).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 3, 2]) = false :=
  node_of_kids (specL 1 0) [0, 3, 2] 6
    (any_drop_split _ _ 0 7 c_0_3_2x0
      (any_drop_split _ _ 7 5 c_0_3_2x1
      (any_drop_split _ _ 12 4 c_0_3_2x2
      (any_drop_split _ _ 16 5 c_0_3_2x3
      (c_0_3_2x4)))))

theorem c_0_3_3x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 0).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 4).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 10).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 18).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 24).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 28).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 34).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 39).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x8 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 3])).drop 44).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_3 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 3, 3]) = false :=
  node_of_kids (specL 1 0) [0, 3, 3] 6
    (any_drop_split _ _ 0 4 c_0_3_3x0
      (any_drop_split _ _ 4 6 c_0_3_3x1
      (any_drop_split _ _ 10 8 c_0_3_3x2
      (any_drop_split _ _ 18 6 c_0_3_3x3
      (any_drop_split _ _ 24 4 c_0_3_3x4
      (any_drop_split _ _ 28 6 c_0_3_3x5
      (any_drop_split _ _ 34 5 c_0_3_3x6
      (any_drop_split _ _ 39 5 c_0_3_3x7
      (c_0_3_3x8)))))))))

end Triple1None

end LineGram

end Conway99
