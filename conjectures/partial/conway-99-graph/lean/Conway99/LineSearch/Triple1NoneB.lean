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

theorem c_0_0_1_60x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 0, 1, 60])).drop 0).take 2).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_60x1 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 0, 1, 60])).drop 2).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_1_60 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 0, 1, 60]) = false :=
  node_of_kids (specL 1 0) [0, 0, 1, 60] 5
    (any_drop_split _ _ 0 2 c_0_0_1_60x0
      (c_0_0_1_60x1))

theorem c_0_0_8_26x0 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 0, 8, 26])).drop 0).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_8_26 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 0, 8, 26]) = false :=
  node_of_kids (specL 1 0) [0, 0, 8, 26] 5
    (c_0_0_8_26x0)

theorem c_0_0_0x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 0])).drop 0).take 19).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 0])).drop 19).take 19).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 0])).drop 38).take 14).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 0])).drop 52).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 0])).drop 65).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 0]) = false :=
  node_of_kids (specL 1 0) [0, 0, 0] 6
    (any_drop_split _ _ 0 19 c_0_0_0x0
      (any_drop_split _ _ 19 19 c_0_0_0x1
      (any_drop_split _ _ 38 14 c_0_0_0x2
      (any_drop_split _ _ 52 13 c_0_0_0x3
      (c_0_0_0x4)))))

theorem c_0_0_1x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 0).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 2).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 7).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 9).take 10).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 19).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 26).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 27).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 32).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 35).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x9 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 40).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x10 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 41).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x11 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 43).take 10).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x12 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 53).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x13 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 58).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x15 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 61).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x16 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 1])).drop 66).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 1]) = false :=
  node_of_kids (specL 1 0) [0, 0, 1] 6
    (any_drop_split _ _ 0 2 c_0_0_1x0
      (any_drop_split _ _ 2 5 c_0_0_1x1
      (any_drop_split _ _ 7 2 c_0_0_1x2
      (any_drop_split _ _ 9 10 c_0_0_1x3
      (any_drop_split _ _ 19 7 c_0_0_1x4
      (any_drop_split _ _ 26 1 c_0_0_1x5
      (any_drop_split _ _ 27 5 c_0_0_1x6
      (any_drop_split _ _ 32 3 c_0_0_1x7
      (any_drop_split _ _ 35 5 c_0_0_1x8
      (any_drop_split _ _ 40 1 c_0_0_1x9
      (any_drop_split _ _ 41 2 c_0_0_1x10
      (any_drop_split _ _ 43 10 c_0_0_1x11
      (any_drop_split _ _ 53 5 c_0_0_1x12
      (any_drop_split _ _ 58 2 c_0_0_1x13
      (any_drop_split _ _ 60 1 (heavy_step (specL 1 0) [0, 0, 1] 60 6 n_0_0_1_60)
      (any_drop_split _ _ 61 5 c_0_0_1x15
      (c_0_0_1x16)))))))))))))))))

theorem c_0_0_8x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 0).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 2).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 5).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 8).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 10).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 15).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 18).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 21).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 24).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x10 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 8])).drop 27).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 8]) = false :=
  node_of_kids (specL 1 0) [0, 0, 8] 6
    (any_drop_split _ _ 0 2 c_0_0_8x0
      (any_drop_split _ _ 2 3 c_0_0_8x1
      (any_drop_split _ _ 5 3 c_0_0_8x2
      (any_drop_split _ _ 8 2 c_0_0_8x3
      (any_drop_split _ _ 10 5 c_0_0_8x4
      (any_drop_split _ _ 15 3 c_0_0_8x5
      (any_drop_split _ _ 18 3 c_0_0_8x6
      (any_drop_split _ _ 21 3 c_0_0_8x7
      (any_drop_split _ _ 24 2 c_0_0_8x8
      (any_drop_split _ _ 26 1 (heavy_step (specL 1 0) [0, 0, 8] 26 6 n_0_0_8_26)
      (c_0_0_8x10)))))))))))

theorem c_0_1_2x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 0).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 1).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 2).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 6).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 7).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 9).take 9).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 18).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 23).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 26).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x9 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 27).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x10 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 29).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x11 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 32).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x12 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 33).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x13 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 35).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x14 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 42).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x15 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 2])).drop 44).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 2]) = false :=
  node_of_kids (specL 1 0) [0, 1, 2] 6
    (any_drop_split _ _ 0 1 c_0_1_2x0
      (any_drop_split _ _ 1 1 c_0_1_2x1
      (any_drop_split _ _ 2 4 c_0_1_2x2
      (any_drop_split _ _ 6 1 c_0_1_2x3
      (any_drop_split _ _ 7 2 c_0_1_2x4
      (any_drop_split _ _ 9 9 c_0_1_2x5
      (any_drop_split _ _ 18 5 c_0_1_2x6
      (any_drop_split _ _ 23 3 c_0_1_2x7
      (any_drop_split _ _ 26 1 c_0_1_2x8
      (any_drop_split _ _ 27 2 c_0_1_2x9
      (any_drop_split _ _ 29 3 c_0_1_2x10
      (any_drop_split _ _ 32 1 c_0_1_2x11
      (any_drop_split _ _ 33 2 c_0_1_2x12
      (any_drop_split _ _ 35 7 c_0_1_2x13
      (any_drop_split _ _ 42 2 c_0_1_2x14
      (c_0_1_2x15))))))))))))))))

theorem c_0_1_3x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 3])).drop 0).take 21).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 3])).drop 21).take 18).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 3])).drop 39).take 16).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x3 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 3])).drop 55).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 3]) = false :=
  node_of_kids (specL 1 0) [0, 1, 3] 6
    (any_drop_split _ _ 0 21 c_0_1_3x0
      (any_drop_split _ _ 21 18 c_0_1_3x1
      (any_drop_split _ _ 39 16 c_0_1_3x2
      (c_0_1_3x3))))

theorem c_0_1_5x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 5])).drop 0).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 5])).drop 13).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 5])).drop 26).take 11).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 5])).drop 37).take 11).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 5])).drop 48).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 5]) = false :=
  node_of_kids (specL 1 0) [0, 1, 5] 6
    (any_drop_split _ _ 0 13 c_0_1_5x0
      (any_drop_split _ _ 13 13 c_0_1_5x1
      (any_drop_split _ _ 26 11 c_0_1_5x2
      (any_drop_split _ _ 37 11 c_0_1_5x3
      (c_0_1_5x4)))))

theorem c_0_2_0x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 0])).drop 0).take 17).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 0])).drop 17).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 0])).drop 30).take 17).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 0])).drop 47).take 14).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 0])).drop 61).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 2, 0]) = false :=
  node_of_kids (specL 1 0) [0, 2, 0] 6
    (any_drop_split _ _ 0 17 c_0_2_0x0
      (any_drop_split _ _ 17 13 c_0_2_0x1
      (any_drop_split _ _ 30 17 c_0_2_0x2
      (any_drop_split _ _ 47 14 c_0_2_0x3
      (c_0_2_0x4)))))

theorem c_0_2_7x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 7])).drop 0).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 7])).drop 4).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 7])).drop 8).take 9).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 7])).drop 17).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 7])).drop 19).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 7])).drop 24).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x6 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 7])).drop 30).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 2, 7]) = false :=
  node_of_kids (specL 1 0) [0, 2, 7] 6
    (any_drop_split _ _ 0 4 c_0_2_7x0
      (any_drop_split _ _ 4 4 c_0_2_7x1
      (any_drop_split _ _ 8 9 c_0_2_7x2
      (any_drop_split _ _ 17 2 c_0_2_7x3
      (any_drop_split _ _ 19 5 c_0_2_7x4
      (any_drop_split _ _ 24 6 c_0_2_7x5
      (c_0_2_7x6)))))))

end Triple1None

end LineGram

end Conway99
