module

public import Conway99.LineSearch.Triple1ThirdA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1Third

open GramSearch

theorem c_0_0_4x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 0).take 2).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 2).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 7).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 12).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 18).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 29).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 37).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x7 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 43).take 2).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x8 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 45).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x9 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 50).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x10 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 53).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x11 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 58).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x12 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 67).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x13 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 75).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x14 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 4])).drop 78).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 4]) = false :=
  node_of_kids (specL 1 4) [0, 0, 4] 6
    (any_drop_split _ _ 0 2 c_0_0_4x0
      (any_drop_split _ _ 2 5 c_0_0_4x1
      (any_drop_split _ _ 7 5 c_0_0_4x2
      (any_drop_split _ _ 12 6 c_0_0_4x3
      (any_drop_split _ _ 18 11 c_0_0_4x4
      (any_drop_split _ _ 29 8 c_0_0_4x5
      (any_drop_split _ _ 37 6 c_0_0_4x6
      (any_drop_split _ _ 43 2 c_0_0_4x7
      (any_drop_split _ _ 45 5 c_0_0_4x8
      (any_drop_split _ _ 50 3 c_0_0_4x9
      (any_drop_split _ _ 53 5 c_0_0_4x10
      (any_drop_split _ _ 58 9 c_0_0_4x11
      (any_drop_split _ _ 67 8 c_0_0_4x12
      (any_drop_split _ _ 75 3 c_0_0_4x13
      (c_0_0_4x14)))))))))))))))

theorem c_0_0_6x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 6])).drop 0).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 6])).drop 7).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 6])).drop 21).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 6])).drop 34).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 6])).drop 43).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 6])).drop 50).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 6])).drop 63).take 16).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 6])).drop 79).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 6]) = false :=
  node_of_kids (specL 1 4) [0, 0, 6] 6
    (any_drop_split _ _ 0 7 c_0_0_6x0
      (any_drop_split _ _ 7 14 c_0_0_6x1
      (any_drop_split _ _ 21 13 c_0_0_6x2
      (any_drop_split _ _ 34 9 c_0_0_6x3
      (any_drop_split _ _ 43 7 c_0_0_6x4
      (any_drop_split _ _ 50 13 c_0_0_6x5
      (any_drop_split _ _ 63 16 c_0_0_6x6
      (c_0_0_6x7))))))))

theorem c_0_0_8x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 8])).drop 0).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 8])).drop 22).take 20).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 8])).drop 42).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 8])).drop 64).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 8]) = false :=
  node_of_kids (specL 1 4) [0, 0, 8] 6
    (any_drop_split _ _ 0 22 c_0_0_8x0
      (any_drop_split _ _ 22 20 c_0_0_8x1
      (any_drop_split _ _ 42 22 c_0_0_8x2
      (c_0_0_8x3))))

theorem c_0_1_1x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 0).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 10).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 22).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 34).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 45).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 55).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 61).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x7 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 73).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x8 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 1])).drop 84).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 1]) = false :=
  node_of_kids (specL 1 4) [0, 1, 1] 6
    (any_drop_split _ _ 0 10 c_0_1_1x0
      (any_drop_split _ _ 10 12 c_0_1_1x1
      (any_drop_split _ _ 22 12 c_0_1_1x2
      (any_drop_split _ _ 34 11 c_0_1_1x3
      (any_drop_split _ _ 45 10 c_0_1_1x4
      (any_drop_split _ _ 55 6 c_0_1_1x5
      (any_drop_split _ _ 61 12 c_0_1_1x6
      (any_drop_split _ _ 73 11 c_0_1_1x7
      (c_0_1_1x8)))))))))

theorem c_0_1_10x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 10])).drop 0).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 10])).drop 9).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 10])).drop 13).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 10])).drop 27).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 10])).drop 34).take 2).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 10])).drop 36).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 10])).drop 48).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 10])).drop 56).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 10]) = false :=
  node_of_kids (specL 1 4) [0, 1, 10] 6
    (any_drop_split _ _ 0 9 c_0_1_10x0
      (any_drop_split _ _ 9 4 c_0_1_10x1
      (any_drop_split _ _ 13 14 c_0_1_10x2
      (any_drop_split _ _ 27 7 c_0_1_10x3
      (any_drop_split _ _ 34 2 c_0_1_10x4
      (any_drop_split _ _ 36 12 c_0_1_10x5
      (any_drop_split _ _ 48 8 c_0_1_10x6
      (c_0_1_10x7))))))))

theorem c_0_1_13x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 13])).drop 0).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 13])).drop 8).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 13])).drop 12).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 13])).drop 23).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 13])).drop 27).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 13])).drop 37).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x6 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 13])).drop 41).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_13 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 13]) = false :=
  node_of_kids (specL 1 4) [0, 1, 13] 6
    (any_drop_split _ _ 0 8 c_0_1_13x0
      (any_drop_split _ _ 8 4 c_0_1_13x1
      (any_drop_split _ _ 12 11 c_0_1_13x2
      (any_drop_split _ _ 23 4 c_0_1_13x3
      (any_drop_split _ _ 27 10 c_0_1_13x4
      (any_drop_split _ _ 37 4 c_0_1_13x5
      (c_0_1_13x6)))))))

theorem c_0_1_8x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 8])).drop 0).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 8])).drop 12).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 8])).drop 23).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 8])).drop 35).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 8])).drop 45).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 8])).drop 54).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 8])).drop 66).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 8])).drop 79).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 8]) = false :=
  node_of_kids (specL 1 4) [0, 1, 8] 6
    (any_drop_split _ _ 0 12 c_0_1_8x0
      (any_drop_split _ _ 12 11 c_0_1_8x1
      (any_drop_split _ _ 23 12 c_0_1_8x2
      (any_drop_split _ _ 35 10 c_0_1_8x3
      (any_drop_split _ _ 45 9 c_0_1_8x4
      (any_drop_split _ _ 54 12 c_0_1_8x5
      (any_drop_split _ _ 66 13 c_0_1_8x6
      (c_0_1_8x7))))))))

theorem c_0_2_11x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 11])).drop 0).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 11])).drop 9).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 11])).drop 24).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 11])).drop 36).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 11]) = false :=
  node_of_kids (specL 1 4) [0, 2, 11] 6
    (any_drop_split _ _ 0 9 c_0_2_11x0
      (any_drop_split _ _ 9 15 c_0_2_11x1
      (any_drop_split _ _ 24 12 c_0_2_11x2
      (c_0_2_11x3))))

theorem c_0_2_5x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 5])).drop 0).take 20).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 5])).drop 20).take 21).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 5])).drop 41).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 5])).drop 63).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 5]) = false :=
  node_of_kids (specL 1 4) [0, 2, 5] 6
    (any_drop_split _ _ 0 20 c_0_2_5x0
      (any_drop_split _ _ 20 21 c_0_2_5x1
      (any_drop_split _ _ 41 22 c_0_2_5x2
      (c_0_2_5x3))))

theorem c_0_2_7x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 7])).drop 0).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 7])).drop 9).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 7])).drop 23).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 7])).drop 35).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 7]) = false :=
  node_of_kids (specL 1 4) [0, 2, 7] 6
    (any_drop_split _ _ 0 9 c_0_2_7x0
      (any_drop_split _ _ 9 14 c_0_2_7x1
      (any_drop_split _ _ 23 12 c_0_2_7x2
      (c_0_2_7x3))))

theorem c_0_2_8x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 8])).drop 0).take 20).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 8])).drop 20).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 8])).drop 42).take 21).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 8])).drop 63).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 8]) = false :=
  node_of_kids (specL 1 4) [0, 2, 8] 6
    (any_drop_split _ _ 0 20 c_0_2_8x0
      (any_drop_split _ _ 20 22 c_0_2_8x1
      (any_drop_split _ _ 42 21 c_0_2_8x2
      (c_0_2_8x3))))

theorem c_0_3_1x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 1])).drop 0).take 19).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 1])).drop 19).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 1])).drop 34).take 17).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 1])).drop 51).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 3, 1]) = false :=
  node_of_kids (specL 1 4) [0, 3, 1] 6
    (any_drop_split _ _ 0 19 c_0_3_1x0
      (any_drop_split _ _ 19 15 c_0_3_1x1
      (any_drop_split _ _ 34 17 c_0_3_1x2
      (c_0_3_1x3))))

end Triple1Third

end LineGram

end Conway99
