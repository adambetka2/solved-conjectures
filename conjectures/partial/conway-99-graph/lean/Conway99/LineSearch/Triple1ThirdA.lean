module

public import Conway99.LineSearch.Triple1Second

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1Third

open GramSearch

theorem c_0_0_0x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 0])).drop 0).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 0])).drop 11).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 0])).drop 24).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 0])).drop 34).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 0])).drop 49).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 0])).drop 64).take 16).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x6 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 0])).drop 80).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 0]) = false :=
  node_of_kids (specL 1 4) [0, 0, 0] 6
    (any_drop_split _ _ 0 11 c_0_0_0x0
      (any_drop_split _ _ 11 13 c_0_0_0x1
      (any_drop_split _ _ 24 10 c_0_0_0x2
      (any_drop_split _ _ 34 15 c_0_0_0x3
      (any_drop_split _ _ 49 15 c_0_0_0x4
      (any_drop_split _ _ 64 16 c_0_0_0x5
      (c_0_0_0x6)))))))

theorem c_0_0_10x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 10])).drop 0).take 19).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 10])).drop 19).take 21).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 10])).drop 40).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 10])).drop 62).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 10]) = false :=
  node_of_kids (specL 1 4) [0, 0, 10] 6
    (any_drop_split _ _ 0 19 c_0_0_10x0
      (any_drop_split _ _ 19 21 c_0_0_10x1
      (any_drop_split _ _ 40 22 c_0_0_10x2
      (c_0_0_10x3))))

theorem c_0_0_12x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 12])).drop 0).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 12])).drop 4).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 12])).drop 14).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 12])).drop 22).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 12])).drop 31).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 12])).drop 39).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 12])).drop 42).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 12])).drop 54).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 12]) = false :=
  node_of_kids (specL 1 4) [0, 0, 12] 6
    (any_drop_split _ _ 0 4 c_0_0_12x0
      (any_drop_split _ _ 4 10 c_0_0_12x1
      (any_drop_split _ _ 14 8 c_0_0_12x2
      (any_drop_split _ _ 22 9 c_0_0_12x3
      (any_drop_split _ _ 31 8 c_0_0_12x4
      (any_drop_split _ _ 39 3 c_0_0_12x5
      (any_drop_split _ _ 42 12 c_0_0_12x6
      (c_0_0_12x7))))))))

theorem c_0_0_2x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 2])).drop 0).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 2])).drop 22).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 2])).drop 44).take 21).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 2])).drop 65).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 2]) = false :=
  node_of_kids (specL 1 4) [0, 0, 2] 6
    (any_drop_split _ _ 0 22 c_0_0_2x0
      (any_drop_split _ _ 22 22 c_0_0_2x1
      (any_drop_split _ _ 44 21 c_0_0_2x2
      (c_0_0_2x3))))

theorem c_0_0_3x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 3])).drop 0).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 3])).drop 4).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 3])).drop 13).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 3])).drop 19).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 3])).drop 27).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 3])).drop 34).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 3])).drop 37).take 19).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 3])).drop 56).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 3]) = false :=
  node_of_kids (specL 1 4) [0, 0, 3] 6
    (any_drop_split _ _ 0 4 c_0_0_3x0
      (any_drop_split _ _ 4 9 c_0_0_3x1
      (any_drop_split _ _ 13 6 c_0_0_3x2
      (any_drop_split _ _ 19 8 c_0_0_3x3
      (any_drop_split _ _ 27 7 c_0_0_3x4
      (any_drop_split _ _ 34 3 c_0_0_3x5
      (any_drop_split _ _ 37 19 c_0_0_3x6
      (c_0_0_3x7))))))))

theorem c_0_1_11x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 11])).drop 0).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 11])).drop 9).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 11])).drop 22).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 11])).drop 34).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 11]) = false :=
  node_of_kids (specL 1 4) [0, 1, 11] 6
    (any_drop_split _ _ 0 9 c_0_1_11x0
      (any_drop_split _ _ 9 13 c_0_1_11x1
      (any_drop_split _ _ 22 12 c_0_1_11x2
      (c_0_1_11x3))))

theorem c_0_1_2x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 2])).drop 0).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 2])).drop 10).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 2])).drop 17).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 2])).drop 32).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 2])).drop 40).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 2])).drop 50).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 2])).drop 63).take 16).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 2])).drop 79).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 2]) = false :=
  node_of_kids (specL 1 4) [0, 1, 2] 6
    (any_drop_split _ _ 0 10 c_0_1_2x0
      (any_drop_split _ _ 10 7 c_0_1_2x1
      (any_drop_split _ _ 17 15 c_0_1_2x2
      (any_drop_split _ _ 32 8 c_0_1_2x3
      (any_drop_split _ _ 40 10 c_0_1_2x4
      (any_drop_split _ _ 50 13 c_0_1_2x5
      (any_drop_split _ _ 63 16 c_0_1_2x6
      (c_0_1_2x7))))))))

theorem c_0_1_3x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 3])).drop 0).take 18).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 3])).drop 18).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 3])).drop 33).take 18).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 3])).drop 51).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 3]) = false :=
  node_of_kids (specL 1 4) [0, 1, 3] 6
    (any_drop_split _ _ 0 18 c_0_1_3x0
      (any_drop_split _ _ 18 15 c_0_1_3x1
      (any_drop_split _ _ 33 18 c_0_1_3x2
      (c_0_1_3x3))))

theorem c_0_1_5x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 0).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 7).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 11).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 14).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 25).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 35).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 41).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x7 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 45).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x8 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 48).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x9 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 54).take 2).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x10 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 56).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x11 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 59).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x12 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 69).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x13 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 73).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x14 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 5])).drop 83).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 5]) = false :=
  node_of_kids (specL 1 4) [0, 1, 5] 6
    (any_drop_split _ _ 0 7 c_0_1_5x0
      (any_drop_split _ _ 7 4 c_0_1_5x1
      (any_drop_split _ _ 11 3 c_0_1_5x2
      (any_drop_split _ _ 14 11 c_0_1_5x3
      (any_drop_split _ _ 25 10 c_0_1_5x4
      (any_drop_split _ _ 35 6 c_0_1_5x5
      (any_drop_split _ _ 41 4 c_0_1_5x6
      (any_drop_split _ _ 45 3 c_0_1_5x7
      (any_drop_split _ _ 48 6 c_0_1_5x8
      (any_drop_split _ _ 54 2 c_0_1_5x9
      (any_drop_split _ _ 56 3 c_0_1_5x10
      (any_drop_split _ _ 59 10 c_0_1_5x11
      (any_drop_split _ _ 69 4 c_0_1_5x12
      (any_drop_split _ _ 73 10 c_0_1_5x13
      (c_0_1_5x14)))))))))))))))

theorem c_0_1_7x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 7])).drop 0).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 7])).drop 8).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 7])).drop 12).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 7])).drop 19).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 7])).drop 26).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 7])).drop 30).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x6 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 7])).drop 40).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 7]) = false :=
  node_of_kids (specL 1 4) [0, 1, 7] 6
    (any_drop_split _ _ 0 8 c_0_1_7x0
      (any_drop_split _ _ 8 4 c_0_1_7x1
      (any_drop_split _ _ 12 7 c_0_1_7x2
      (any_drop_split _ _ 19 7 c_0_1_7x3
      (any_drop_split _ _ 26 4 c_0_1_7x4
      (any_drop_split _ _ 30 10 c_0_1_7x5
      (c_0_1_7x6)))))))

theorem c_0_1_9x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 9])).drop 0).take 20).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 9])).drop 20).take 21).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 9])).drop 41).take 21).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 9])).drop 62).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 9]) = false :=
  node_of_kids (specL 1 4) [0, 1, 9] 6
    (any_drop_split _ _ 0 20 c_0_1_9x0
      (any_drop_split _ _ 20 21 c_0_1_9x1
      (any_drop_split _ _ 41 21 c_0_1_9x2
      (c_0_1_9x3))))

theorem c_0_2_3x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 3])).drop 0).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 3])).drop 9).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 3])).drop 20).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 3])).drop 29).take 16).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x4 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 3])).drop 45).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 3]) = false :=
  node_of_kids (specL 1 4) [0, 2, 3] 6
    (any_drop_split _ _ 0 9 c_0_2_3x0
      (any_drop_split _ _ 9 11 c_0_2_3x1
      (any_drop_split _ _ 20 9 c_0_2_3x2
      (any_drop_split _ _ 29 16 c_0_2_3x3
      (c_0_2_3x4)))))

theorem c_0_3_5x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 5])).drop 0).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 5])).drop 15).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x2 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 5])).drop 25).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 3, 5]) = false :=
  node_of_kids (specL 1 4) [0, 3, 5] 6
    (any_drop_split _ _ 0 15 c_0_3_5x0
      (any_drop_split _ _ 15 10 c_0_3_5x1
      (c_0_3_5x2)))

end Triple1Third

end LineGram

end Conway99
