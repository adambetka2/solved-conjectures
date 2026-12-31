module

public import Conway99.LineSearch.Triple1Third

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1All

open GramSearch

theorem c_0_0_0x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 0).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 7).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 11).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 15).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 24).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 31).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 37).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 45).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 49).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 56).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 71).take 18).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x11 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 0])).drop 89).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 0]) = false :=
  node_of_kids (specL 1 7) [0, 0, 0] 6
    (any_drop_split _ _ 0 7 c_0_0_0x0
      (any_drop_split _ _ 7 4 c_0_0_0x1
      (any_drop_split _ _ 11 4 c_0_0_0x2
      (any_drop_split _ _ 15 9 c_0_0_0x3
      (any_drop_split _ _ 24 7 c_0_0_0x4
      (any_drop_split _ _ 31 6 c_0_0_0x5
      (any_drop_split _ _ 37 8 c_0_0_0x6
      (any_drop_split _ _ 45 4 c_0_0_0x7
      (any_drop_split _ _ 49 7 c_0_0_0x8
      (any_drop_split _ _ 56 15 c_0_0_0x9
      (any_drop_split _ _ 71 18 c_0_0_0x10
      (c_0_0_0x11))))))))))))

theorem c_0_0_11x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 11])).drop 0).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 11])).drop 7).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 11])).drop 16).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 11])).drop 25).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x4 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 11])).drop 37).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 11]) = false :=
  node_of_kids (specL 1 7) [0, 0, 11] 6
    (any_drop_split _ _ 0 7 c_0_0_11x0
      (any_drop_split _ _ 7 9 c_0_0_11x1
      (any_drop_split _ _ 16 9 c_0_0_11x2
      (any_drop_split _ _ 25 12 c_0_0_11x3
      (c_0_0_11x4)))))

theorem c_0_0_4x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 0).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 2).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 5).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 12).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 15).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 29).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 37).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 43).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 45).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 48).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 52).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 54).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x12 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 57).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x13 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 69).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x14 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 74).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x15 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 4])).drop 84).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 4]) = false :=
  node_of_kids (specL 1 7) [0, 0, 4] 6
    (any_drop_split _ _ 0 2 c_0_0_4x0
      (any_drop_split _ _ 2 3 c_0_0_4x1
      (any_drop_split _ _ 5 7 c_0_0_4x2
      (any_drop_split _ _ 12 3 c_0_0_4x3
      (any_drop_split _ _ 15 14 c_0_0_4x4
      (any_drop_split _ _ 29 8 c_0_0_4x5
      (any_drop_split _ _ 37 6 c_0_0_4x6
      (any_drop_split _ _ 43 2 c_0_0_4x7
      (any_drop_split _ _ 45 3 c_0_0_4x8
      (any_drop_split _ _ 48 4 c_0_0_4x9
      (any_drop_split _ _ 52 2 c_0_0_4x10
      (any_drop_split _ _ 54 3 c_0_0_4x11
      (any_drop_split _ _ 57 12 c_0_0_4x12
      (any_drop_split _ _ 69 5 c_0_0_4x13
      (any_drop_split _ _ 74 10 c_0_0_4x14
      (c_0_0_4x15))))))))))))))))

theorem c_0_0_8x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 8])).drop 0).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 8])).drop 22).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 8])).drop 42).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 8])).drop 64).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 8]) = false :=
  node_of_kids (specL 1 7) [0, 0, 8] 6
    (any_drop_split _ _ 0 22 c_0_0_8x0
      (any_drop_split _ _ 22 20 c_0_0_8x1
      (any_drop_split _ _ 42 22 c_0_0_8x2
      (c_0_0_8x3))))

theorem c_0_1_12x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 12])).drop 0).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 12])).drop 20).take 17).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 12])).drop 37).take 19).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 12])).drop 56).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 12]) = false :=
  node_of_kids (specL 1 7) [0, 1, 12] 6
    (any_drop_split _ _ 0 20 c_0_1_12x0
      (any_drop_split _ _ 20 17 c_0_1_12x1
      (any_drop_split _ _ 37 19 c_0_1_12x2
      (c_0_1_12x3))))

theorem c_0_1_5x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 0).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 10).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 16).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 31).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 42).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 47).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 56).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 66).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x8 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 5])).drop 78).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 5]) = false :=
  node_of_kids (specL 1 7) [0, 1, 5] 6
    (any_drop_split _ _ 0 10 c_0_1_5x0
      (any_drop_split _ _ 10 6 c_0_1_5x1
      (any_drop_split _ _ 16 15 c_0_1_5x2
      (any_drop_split _ _ 31 11 c_0_1_5x3
      (any_drop_split _ _ 42 5 c_0_1_5x4
      (any_drop_split _ _ 47 9 c_0_1_5x5
      (any_drop_split _ _ 56 10 c_0_1_5x6
      (any_drop_split _ _ 66 12 c_0_1_5x7
      (c_0_1_5x8)))))))))

theorem c_0_1_7x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 0).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 6).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 8).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 9).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 14).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 17).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 19).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 22).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 27).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 28).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 30).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 34).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x12 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 7])).drop 45).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 7]) = false :=
  node_of_kids (specL 1 7) [0, 1, 7] 6
    (any_drop_split _ _ 0 6 c_0_1_7x0
      (any_drop_split _ _ 6 2 c_0_1_7x1
      (any_drop_split _ _ 8 1 c_0_1_7x2
      (any_drop_split _ _ 9 5 c_0_1_7x3
      (any_drop_split _ _ 14 3 c_0_1_7x4
      (any_drop_split _ _ 17 2 c_0_1_7x5
      (any_drop_split _ _ 19 3 c_0_1_7x6
      (any_drop_split _ _ 22 5 c_0_1_7x7
      (any_drop_split _ _ 27 1 c_0_1_7x8
      (any_drop_split _ _ 28 2 c_0_1_7x9
      (any_drop_split _ _ 30 4 c_0_1_7x10
      (any_drop_split _ _ 34 11 c_0_1_7x11
      (c_0_1_7x12)))))))))))))

theorem c_0_2_10x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 10])).drop 0).take 17).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 10])).drop 17).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x2 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 10])).drop 32).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 10]) = false :=
  node_of_kids (specL 1 7) [0, 2, 10] 6
    (any_drop_split _ _ 0 17 c_0_2_10x0
      (any_drop_split _ _ 17 15 c_0_2_10x1
      (c_0_2_10x2)))

theorem c_0_2_11x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 11])).drop 0).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 11])).drop 9).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 11])).drop 21).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 11])).drop 32).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x4 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 11])).drop 39).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 11]) = false :=
  node_of_kids (specL 1 7) [0, 2, 11] 6
    (any_drop_split _ _ 0 9 c_0_2_11x0
      (any_drop_split _ _ 9 12 c_0_2_11x1
      (any_drop_split _ _ 21 11 c_0_2_11x2
      (any_drop_split _ _ 32 7 c_0_2_11x3
      (c_0_2_11x4)))))

theorem c_0_2_2x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 2])).drop 0).take 19).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 2])).drop 19).take 21).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 2])).drop 40).take 21).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 2])).drop 61).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 2]) = false :=
  node_of_kids (specL 1 7) [0, 2, 2] 6
    (any_drop_split _ _ 0 19 c_0_2_2x0
      (any_drop_split _ _ 19 21 c_0_2_2x1
      (any_drop_split _ _ 40 21 c_0_2_2x2
      (c_0_2_2x3))))

theorem c_0_2_4x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 4])).drop 0).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 4])).drop 12).take 17).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 4])).drop 29).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 4])).drop 44).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 4])).drop 54).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 4])).drop 64).take 16).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x6 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 4])).drop 80).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_4 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 4]) = false :=
  node_of_kids (specL 1 7) [0, 2, 4] 6
    (any_drop_split _ _ 0 12 c_0_2_4x0
      (any_drop_split _ _ 12 17 c_0_2_4x1
      (any_drop_split _ _ 29 15 c_0_2_4x2
      (any_drop_split _ _ 44 10 c_0_2_4x3
      (any_drop_split _ _ 54 10 c_0_2_4x4
      (any_drop_split _ _ 64 16 c_0_2_4x5
      (c_0_2_4x6)))))))

theorem c_0_2_5x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 5])).drop 0).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 5])).drop 20).take 21).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 5])).drop 41).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 5])).drop 63).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 5]) = false :=
  node_of_kids (specL 1 7) [0, 2, 5] 6
    (any_drop_split _ _ 0 20 c_0_2_5x0
      (any_drop_split _ _ 20 21 c_0_2_5x1
      (any_drop_split _ _ 41 22 c_0_2_5x2
      (c_0_2_5x3))))

theorem c_0_2_7x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 7])).drop 0).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 7])).drop 8).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 7])).drop 22).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 7])).drop 31).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 7]) = false :=
  node_of_kids (specL 1 7) [0, 2, 7] 6
    (any_drop_split _ _ 0 8 c_0_2_7x0
      (any_drop_split _ _ 8 14 c_0_2_7x1
      (any_drop_split _ _ 22 9 c_0_2_7x2
      (c_0_2_7x3))))

end Triple1All

end LineGram

end Conway99
