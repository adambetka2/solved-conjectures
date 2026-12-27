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

theorem c_0_0_1x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 0).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 2).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 5).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 10).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 12).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 14).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 28).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 35).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 42).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 44).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 47).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 52).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x12 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 54).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x13 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 57).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x14 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 69).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x15 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 75).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x16 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 1])).drop 84).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 1]) = false :=
  node_of_kids (specL 1 7) [0, 0, 1] 6
    (any_drop_split _ _ 0 2 c_0_0_1x0
      (any_drop_split _ _ 2 3 c_0_0_1x1
      (any_drop_split _ _ 5 5 c_0_0_1x2
      (any_drop_split _ _ 10 2 c_0_0_1x3
      (any_drop_split _ _ 12 2 c_0_0_1x4
      (any_drop_split _ _ 14 14 c_0_0_1x5
      (any_drop_split _ _ 28 7 c_0_0_1x6
      (any_drop_split _ _ 35 7 c_0_0_1x7
      (any_drop_split _ _ 42 2 c_0_0_1x8
      (any_drop_split _ _ 44 3 c_0_0_1x9
      (any_drop_split _ _ 47 5 c_0_0_1x10
      (any_drop_split _ _ 52 2 c_0_0_1x11
      (any_drop_split _ _ 54 3 c_0_0_1x12
      (any_drop_split _ _ 57 12 c_0_0_1x13
      (any_drop_split _ _ 69 6 c_0_0_1x14
      (any_drop_split _ _ 75 9 c_0_0_1x15
      (c_0_0_1x16)))))))))))))))))

theorem c_0_0_10x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 10])).drop 0).take 19).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 10])).drop 19).take 21).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 10])).drop 40).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 10])).drop 62).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 10]) = false :=
  node_of_kids (specL 1 7) [0, 0, 10] 6
    (any_drop_split _ _ 0 19 c_0_0_10x0
      (any_drop_split _ _ 19 21 c_0_0_10x1
      (any_drop_split _ _ 40 22 c_0_0_10x2
      (c_0_0_10x3))))

theorem c_0_0_2x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 2])).drop 0).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 2])).drop 22).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 2])).drop 44).take 21).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 2])).drop 65).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 2]) = false :=
  node_of_kids (specL 1 7) [0, 0, 2] 6
    (any_drop_split _ _ 0 22 c_0_0_2x0
      (any_drop_split _ _ 22 22 c_0_0_2x1
      (any_drop_split _ _ 44 21 c_0_0_2x2
      (c_0_0_2x3))))

theorem c_0_0_9x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 9])).drop 0).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 9])).drop 10).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 9])).drop 25).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 9])).drop 40).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 9])).drop 53).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x5 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 9])).drop 67).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_9 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 9]) = false :=
  node_of_kids (specL 1 7) [0, 0, 9] 6
    (any_drop_split _ _ 0 10 c_0_0_9x0
      (any_drop_split _ _ 10 15 c_0_0_9x1
      (any_drop_split _ _ 25 15 c_0_0_9x2
      (any_drop_split _ _ 40 13 c_0_0_9x3
      (any_drop_split _ _ 53 14 c_0_0_9x4
      (c_0_0_9x5))))))

theorem c_0_1_13x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 0).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 5).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 9).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 10).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 20).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 23).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 25).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 27).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 36).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 37).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 40).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 42).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x12 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 13])).drop 53).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_13 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 13]) = false :=
  node_of_kids (specL 1 7) [0, 1, 13] 6
    (any_drop_split _ _ 0 5 c_0_1_13x0
      (any_drop_split _ _ 5 4 c_0_1_13x1
      (any_drop_split _ _ 9 1 c_0_1_13x2
      (any_drop_split _ _ 10 10 c_0_1_13x3
      (any_drop_split _ _ 20 3 c_0_1_13x4
      (any_drop_split _ _ 23 2 c_0_1_13x5
      (any_drop_split _ _ 25 2 c_0_1_13x6
      (any_drop_split _ _ 27 9 c_0_1_13x7
      (any_drop_split _ _ 36 1 c_0_1_13x8
      (any_drop_split _ _ 37 3 c_0_1_13x9
      (any_drop_split _ _ 40 2 c_0_1_13x10
      (any_drop_split _ _ 42 11 c_0_1_13x11
      (c_0_1_13x12)))))))))))))

theorem c_0_1_14x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 14])).drop 0).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 14])).drop 14).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 14])).drop 22).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 14])).drop 32).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_14 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 14]) = false :=
  node_of_kids (specL 1 7) [0, 1, 14] 6
    (any_drop_split _ _ 0 14 c_0_1_14x0
      (any_drop_split _ _ 14 8 c_0_1_14x1
      (any_drop_split _ _ 22 10 c_0_1_14x2
      (c_0_1_14x3))))

theorem c_0_1_3x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 3])).drop 0).take 18).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 3])).drop 18).take 16).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 3])).drop 34).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 3])).drop 54).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 3]) = false :=
  node_of_kids (specL 1 7) [0, 1, 3] 6
    (any_drop_split _ _ 0 18 c_0_1_3x0
      (any_drop_split _ _ 18 16 c_0_1_3x1
      (any_drop_split _ _ 34 20 c_0_1_3x2
      (c_0_1_3x3))))

theorem c_0_1_4x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 0).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 5).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 12).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 24).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 31).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 36).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 47).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 51).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 55).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 59).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 70).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 76).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x12 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 4])).drop 79).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 4]) = false :=
  node_of_kids (specL 1 7) [0, 1, 4] 6
    (any_drop_split _ _ 0 5 c_0_1_4x0
      (any_drop_split _ _ 5 7 c_0_1_4x1
      (any_drop_split _ _ 12 12 c_0_1_4x2
      (any_drop_split _ _ 24 7 c_0_1_4x3
      (any_drop_split _ _ 31 5 c_0_1_4x4
      (any_drop_split _ _ 36 11 c_0_1_4x5
      (any_drop_split _ _ 47 4 c_0_1_4x6
      (any_drop_split _ _ 51 4 c_0_1_4x7
      (any_drop_split _ _ 55 4 c_0_1_4x8
      (any_drop_split _ _ 59 11 c_0_1_4x9
      (any_drop_split _ _ 70 6 c_0_1_4x10
      (any_drop_split _ _ 76 3 c_0_1_4x11
      (c_0_1_4x12)))))))))))))

theorem c_0_1_8x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 8])).drop 0).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 8])).drop 13).take 17).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 8])).drop 30).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 8])).drop 44).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 8])).drop 54).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x5 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 8])).drop 67).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 8]) = false :=
  node_of_kids (specL 1 7) [0, 1, 8] 6
    (any_drop_split _ _ 0 13 c_0_1_8x0
      (any_drop_split _ _ 13 17 c_0_1_8x1
      (any_drop_split _ _ 30 14 c_0_1_8x2
      (any_drop_split _ _ 44 10 c_0_1_8x3
      (any_drop_split _ _ 54 13 c_0_1_8x4
      (c_0_1_8x5))))))

theorem c_0_1_9x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 9])).drop 0).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 9])).drop 20).take 21).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 9])).drop 41).take 21).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 9])).drop 62).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 9]) = false :=
  node_of_kids (specL 1 7) [0, 1, 9] 6
    (any_drop_split _ _ 0 20 c_0_1_9x0
      (any_drop_split _ _ 20 21 c_0_1_9x1
      (any_drop_split _ _ 41 21 c_0_1_9x2
      (c_0_1_9x3))))

theorem c_0_2_3x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 3])).drop 0).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 3])).drop 8).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 3])).drop 17).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 3])).drop 26).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x4 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 3])).drop 38).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 3]) = false :=
  node_of_kids (specL 1 7) [0, 2, 3] 6
    (any_drop_split _ _ 0 8 c_0_2_3x0
      (any_drop_split _ _ 8 9 c_0_2_3x1
      (any_drop_split _ _ 17 9 c_0_2_3x2
      (any_drop_split _ _ 26 12 c_0_2_3x3
      (c_0_2_3x4)))))

theorem c_0_2_6x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 6])).drop 0).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 6])).drop 8).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 6])).drop 21).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 6])).drop 34).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 6])).drop 43).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x5 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 6])).drop 51).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 6]) = false :=
  node_of_kids (specL 1 7) [0, 2, 6] 6
    (any_drop_split _ _ 0 8 c_0_2_6x0
      (any_drop_split _ _ 8 13 c_0_2_6x1
      (any_drop_split _ _ 21 13 c_0_2_6x2
      (any_drop_split _ _ 34 9 c_0_2_6x3
      (any_drop_split _ _ 43 8 c_0_2_6x4
      (c_0_2_6x5))))))

theorem c_0_3_7x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 7])).drop 0).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 7])).drop 12).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 7])).drop 24).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 7])).drop 34).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_7 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 3, 7]) = false :=
  node_of_kids (specL 1 7) [0, 3, 7] 6
    (any_drop_split _ _ 0 12 c_0_3_7x0
      (any_drop_split _ _ 12 12 c_0_3_7x1
      (any_drop_split _ _ 24 10 c_0_3_7x2
      (c_0_3_7x3))))

end Triple1All

end LineGram

end Conway99
