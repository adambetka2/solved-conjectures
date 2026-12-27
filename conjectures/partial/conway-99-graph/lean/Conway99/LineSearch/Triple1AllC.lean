module

public import Conway99.LineSearch.Triple1AllA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1All

open GramSearch

theorem c_0_0_13x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 13])).drop 0).take 19).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 13])).drop 19).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 13])).drop 33).take 19).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 13])).drop 52).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_13 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 13]) = false :=
  node_of_kids (specL 1 7) [0, 0, 13] 6
    (any_drop_split _ _ 0 19 c_0_0_13x0
      (any_drop_split _ _ 19 14 c_0_0_13x1
      (any_drop_split _ _ 33 19 c_0_0_13x2
      (c_0_0_13x3))))

theorem c_0_0_14x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 14])).drop 0).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 14])).drop 8).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 14])).drop 19).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 14])).drop 28).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x4 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 14])).drop 36).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_14 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 14]) = false :=
  node_of_kids (specL 1 7) [0, 0, 14] 6
    (any_drop_split _ _ 0 8 c_0_0_14x0
      (any_drop_split _ _ 8 11 c_0_0_14x1
      (any_drop_split _ _ 19 9 c_0_0_14x2
      (any_drop_split _ _ 28 8 c_0_0_14x3
      (c_0_0_14x4)))))

theorem c_0_0_3x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 0).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 2).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 4).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 8).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 14).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 17).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 19).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 22).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 28).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 32).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 34).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 35).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x12 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 3])).drop 41).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 3]) = false :=
  node_of_kids (specL 1 7) [0, 0, 3] 6
    (any_drop_split _ _ 0 2 c_0_0_3x0
      (any_drop_split _ _ 2 2 c_0_0_3x1
      (any_drop_split _ _ 4 4 c_0_0_3x2
      (any_drop_split _ _ 8 6 c_0_0_3x3
      (any_drop_split _ _ 14 3 c_0_0_3x4
      (any_drop_split _ _ 17 2 c_0_0_3x5
      (any_drop_split _ _ 19 3 c_0_0_3x6
      (any_drop_split _ _ 22 6 c_0_0_3x7
      (any_drop_split _ _ 28 4 c_0_0_3x8
      (any_drop_split _ _ 32 2 c_0_0_3x9
      (any_drop_split _ _ 34 1 c_0_0_3x10
      (any_drop_split _ _ 35 6 c_0_0_3x11
      (c_0_0_3x12)))))))))))))

theorem c_0_0_6x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 6])).drop 0).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 6])).drop 11).take 16).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 6])).drop 27).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 6])).drop 41).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 6])).drop 50).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x5 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 6])).drop 65).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 6]) = false :=
  node_of_kids (specL 1 7) [0, 0, 6] 6
    (any_drop_split _ _ 0 11 c_0_0_6x0
      (any_drop_split _ _ 11 16 c_0_0_6x1
      (any_drop_split _ _ 27 14 c_0_0_6x2
      (any_drop_split _ _ 41 9 c_0_0_6x3
      (any_drop_split _ _ 50 15 c_0_0_6x4
      (c_0_0_6x5))))))

theorem c_0_1_0x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 0).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 2).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 9).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 11).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 14).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 27).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 36).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 42).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 44).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 47).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 53).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 55).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x12 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 58).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x13 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 66).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x14 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 71).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x15 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 0])).drop 78).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 0]) = false :=
  node_of_kids (specL 1 7) [0, 1, 0] 6
    (any_drop_split _ _ 0 2 c_0_1_0x0
      (any_drop_split _ _ 2 7 c_0_1_0x1
      (any_drop_split _ _ 9 2 c_0_1_0x2
      (any_drop_split _ _ 11 3 c_0_1_0x3
      (any_drop_split _ _ 14 13 c_0_1_0x4
      (any_drop_split _ _ 27 9 c_0_1_0x5
      (any_drop_split _ _ 36 6 c_0_1_0x6
      (any_drop_split _ _ 42 2 c_0_1_0x7
      (any_drop_split _ _ 44 3 c_0_1_0x8
      (any_drop_split _ _ 47 6 c_0_1_0x9
      (any_drop_split _ _ 53 2 c_0_1_0x10
      (any_drop_split _ _ 55 3 c_0_1_0x11
      (any_drop_split _ _ 58 8 c_0_1_0x12
      (any_drop_split _ _ 66 5 c_0_1_0x13
      (any_drop_split _ _ 71 7 c_0_1_0x14
      (c_0_1_0x15))))))))))))))))

theorem c_0_1_10x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 10])).drop 0).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 10])).drop 10).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 10])).drop 20).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 10])).drop 32).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 10])).drop 40).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x5 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 10])).drop 53).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 10]) = false :=
  node_of_kids (specL 1 7) [0, 1, 10] 6
    (any_drop_split _ _ 0 10 c_0_1_10x0
      (any_drop_split _ _ 10 10 c_0_1_10x1
      (any_drop_split _ _ 20 12 c_0_1_10x2
      (any_drop_split _ _ 32 8 c_0_1_10x3
      (any_drop_split _ _ 40 13 c_0_1_10x4
      (c_0_1_10x5))))))

theorem c_0_1_11x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 11])).drop 0).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 11])).drop 9).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 11])).drop 21).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 11])).drop 31).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 11]) = false :=
  node_of_kids (specL 1 7) [0, 1, 11] 6
    (any_drop_split _ _ 0 9 c_0_1_11x0
      (any_drop_split _ _ 9 12 c_0_1_11x1
      (any_drop_split _ _ 21 10 c_0_1_11x2
      (c_0_1_11x3))))

theorem c_0_1_2x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 2])).drop 0).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 2])).drop 12).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 2])).drop 27).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 2])).drop 39).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 2])).drop 50).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x5 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 2])).drop 64).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 2]) = false :=
  node_of_kids (specL 1 7) [0, 1, 2] 6
    (any_drop_split _ _ 0 12 c_0_1_2x0
      (any_drop_split _ _ 12 15 c_0_1_2x1
      (any_drop_split _ _ 27 12 c_0_1_2x2
      (any_drop_split _ _ 39 11 c_0_1_2x3
      (any_drop_split _ _ 50 14 c_0_1_2x4
      (c_0_1_2x5))))))

theorem c_0_1_6x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 6])).drop 0).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 6])).drop 22).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 6])).drop 42).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 6])).drop 64).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 6]) = false :=
  node_of_kids (specL 1 7) [0, 1, 6] 6
    (any_drop_split _ _ 0 22 c_0_1_6x0
      (any_drop_split _ _ 22 20 c_0_1_6x1
      (any_drop_split _ _ 42 22 c_0_1_6x2
      (c_0_1_6x3))))

theorem c_0_3_0x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 0).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 4).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 7).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 9).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 16).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 17).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 26).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 27).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 34).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 36).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 40).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 41).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x12 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 0])).drop 46).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 3, 0]) = false :=
  node_of_kids (specL 1 7) [0, 3, 0] 6
    (any_drop_split _ _ 0 4 c_0_3_0x0
      (any_drop_split _ _ 4 3 c_0_3_0x1
      (any_drop_split _ _ 7 2 c_0_3_0x2
      (any_drop_split _ _ 9 7 c_0_3_0x3
      (any_drop_split _ _ 16 1 c_0_3_0x4
      (any_drop_split _ _ 17 9 c_0_3_0x5
      (any_drop_split _ _ 26 1 c_0_3_0x6
      (any_drop_split _ _ 27 7 c_0_3_0x7
      (any_drop_split _ _ 34 2 c_0_3_0x8
      (any_drop_split _ _ 36 4 c_0_3_0x9
      (any_drop_split _ _ 40 1 c_0_3_0x10
      (any_drop_split _ _ 41 5 c_0_3_0x11
      (c_0_3_0x12)))))))))))))

theorem c_0_3_3x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 3])).drop 0).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 3])).drop 20).take 16).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 3])).drop 36).take 19).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 3])).drop 55).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_3 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 3, 3]) = false :=
  node_of_kids (specL 1 7) [0, 3, 3] 6
    (any_drop_split _ _ 0 20 c_0_3_3x0
      (any_drop_split _ _ 20 16 c_0_3_3x1
      (any_drop_split _ _ 36 19 c_0_3_3x2
      (c_0_3_3x3))))

theorem c_0_3_5x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 5])).drop 0).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 5])).drop 14).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 5])).drop 22).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 5])).drop 34).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 3, 5]) = false :=
  node_of_kids (specL 1 7) [0, 3, 5] 6
    (any_drop_split _ _ 0 14 c_0_3_5x0
      (any_drop_split _ _ 14 8 c_0_3_5x1
      (any_drop_split _ _ 22 12 c_0_3_5x2
      (c_0_3_5x3))))

theorem c_0_3_6x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 6])).drop 0).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 6])).drop 10).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 6])).drop 21).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 6])).drop 29).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x4 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 6])).drop 38).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 3, 6]) = false :=
  node_of_kids (specL 1 7) [0, 3, 6] 6
    (any_drop_split _ _ 0 10 c_0_3_6x0
      (any_drop_split _ _ 10 11 c_0_3_6x1
      (any_drop_split _ _ 21 8 c_0_3_6x2
      (any_drop_split _ _ 29 9 c_0_3_6x3
      (c_0_3_6x4)))))

end Triple1All

end LineGram

end Conway99
