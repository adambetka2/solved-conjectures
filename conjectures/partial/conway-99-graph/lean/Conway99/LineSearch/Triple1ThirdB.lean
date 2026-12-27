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

theorem c_0_0_1x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 0).take 2).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 2).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 7).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 12).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 19).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 30).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 37).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x7 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 44).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x8 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 50).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x9 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 54).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x10 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 59).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x11 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 69).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x12 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 75).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x13 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 1])).drop 78).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 1]) = false :=
  node_of_kids (specL 1 4) [0, 0, 1] 6
    (any_drop_split _ _ 0 2 c_0_0_1x0
      (any_drop_split _ _ 2 5 c_0_0_1x1
      (any_drop_split _ _ 7 5 c_0_0_1x2
      (any_drop_split _ _ 12 7 c_0_0_1x3
      (any_drop_split _ _ 19 11 c_0_0_1x4
      (any_drop_split _ _ 30 7 c_0_0_1x5
      (any_drop_split _ _ 37 7 c_0_0_1x6
      (any_drop_split _ _ 44 6 c_0_0_1x7
      (any_drop_split _ _ 50 4 c_0_0_1x8
      (any_drop_split _ _ 54 5 c_0_0_1x9
      (any_drop_split _ _ 59 10 c_0_0_1x10
      (any_drop_split _ _ 69 6 c_0_0_1x11
      (any_drop_split _ _ 75 3 c_0_0_1x12
      (c_0_0_1x13))))))))))))))

theorem c_0_0_11x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 11])).drop 0).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 11])).drop 8).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 11])).drop 20).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 11])).drop 29).take 16).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x4 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 11])).drop 45).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 11]) = false :=
  node_of_kids (specL 1 4) [0, 0, 11] 6
    (any_drop_split _ _ 0 8 c_0_0_11x0
      (any_drop_split _ _ 8 12 c_0_0_11x1
      (any_drop_split _ _ 20 9 c_0_0_11x2
      (any_drop_split _ _ 29 16 c_0_0_11x3
      (c_0_0_11x4)))))

theorem c_0_0_13x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 13])).drop 0).take 19).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 13])).drop 19).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 13])).drop 33).take 18).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 13])).drop 51).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_13 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 13]) = false :=
  node_of_kids (specL 1 4) [0, 0, 13] 6
    (any_drop_split _ _ 0 19 c_0_0_13x0
      (any_drop_split _ _ 19 14 c_0_0_13x1
      (any_drop_split _ _ 33 18 c_0_0_13x2
      (c_0_0_13x3))))

theorem c_0_0_14x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 14])).drop 0).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 14])).drop 8).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 14])).drop 20).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 14])).drop 31).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x4 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 14])).drop 46).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_14 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 14]) = false :=
  node_of_kids (specL 1 4) [0, 0, 14] 6
    (any_drop_split _ _ 0 8 c_0_0_14x0
      (any_drop_split _ _ 8 12 c_0_0_14x1
      (any_drop_split _ _ 20 11 c_0_0_14x2
      (any_drop_split _ _ 31 15 c_0_0_14x3
      (c_0_0_14x4)))))

theorem c_0_0_5x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 5])).drop 0).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 5])).drop 11).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 5])).drop 20).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 5])).drop 34).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 5])).drop 45).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 5])).drop 53).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 5])).drop 65).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 5])).drop 78).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 5]) = false :=
  node_of_kids (specL 1 4) [0, 0, 5] 6
    (any_drop_split _ _ 0 11 c_0_0_5x0
      (any_drop_split _ _ 11 9 c_0_0_5x1
      (any_drop_split _ _ 20 14 c_0_0_5x2
      (any_drop_split _ _ 34 11 c_0_0_5x3
      (any_drop_split _ _ 45 8 c_0_0_5x4
      (any_drop_split _ _ 53 12 c_0_0_5x5
      (any_drop_split _ _ 65 13 c_0_0_5x6
      (c_0_0_5x7))))))))

theorem c_0_1_6x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 6])).drop 0).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 6])).drop 22).take 20).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 6])).drop 42).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 6])).drop 64).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 6]) = false :=
  node_of_kids (specL 1 4) [0, 1, 6] 6
    (any_drop_split _ _ 0 22 c_0_1_6x0
      (any_drop_split _ _ 22 20 c_0_1_6x1
      (any_drop_split _ _ 42 22 c_0_1_6x2
      (c_0_1_6x3))))

theorem c_0_2_10x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 10])).drop 0).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 10])).drop 13).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 10])).drop 24).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 10])).drop 39).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 10]) = false :=
  node_of_kids (specL 1 4) [0, 2, 10] 6
    (any_drop_split _ _ 0 13 c_0_2_10x0
      (any_drop_split _ _ 13 11 c_0_2_10x1
      (any_drop_split _ _ 24 15 c_0_2_10x2
      (c_0_2_10x3))))

theorem c_0_2_12x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 12])).drop 0).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 12])).drop 12).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 12])).drop 23).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 12])).drop 35).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 12]) = false :=
  node_of_kids (specL 1 4) [0, 2, 12] 6
    (any_drop_split _ _ 0 12 c_0_2_12x0
      (any_drop_split _ _ 12 11 c_0_2_12x1
      (any_drop_split _ _ 23 12 c_0_2_12x2
      (c_0_2_12x3))))

theorem c_0_2_4x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 4])).drop 0).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 4])).drop 12).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 4])).drop 24).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 4])).drop 38).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 4])).drop 46).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 4])).drop 56).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x6 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 4])).drop 67).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_4 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 4]) = false :=
  node_of_kids (specL 1 4) [0, 2, 4] 6
    (any_drop_split _ _ 0 12 c_0_2_4x0
      (any_drop_split _ _ 12 12 c_0_2_4x1
      (any_drop_split _ _ 24 14 c_0_2_4x2
      (any_drop_split _ _ 38 8 c_0_2_4x3
      (any_drop_split _ _ 46 10 c_0_2_4x4
      (any_drop_split _ _ 56 11 c_0_2_4x5
      (c_0_2_4x6)))))))

theorem c_0_2_9x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 9])).drop 0).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 9])).drop 6).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 9])).drop 15).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 9])).drop 24).take 16).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 9])).drop 40).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 9])).drop 47).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x6 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 9])).drop 53).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_9 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 9]) = false :=
  node_of_kids (specL 1 4) [0, 2, 9] 6
    (any_drop_split _ _ 0 6 c_0_2_9x0
      (any_drop_split _ _ 6 9 c_0_2_9x1
      (any_drop_split _ _ 15 9 c_0_2_9x2
      (any_drop_split _ _ 24 16 c_0_2_9x3
      (any_drop_split _ _ 40 7 c_0_2_9x4
      (any_drop_split _ _ 47 6 c_0_2_9x5
      (c_0_2_9x6)))))))

theorem c_0_3_0x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 0])).drop 0).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 0])).drop 5).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 0])).drop 15).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 0])).drop 24).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 0])).drop 32).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 0])).drop 40).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x6 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 0])).drop 46).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 3, 0]) = false :=
  node_of_kids (specL 1 4) [0, 3, 0] 6
    (any_drop_split _ _ 0 5 c_0_3_0x0
      (any_drop_split _ _ 5 10 c_0_3_0x1
      (any_drop_split _ _ 15 9 c_0_3_0x2
      (any_drop_split _ _ 24 8 c_0_3_0x3
      (any_drop_split _ _ 32 8 c_0_3_0x4
      (any_drop_split _ _ 40 6 c_0_3_0x5
      (c_0_3_0x6)))))))

theorem c_0_3_3x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 3])).drop 0).take 20).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 3])).drop 20).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 3])).drop 35).take 19).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 3])).drop 54).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_3 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 3, 3]) = false :=
  node_of_kids (specL 1 4) [0, 3, 3] 6
    (any_drop_split _ _ 0 20 c_0_3_3x0
      (any_drop_split _ _ 20 15 c_0_3_3x1
      (any_drop_split _ _ 35 19 c_0_3_3x2
      (c_0_3_3x3))))

theorem c_0_3_6x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 6])).drop 0).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 6])).drop 11).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 6])).drop 25).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 6])).drop 36).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 3, 6]) = false :=
  node_of_kids (specL 1 4) [0, 3, 6] 6
    (any_drop_split _ _ 0 11 c_0_3_6x0
      (any_drop_split _ _ 11 14 c_0_3_6x1
      (any_drop_split _ _ 25 11 c_0_3_6x2
      (c_0_3_6x3))))

end Triple1Third

end LineGram

end Conway99
