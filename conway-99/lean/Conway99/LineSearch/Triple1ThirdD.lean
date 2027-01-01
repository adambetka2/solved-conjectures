module

public import Conway99.LineSearch.Triple1ThirdB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1Third

open GramSearch

theorem c_0_0_7x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 7])).drop 0).take 18).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 7])).drop 18).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 7])).drop 33).take 19).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 7])).drop 52).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 7]) = false :=
  node_of_kids (specL 1 4) [0, 0, 7] 6
    (any_drop_split _ _ 0 18 c_0_0_7x0
      (any_drop_split _ _ 18 15 c_0_0_7x1
      (any_drop_split _ _ 33 19 c_0_0_7x2
      (c_0_0_7x3))))

theorem c_0_0_9x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 9])).drop 0).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 9])).drop 8).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 9])).drop 23).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 9])).drop 34).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 9])).drop 47).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 9])).drop 55).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 9])).drop 67).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 0, 9])).drop 79).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_0_9 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 0, 9]) = false :=
  node_of_kids (specL 1 4) [0, 0, 9] 6
    (any_drop_split _ _ 0 8 c_0_0_9x0
      (any_drop_split _ _ 8 15 c_0_0_9x1
      (any_drop_split _ _ 23 11 c_0_0_9x2
      (any_drop_split _ _ 34 13 c_0_0_9x3
      (any_drop_split _ _ 47 8 c_0_0_9x4
      (any_drop_split _ _ 55 12 c_0_0_9x5
      (any_drop_split _ _ 67 12 c_0_0_9x6
      (c_0_0_9x7))))))))

theorem c_0_1_0x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 0).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 4).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 10).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 14).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 24).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 37).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 42).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x7 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 45).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x8 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 52).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x9 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 55).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x10 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 59).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x11 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 65).take 6).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x12 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 71).take 3).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x13 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 74).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x14 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 0])).drop 85).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 0]) = false :=
  node_of_kids (specL 1 4) [0, 1, 0] 6
    (any_drop_split _ _ 0 4 c_0_1_0x0
      (any_drop_split _ _ 4 6 c_0_1_0x1
      (any_drop_split _ _ 10 4 c_0_1_0x2
      (any_drop_split _ _ 14 10 c_0_1_0x3
      (any_drop_split _ _ 24 13 c_0_1_0x4
      (any_drop_split _ _ 37 5 c_0_1_0x5
      (any_drop_split _ _ 42 3 c_0_1_0x6
      (any_drop_split _ _ 45 7 c_0_1_0x7
      (any_drop_split _ _ 52 3 c_0_1_0x8
      (any_drop_split _ _ 55 4 c_0_1_0x9
      (any_drop_split _ _ 59 6 c_0_1_0x10
      (any_drop_split _ _ 65 6 c_0_1_0x11
      (any_drop_split _ _ 71 3 c_0_1_0x12
      (any_drop_split _ _ 74 11 c_0_1_0x13
      (c_0_1_0x14)))))))))))))))

theorem c_0_1_12x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 12])).drop 0).take 20).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 12])).drop 20).take 16).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 12])).drop 36).take 19).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 12])).drop 55).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 12]) = false :=
  node_of_kids (specL 1 4) [0, 1, 12] 6
    (any_drop_split _ _ 0 20 c_0_1_12x0
      (any_drop_split _ _ 20 16 c_0_1_12x1
      (any_drop_split _ _ 36 19 c_0_1_12x2
      (c_0_1_12x3))))

theorem c_0_1_14x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 14])).drop 0).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 14])).drop 15).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_14x2 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 14])).drop 25).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_14 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 14]) = false :=
  node_of_kids (specL 1 4) [0, 1, 14] 6
    (any_drop_split _ _ 0 15 c_0_1_14x0
      (any_drop_split _ _ 15 10 c_0_1_14x1
      (c_0_1_14x2)))

theorem c_0_1_4x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 4])).drop 0).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 4])).drop 10).take 16).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 4])).drop 26).take 15).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 4])).drop 41).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 4])).drop 51).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 4])).drop 59).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 4])).drop 73).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 1, 4])).drop 80).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 1, 4]) = false :=
  node_of_kids (specL 1 4) [0, 1, 4] 6
    (any_drop_split _ _ 0 10 c_0_1_4x0
      (any_drop_split _ _ 10 16 c_0_1_4x1
      (any_drop_split _ _ 26 15 c_0_1_4x2
      (any_drop_split _ _ 41 10 c_0_1_4x3
      (any_drop_split _ _ 51 8 c_0_1_4x4
      (any_drop_split _ _ 59 14 c_0_1_4x5
      (any_drop_split _ _ 73 7 c_0_1_4x6
      (c_0_1_4x7))))))))

theorem c_0_2_0x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 0])).drop 0).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 0])).drop 22).take 20).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 0])).drop 42).take 22).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 0])).drop 64).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 0]) = false :=
  node_of_kids (specL 1 4) [0, 2, 0] 6
    (any_drop_split _ _ 0 22 c_0_2_0x0
      (any_drop_split _ _ 22 20 c_0_2_0x1
      (any_drop_split _ _ 42 22 c_0_2_0x2
      (c_0_2_0x3))))

theorem c_0_2_1x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 1])).drop 0).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 1])).drop 10).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 1])).drop 21).take 14).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 1])).drop 35).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 1])).drop 46).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 1])).drop 54).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 1])).drop 65).take 11).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 1])).drop 76).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 1]) = false :=
  node_of_kids (specL 1 4) [0, 2, 1] 6
    (any_drop_split _ _ 0 10 c_0_2_1x0
      (any_drop_split _ _ 10 11 c_0_2_1x1
      (any_drop_split _ _ 21 14 c_0_2_1x2
      (any_drop_split _ _ 35 11 c_0_2_1x3
      (any_drop_split _ _ 46 8 c_0_2_1x4
      (any_drop_split _ _ 54 11 c_0_2_1x5
      (any_drop_split _ _ 65 11 c_0_2_1x6
      (c_0_2_1x7))))))))

theorem c_0_2_2x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 2])).drop 0).take 19).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 2])).drop 19).take 21).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 2])).drop 40).take 21).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 2])).drop 61).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 2]) = false :=
  node_of_kids (specL 1 4) [0, 2, 2] 6
    (any_drop_split _ _ 0 19 c_0_2_2x0
      (any_drop_split _ _ 19 21 c_0_2_2x1
      (any_drop_split _ _ 40 21 c_0_2_2x2
      (c_0_2_2x3))))

theorem c_0_2_6x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 6])).drop 0).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 6])).drop 7).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 6])).drop 16).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 6])).drop 29).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 6])).drop 37).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 6])).drop 46).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x6 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 2, 6])).drop 55).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 2, 6]) = false :=
  node_of_kids (specL 1 4) [0, 2, 6] 6
    (any_drop_split _ _ 0 7 c_0_2_6x0
      (any_drop_split _ _ 7 9 c_0_2_6x1
      (any_drop_split _ _ 16 13 c_0_2_6x2
      (any_drop_split _ _ 29 8 c_0_2_6x3
      (any_drop_split _ _ 37 9 c_0_2_6x4
      (any_drop_split _ _ 46 9 c_0_2_6x5
      (c_0_2_6x6)))))))

theorem c_0_3_2x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 2])).drop 0).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 2])).drop 10).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 2])).drop 22).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 2])).drop 31).take 13).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x4 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 2])).drop 44).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 3, 2]) = false :=
  node_of_kids (specL 1 4) [0, 3, 2] 6
    (any_drop_split _ _ 0 10 c_0_3_2x0
      (any_drop_split _ _ 10 12 c_0_3_2x1
      (any_drop_split _ _ 22 9 c_0_3_2x2
      (any_drop_split _ _ 31 13 c_0_3_2x3
      (c_0_3_2x4)))))

theorem c_0_3_4x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 4])).drop 0).take 7).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 4])).drop 7).take 5).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 4])).drop 12).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x3 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 4])).drop 21).take 9).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x4 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 4])).drop 30).take 8).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x5 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 4])).drop 38).take 4).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x6 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 4])).drop 42).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x7 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 4])).drop 52).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 3, 4]) = false :=
  node_of_kids (specL 1 4) [0, 3, 4] 6
    (any_drop_split _ _ 0 7 c_0_3_4x0
      (any_drop_split _ _ 7 5 c_0_3_4x1
      (any_drop_split _ _ 12 9 c_0_3_4x2
      (any_drop_split _ _ 21 9 c_0_3_4x3
      (any_drop_split _ _ 30 8 c_0_3_4x4
      (any_drop_split _ _ 38 4 c_0_3_4x5
      (any_drop_split _ _ 42 10 c_0_3_4x6
      (c_0_3_4x7))))))))

theorem c_0_3_7x0 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 7])).drop 0).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x1 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 7])).drop 12).take 12).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x2 :
    (((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 7])).drop 24).take 10).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x3 :
    ((expand (specL 1 4) 3 (nodeAt (specL 1 4) [0, 3, 7])).drop 34).any (dfsOpt (specL 1 4) 6 4) = false := by
  decide +kernel

theorem n_0_3_7 :
    dfsOpt (specL 1 4) 7 3 (nodeAt (specL 1 4) [0, 3, 7]) = false :=
  node_of_kids (specL 1 4) [0, 3, 7] 6
    (any_drop_split _ _ 0 12 c_0_3_7x0
      (any_drop_split _ _ 12 12 c_0_3_7x1
      (any_drop_split _ _ 24 10 c_0_3_7x2
      (c_0_3_7x3))))

end Triple1Third

end LineGram

end Conway99
