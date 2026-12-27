module

public import Conway99.LineSearch.Triple1NoneB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1None

open GramSearch

theorem c_0_0_4x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 4])).drop 0).take 19).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 4])).drop 19).take 21).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 4])).drop 40).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 4])).drop 53).take 14).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 4])).drop 67).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 4]) = false :=
  node_of_kids (specL 1 0) [0, 0, 4] 6
    (any_drop_split _ _ 0 19 c_0_0_4x0
      (any_drop_split _ _ 19 21 c_0_0_4x1
      (any_drop_split _ _ 40 13 c_0_0_4x2
      (any_drop_split _ _ 53 14 c_0_0_4x3
      (c_0_0_4x4)))))

theorem c_0_0_5x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 0).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 2).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 3).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 7).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 8).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 9).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 17).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 19).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 23).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x9 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 27).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x10 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 28).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x11 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 31).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x12 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 32).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x13 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 33).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x14 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 36).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x15 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 42).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x16 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 5])).drop 46).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 5]) = false :=
  node_of_kids (specL 1 0) [0, 0, 5] 6
    (any_drop_split _ _ 0 2 c_0_0_5x0
      (any_drop_split _ _ 2 1 c_0_0_5x1
      (any_drop_split _ _ 3 4 c_0_0_5x2
      (any_drop_split _ _ 7 1 c_0_0_5x3
      (any_drop_split _ _ 8 1 c_0_0_5x4
      (any_drop_split _ _ 9 8 c_0_0_5x5
      (any_drop_split _ _ 17 2 c_0_0_5x6
      (any_drop_split _ _ 19 4 c_0_0_5x7
      (any_drop_split _ _ 23 4 c_0_0_5x8
      (any_drop_split _ _ 27 1 c_0_0_5x9
      (any_drop_split _ _ 28 3 c_0_0_5x10
      (any_drop_split _ _ 31 1 c_0_0_5x11
      (any_drop_split _ _ 32 1 c_0_0_5x12
      (any_drop_split _ _ 33 3 c_0_0_5x13
      (any_drop_split _ _ 36 6 c_0_0_5x14
      (any_drop_split _ _ 42 4 c_0_0_5x15
      (c_0_0_5x16)))))))))))))))))

theorem c_0_0_7x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 0).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 2).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 3).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 9).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 10).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 13).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 20).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 24).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 26).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x9 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 29).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x10 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 30).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x11 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 31).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x12 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 35).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x13 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 36).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x14 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 38).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x15 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 7])).drop 46).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 7]) = false :=
  node_of_kids (specL 1 0) [0, 0, 7] 6
    (any_drop_split _ _ 0 2 c_0_0_7x0
      (any_drop_split _ _ 2 1 c_0_0_7x1
      (any_drop_split _ _ 3 6 c_0_0_7x2
      (any_drop_split _ _ 9 1 c_0_0_7x3
      (any_drop_split _ _ 10 3 c_0_0_7x4
      (any_drop_split _ _ 13 7 c_0_0_7x5
      (any_drop_split _ _ 20 4 c_0_0_7x6
      (any_drop_split _ _ 24 2 c_0_0_7x7
      (any_drop_split _ _ 26 3 c_0_0_7x8
      (any_drop_split _ _ 29 1 c_0_0_7x9
      (any_drop_split _ _ 30 1 c_0_0_7x10
      (any_drop_split _ _ 31 4 c_0_0_7x11
      (any_drop_split _ _ 35 1 c_0_0_7x12
      (any_drop_split _ _ 36 2 c_0_0_7x13
      (any_drop_split _ _ 38 8 c_0_0_7x14
      (c_0_0_7x15))))))))))))))))

theorem c_0_1_0x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 0).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 6).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 8).take 10).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 18).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 26).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 28).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 32).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 34).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 42).take 9).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x9 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 51).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x10 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 55).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x11 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 0])).drop 61).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 0]) = false :=
  node_of_kids (specL 1 0) [0, 1, 0] 6
    (any_drop_split _ _ 0 6 c_0_1_0x0
      (any_drop_split _ _ 6 2 c_0_1_0x1
      (any_drop_split _ _ 8 10 c_0_1_0x2
      (any_drop_split _ _ 18 8 c_0_1_0x3
      (any_drop_split _ _ 26 2 c_0_1_0x4
      (any_drop_split _ _ 28 4 c_0_1_0x5
      (any_drop_split _ _ 32 2 c_0_1_0x6
      (any_drop_split _ _ 34 8 c_0_1_0x7
      (any_drop_split _ _ 42 9 c_0_1_0x8
      (any_drop_split _ _ 51 4 c_0_1_0x9
      (any_drop_split _ _ 55 6 c_0_1_0x10
      (c_0_1_0x11))))))))))))

theorem c_0_1_7x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 7])).drop 0).take 11).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 7])).drop 11).take 15).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 7])).drop 26).take 10).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x3 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 7])).drop 36).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 7]) = false :=
  node_of_kids (specL 1 0) [0, 1, 7] 6
    (any_drop_split _ _ 0 11 c_0_1_7x0
      (any_drop_split _ _ 11 15 c_0_1_7x1
      (any_drop_split _ _ 26 10 c_0_1_7x2
      (c_0_1_7x3))))

theorem c_0_2_2x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 2])).drop 0).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 2])).drop 13).take 15).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 2])).drop 28).take 12).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x3 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 2])).drop 40).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 2, 2]) = false :=
  node_of_kids (specL 1 0) [0, 2, 2] 6
    (any_drop_split _ _ 0 13 c_0_2_2x0
      (any_drop_split _ _ 13 15 c_0_2_2x1
      (any_drop_split _ _ 28 12 c_0_2_2x2
      (c_0_2_2x3))))

theorem c_0_3_0x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 0])).drop 0).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 0])).drop 5).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 0])).drop 12).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 0])).drop 17).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 0])).drop 23).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 0])).drop 29).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x6 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 0])).drop 36).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 3, 0]) = false :=
  node_of_kids (specL 1 0) [0, 3, 0] 6
    (any_drop_split _ _ 0 5 c_0_3_0x0
      (any_drop_split _ _ 5 7 c_0_3_0x1
      (any_drop_split _ _ 12 5 c_0_3_0x2
      (any_drop_split _ _ 17 6 c_0_3_0x3
      (any_drop_split _ _ 23 6 c_0_3_0x4
      (any_drop_split _ _ 29 7 c_0_3_0x5
      (c_0_3_0x6)))))))

theorem c_0_3_5x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 5])).drop 0).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 5])).drop 7).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 5])).drop 15).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 5])).drop 19).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 5])).drop 26).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 3, 5]) = false :=
  node_of_kids (specL 1 0) [0, 3, 5] 6
    (any_drop_split _ _ 0 7 c_0_3_5x0
      (any_drop_split _ _ 7 8 c_0_3_5x1
      (any_drop_split _ _ 15 4 c_0_3_5x2
      (any_drop_split _ _ 19 7 c_0_3_5x3
      (c_0_3_5x4)))))

end Triple1None

end LineGram

end Conway99
