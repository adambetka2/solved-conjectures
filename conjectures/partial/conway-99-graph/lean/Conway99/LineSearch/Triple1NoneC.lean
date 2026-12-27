module

public import Conway99.LineSearch.Triple1NoneA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1None

open GramSearch

theorem c_0_0_3_60x0 :
    (((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 0, 3, 60])).drop 0).take 2).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem c_0_0_3_60x1 :
    ((expand (specL 1 0) 4 (nodeAt (specL 1 0) [0, 0, 3, 60])).drop 2).any (dfsOpt (specL 1 0) 5 5) = false := by
  decide +kernel

theorem n_0_0_3_60 :
    dfsOpt (specL 1 0) 6 4 (nodeAt (specL 1 0) [0, 0, 3, 60]) = false :=
  node_of_kids (specL 1 0) [0, 0, 3, 60] 5
    (any_drop_split _ _ 0 2 c_0_0_3_60x0
      (c_0_0_3_60x1))

theorem c_0_0_3x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 0).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 2).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 8).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 10).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 17).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 25).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 31).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 36).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 41).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x9 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 42).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x10 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 43).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x11 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 46).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x12 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 53).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x13 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 54).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x14 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 59).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x16 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 61).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x17 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 3])).drop 67).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 3]) = false :=
  node_of_kids (specL 1 0) [0, 0, 3] 6
    (any_drop_split _ _ 0 2 c_0_0_3x0
      (any_drop_split _ _ 2 6 c_0_0_3x1
      (any_drop_split _ _ 8 2 c_0_0_3x2
      (any_drop_split _ _ 10 7 c_0_0_3x3
      (any_drop_split _ _ 17 8 c_0_0_3x4
      (any_drop_split _ _ 25 6 c_0_0_3x5
      (any_drop_split _ _ 31 5 c_0_0_3x6
      (any_drop_split _ _ 36 5 c_0_0_3x7
      (any_drop_split _ _ 41 1 c_0_0_3x8
      (any_drop_split _ _ 42 1 c_0_0_3x9
      (any_drop_split _ _ 43 3 c_0_0_3x10
      (any_drop_split _ _ 46 7 c_0_0_3x11
      (any_drop_split _ _ 53 1 c_0_0_3x12
      (any_drop_split _ _ 54 5 c_0_0_3x13
      (any_drop_split _ _ 59 1 c_0_0_3x14
      (any_drop_split _ _ 60 1 (heavy_step (specL 1 0) [0, 0, 3] 60 6 n_0_0_3_60)
      (any_drop_split _ _ 61 6 c_0_0_3x16
      (c_0_0_3x17))))))))))))))))))

theorem c_0_0_6x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 6])).drop 0).take 10).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 6])).drop 10).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 6])).drop 23).take 9).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 6])).drop 32).take 14).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 0, 6])).drop 46).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 0, 6]) = false :=
  node_of_kids (specL 1 0) [0, 0, 6] 6
    (any_drop_split _ _ 0 10 c_0_0_6x0
      (any_drop_split _ _ 10 13 c_0_0_6x1
      (any_drop_split _ _ 23 9 c_0_0_6x2
      (any_drop_split _ _ 32 14 c_0_0_6x3
      (c_0_0_6x4)))))

theorem c_0_1_6x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 0).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 1).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 2).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 8).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 9).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 11).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 19).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 22).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x8 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 27).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x9 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 30).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x10 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 31).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x11 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 34).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x12 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 36).take 1).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x13 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 37).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x14 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 39).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x15 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 1, 6])).drop 46).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 1, 6]) = false :=
  node_of_kids (specL 1 0) [0, 1, 6] 6
    (any_drop_split _ _ 0 1 c_0_1_6x0
      (any_drop_split _ _ 1 1 c_0_1_6x1
      (any_drop_split _ _ 2 6 c_0_1_6x2
      (any_drop_split _ _ 8 1 c_0_1_6x3
      (any_drop_split _ _ 9 2 c_0_1_6x4
      (any_drop_split _ _ 11 8 c_0_1_6x5
      (any_drop_split _ _ 19 3 c_0_1_6x6
      (any_drop_split _ _ 22 5 c_0_1_6x7
      (any_drop_split _ _ 27 3 c_0_1_6x8
      (any_drop_split _ _ 30 1 c_0_1_6x9
      (any_drop_split _ _ 31 3 c_0_1_6x10
      (any_drop_split _ _ 34 2 c_0_1_6x11
      (any_drop_split _ _ 36 1 c_0_1_6x12
      (any_drop_split _ _ 37 2 c_0_1_6x13
      (any_drop_split _ _ 39 7 c_0_1_6x14
      (c_0_1_6x15))))))))))))))))

theorem c_0_2_3x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 3])).drop 0).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 3])).drop 13).take 12).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 3])).drop 25).take 16).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 3])).drop 41).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x4 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 3])).drop 49).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 2, 3]) = false :=
  node_of_kids (specL 1 0) [0, 2, 3] 6
    (any_drop_split _ _ 0 13 c_0_2_3x0
      (any_drop_split _ _ 13 12 c_0_2_3x1
      (any_drop_split _ _ 25 16 c_0_2_3x2
      (any_drop_split _ _ 41 8 c_0_2_3x3
      (c_0_2_3x4)))))

theorem c_0_2_4x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 4])).drop 0).take 15).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 4])).drop 15).take 15).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 4])).drop 30).take 16).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x3 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 4])).drop 46).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_4 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 2, 4]) = false :=
  node_of_kids (specL 1 0) [0, 2, 4] 6
    (any_drop_split _ _ 0 15 c_0_2_4x0
      (any_drop_split _ _ 15 15 c_0_2_4x1
      (any_drop_split _ _ 30 16 c_0_2_4x2
      (c_0_2_4x3))))

theorem c_0_2_5x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 5])).drop 0).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 5])).drop 4).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 5])).drop 9).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 5])).drop 15).take 2).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 5])).drop 17).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 5])).drop 20).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 5])).drop 26).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x7 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 5])).drop 29).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 2, 5]) = false :=
  node_of_kids (specL 1 0) [0, 2, 5] 6
    (any_drop_split _ _ 0 4 c_0_2_5x0
      (any_drop_split _ _ 4 5 c_0_2_5x1
      (any_drop_split _ _ 9 6 c_0_2_5x2
      (any_drop_split _ _ 15 2 c_0_2_5x3
      (any_drop_split _ _ 17 3 c_0_2_5x4
      (any_drop_split _ _ 20 6 c_0_2_5x5
      (any_drop_split _ _ 26 3 c_0_2_5x6
      (c_0_2_5x7))))))))

theorem c_0_2_6x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 6])).drop 0).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 6])).drop 13).take 14).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 6])).drop 27).take 13).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 2, 6])).drop 40).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 2, 6]) = false :=
  node_of_kids (specL 1 0) [0, 2, 6] 6
    (any_drop_split _ _ 0 13 c_0_2_6x0
      (any_drop_split _ _ 13 14 c_0_2_6x1
      (any_drop_split _ _ 27 13 c_0_2_6x2
      (c_0_2_6x3))))

theorem c_0_3_1x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 0).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 4).take 8).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 12).take 9).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 21).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 25).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x5 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 29).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x6 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 35).take 3).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x7 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 38).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x8 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 1])).drop 44).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 3, 1]) = false :=
  node_of_kids (specL 1 0) [0, 3, 1] 6
    (any_drop_split _ _ 0 4 c_0_3_1x0
      (any_drop_split _ _ 4 8 c_0_3_1x1
      (any_drop_split _ _ 12 9 c_0_3_1x2
      (any_drop_split _ _ 21 4 c_0_3_1x3
      (any_drop_split _ _ 25 4 c_0_3_1x4
      (any_drop_split _ _ 29 6 c_0_3_1x5
      (any_drop_split _ _ 35 3 c_0_3_1x6
      (any_drop_split _ _ 38 6 c_0_3_1x7
      (c_0_3_1x8)))))))))

theorem c_0_3_4x0 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 4])).drop 0).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 4])).drop 7).take 7).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 4])).drop 14).take 5).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x3 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 4])).drop 19).take 6).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x4 :
    (((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 4])).drop 25).take 4).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x5 :
    ((expand (specL 1 0) 3 (nodeAt (specL 1 0) [0, 3, 4])).drop 29).any (dfsOpt (specL 1 0) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 1 0) 7 3 (nodeAt (specL 1 0) [0, 3, 4]) = false :=
  node_of_kids (specL 1 0) [0, 3, 4] 6
    (any_drop_split _ _ 0 7 c_0_3_4x0
      (any_drop_split _ _ 7 7 c_0_3_4x1
      (any_drop_split _ _ 14 5 c_0_3_4x2
      (any_drop_split _ _ 19 6 c_0_3_4x3
      (any_drop_split _ _ 25 4 c_0_3_4x4
      (c_0_3_4x5))))))

end Triple1None

end LineGram

end Conway99
