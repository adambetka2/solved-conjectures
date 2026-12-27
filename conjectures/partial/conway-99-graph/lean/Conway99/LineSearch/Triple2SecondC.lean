module

public import Conway99.LineSearch.Triple2SecondA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2Second

open GramSearch

theorem c_0_0_0x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 0])).drop 0).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 0])).drop 21).take 18).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 0])).drop 39).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 0])).drop 60).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x4 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 0])).drop 76).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 0]) = false :=
  node_of_kids (specL 2 2) [0, 0, 0] 6
    (any_drop_split _ _ 0 21 c_0_0_0x0
      (any_drop_split _ _ 21 18 c_0_0_0x1
      (any_drop_split _ _ 39 21 c_0_0_0x2
      (any_drop_split _ _ 60 16 c_0_0_0x3
      (c_0_0_0x4)))))

theorem c_0_0_12x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 12])).drop 0).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 12])).drop 16).take 18).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 12])).drop 34).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 12]) = false :=
  node_of_kids (specL 2 2) [0, 0, 12] 6
    (any_drop_split _ _ 0 16 c_0_0_12x0
      (any_drop_split _ _ 16 18 c_0_0_12x1
      (c_0_0_12x2)))

theorem c_0_0_16x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 16])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_16x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 16])).drop 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_16 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 16]) = false :=
  node_of_kids (specL 2 2) [0, 0, 16] 6
    (any_drop_split _ _ 0 19 c_0_0_16x0
      (c_0_0_16x1))

theorem c_0_0_2x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 2])).drop 0).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 2])).drop 21).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 2])).drop 42).take 15).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 2])).drop 57).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 2]) = false :=
  node_of_kids (specL 2 2) [0, 0, 2] 6
    (any_drop_split _ _ 0 21 c_0_0_2x0
      (any_drop_split _ _ 21 21 c_0_0_2x1
      (any_drop_split _ _ 42 15 c_0_0_2x2
      (c_0_0_2x3))))

theorem c_0_0_6x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 6])).drop 0).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 6])).drop 23).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 6])).drop 46).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 6])).drop 65).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 6]) = false :=
  node_of_kids (specL 2 2) [0, 0, 6] 6
    (any_drop_split _ _ 0 23 c_0_0_6x0
      (any_drop_split _ _ 23 23 c_0_0_6x1
      (any_drop_split _ _ 46 19 c_0_0_6x2
      (c_0_0_6x3))))

theorem c_0_1_12x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 12])).drop 0).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 12])).drop 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 12]) = false :=
  node_of_kids (specL 2 2) [0, 1, 12] 6
    (any_drop_split _ _ 0 21 c_0_1_12x0
      (c_0_1_12x1))

theorem c_0_1_3x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 3])).drop 0).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 3])).drop 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 3]) = false :=
  node_of_kids (specL 2 2) [0, 1, 3] 6
    (any_drop_split _ _ 0 23 c_0_1_3x0
      (c_0_1_3x1))

theorem c_0_1_5x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 5])).drop 0).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 5])).drop 23).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 5])).drop 46).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 5])).drop 67).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 5]) = false :=
  node_of_kids (specL 2 2) [0, 1, 5] 6
    (any_drop_split _ _ 0 23 c_0_1_5x0
      (any_drop_split _ _ 23 23 c_0_1_5x1
      (any_drop_split _ _ 46 21 c_0_1_5x2
      (c_0_1_5x3))))

theorem c_0_1_7x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 7])).drop 0).take 24).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 7])).drop 24).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 7])).drop 47).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 7]) = false :=
  node_of_kids (specL 2 2) [0, 1, 7] 6
    (any_drop_split _ _ 0 24 c_0_1_7x0
      (any_drop_split _ _ 24 23 c_0_1_7x1
      (c_0_1_7x2)))

theorem c_0_3_1x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 1])).drop 0).take 17).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 1])).drop 17).take 11).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 1])).drop 28).take 13).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 1])).drop 41).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 3, 1]) = false :=
  node_of_kids (specL 2 2) [0, 3, 1] 6
    (any_drop_split _ _ 0 17 c_0_3_1x0
      (any_drop_split _ _ 17 11 c_0_3_1x1
      (any_drop_split _ _ 28 13 c_0_3_1x2
      (c_0_3_1x3))))

theorem c_0_3_5x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 5])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 5])).drop 19).take 14).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 5])).drop 33).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 3, 5]) = false :=
  node_of_kids (specL 2 2) [0, 3, 5] 6
    (any_drop_split _ _ 0 19 c_0_3_5x0
      (any_drop_split _ _ 19 14 c_0_3_5x1
      (c_0_3_5x2)))

theorem c_0_3_6x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 6])).drop 0).take 20).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 6])).drop 20).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 3, 6]) = false :=
  node_of_kids (specL 2 2) [0, 3, 6] 6
    (any_drop_split _ _ 0 20 c_0_3_6x0
      (c_0_3_6x1))

end Triple2Second

end LineGram

end Conway99
