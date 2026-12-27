module

public import Conway99.LineSearch.Triple2AllB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2All

open GramSearch

theorem c_0_0_0x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 0])).drop 0).take 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 0])).drop 18).take 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 0])).drop 33).take 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 0])).drop 48).take 14).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x4 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 0])).drop 62).take 12).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x5 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 0])).drop 74).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 0]) = false :=
  node_of_kids (specL 2 7) [0, 0, 0] 6
    (any_drop_split _ _ 0 18 c_0_0_0x0
      (any_drop_split _ _ 18 15 c_0_0_0x1
      (any_drop_split _ _ 33 15 c_0_0_0x2
      (any_drop_split _ _ 48 14 c_0_0_0x3
      (any_drop_split _ _ 62 12 c_0_0_0x4
      (c_0_0_0x5))))))

theorem c_0_0_10x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 10])).drop 0).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 10])).drop 22).take 17).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 10])).drop 39).take 17).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 10])).drop 56).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 10]) = false :=
  node_of_kids (specL 2 7) [0, 0, 10] 6
    (any_drop_split _ _ 0 22 c_0_0_10x0
      (any_drop_split _ _ 22 17 c_0_0_10x1
      (any_drop_split _ _ 39 17 c_0_0_10x2
      (c_0_0_10x3))))

theorem c_0_0_12x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 12])).drop 0).take 12).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 12])).drop 12).take 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 12])).drop 27).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 12]) = false :=
  node_of_kids (specL 2 7) [0, 0, 12] 6
    (any_drop_split _ _ 0 12 c_0_0_12x0
      (any_drop_split _ _ 12 15 c_0_0_12x1
      (c_0_0_12x2)))

theorem c_0_0_5x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 5])).drop 0).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 5])).drop 22).take 24).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 5])).drop 46).take 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 5])).drop 61).take 17).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x4 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 5])).drop 78).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 5]) = false :=
  node_of_kids (specL 2 7) [0, 0, 5] 6
    (any_drop_split _ _ 0 22 c_0_0_5x0
      (any_drop_split _ _ 22 24 c_0_0_5x1
      (any_drop_split _ _ 46 15 c_0_0_5x2
      (any_drop_split _ _ 61 17 c_0_0_5x3
      (c_0_0_5x4)))))

theorem c_0_0_8x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 8])).drop 0).take 12).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 8])).drop 12).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 8]) = false :=
  node_of_kids (specL 2 7) [0, 0, 8] 6
    (any_drop_split _ _ 0 12 c_0_0_8x0
      (c_0_0_8x1))

theorem c_0_1_10x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 10])).drop 0).take 16).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 10])).drop 16).take 14).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 10])).drop 30).take 16).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 10])).drop 46).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 10]) = false :=
  node_of_kids (specL 2 7) [0, 1, 10] 6
    (any_drop_split _ _ 0 16 c_0_1_10x0
      (any_drop_split _ _ 16 14 c_0_1_10x1
      (any_drop_split _ _ 30 16 c_0_1_10x2
      (c_0_1_10x3))))

theorem c_0_1_11x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 11])).drop 0).take 23).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 11])).drop 23).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 11])).drop 44).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 11]) = false :=
  node_of_kids (specL 2 7) [0, 1, 11] 6
    (any_drop_split _ _ 0 23 c_0_1_11x0
      (any_drop_split _ _ 23 21 c_0_1_11x1
      (c_0_1_11x2)))

theorem c_0_1_15x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 15])).drop 0).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_15x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 15])).drop 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_15 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 15]) = false :=
  node_of_kids (specL 2 7) [0, 1, 15] 6
    (any_drop_split _ _ 0 19 c_0_1_15x0
      (c_0_1_15x1))

theorem c_0_2_0x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 0])).drop 0).take 14).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 0])).drop 14).take 16).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 0])).drop 30).take 9).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 0])).drop 39).take 9).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x4 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 0])).drop 48).take 10).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x5 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 0])).drop 58).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 0]) = false :=
  node_of_kids (specL 2 7) [0, 2, 0] 6
    (any_drop_split _ _ 0 14 c_0_2_0x0
      (any_drop_split _ _ 14 16 c_0_2_0x1
      (any_drop_split _ _ 30 9 c_0_2_0x2
      (any_drop_split _ _ 39 9 c_0_2_0x3
      (any_drop_split _ _ 48 10 c_0_2_0x4
      (c_0_2_0x5))))))

theorem c_0_2_12x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 12])).drop 0).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 12])).drop 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 12]) = false :=
  node_of_kids (specL 2 7) [0, 2, 12] 6
    (any_drop_split _ _ 0 20 c_0_2_12x0
      (c_0_2_12x1))

theorem c_0_2_7x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 7])).drop 0).take 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 7])).drop 18).take 10).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 7])).drop 28).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 7]) = false :=
  node_of_kids (specL 2 7) [0, 2, 7] 6
    (any_drop_split _ _ 0 18 c_0_2_7x0
      (any_drop_split _ _ 18 10 c_0_2_7x1
      (c_0_2_7x2)))

theorem c_0_3_9x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 9])).drop 0).take 11).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_9x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 9])).drop 11).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_9 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 3, 9]) = false :=
  node_of_kids (specL 2 7) [0, 3, 9] 6
    (any_drop_split _ _ 0 11 c_0_3_9x0
      (c_0_3_9x1))

end Triple2All

end LineGram

end Conway99
