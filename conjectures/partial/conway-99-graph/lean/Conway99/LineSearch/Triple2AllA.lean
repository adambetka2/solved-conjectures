module

public import Conway99.LineSearch.Triple2Third

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2All

open GramSearch

theorem c_0_0_11x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 11])).drop 0).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 11])).drop 20).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 11])).drop 42).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 11]) = false :=
  node_of_kids (specL 2 7) [0, 0, 11] 6
    (any_drop_split _ _ 0 20 c_0_0_11x0
      (any_drop_split _ _ 20 22 c_0_0_11x1
      (c_0_0_11x2)))

theorem c_0_0_16x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 16])).drop 0).take 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_16x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 16])).drop 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_16 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 16]) = false :=
  node_of_kids (specL 2 7) [0, 0, 16] 6
    (any_drop_split _ _ 0 15 c_0_0_16x0
      (c_0_0_16x1))

theorem c_0_0_2x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 2])).drop 0).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 2])).drop 21).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 2])).drop 40).take 16).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 0, 2])).drop 56).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 0, 2]) = false :=
  node_of_kids (specL 2 7) [0, 0, 2] 6
    (any_drop_split _ _ 0 21 c_0_0_2x0
      (any_drop_split _ _ 21 19 c_0_0_2x1
      (any_drop_split _ _ 40 16 c_0_0_2x2
      (c_0_0_2x3))))

theorem c_0_1_0x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 0])).drop 0).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 0])).drop 19).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 0])).drop 40).take 20).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 0])).drop 60).take 16).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 0])).drop 76).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 0]) = false :=
  node_of_kids (specL 2 7) [0, 1, 0] 6
    (any_drop_split _ _ 0 19 c_0_1_0x0
      (any_drop_split _ _ 19 21 c_0_1_0x1
      (any_drop_split _ _ 40 20 c_0_1_0x2
      (any_drop_split _ _ 60 16 c_0_1_0x3
      (c_0_1_0x4)))))

theorem c_0_1_2x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 2])).drop 0).take 17).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 2])).drop 17).take 13).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 2])).drop 30).take 16).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 2])).drop 46).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 2]) = false :=
  node_of_kids (specL 2 7) [0, 1, 2] 6
    (any_drop_split _ _ 0 17 c_0_1_2x0
      (any_drop_split _ _ 17 13 c_0_1_2x1
      (any_drop_split _ _ 30 16 c_0_1_2x2
      (c_0_1_2x3))))

theorem c_0_1_7x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 7])).drop 0).take 22).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 7])).drop 22).take 21).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 7])).drop 43).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 7]) = false :=
  node_of_kids (specL 2 7) [0, 1, 7] 6
    (any_drop_split _ _ 0 22 c_0_1_7x0
      (any_drop_split _ _ 22 21 c_0_1_7x1
      (c_0_1_7x2)))

theorem c_0_1_8x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 8])).drop 0).take 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 1, 8])).drop 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 1, 8]) = false :=
  node_of_kids (specL 2 7) [0, 1, 8] 6
    (any_drop_split _ _ 0 18 c_0_1_8x0
      (c_0_1_8x1))

theorem c_0_2_1x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 1])).drop 0).take 19).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 1])).drop 19).take 6).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 1])).drop 25).take 18).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 1])).drop 43).take 16).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 2, 1])).drop 59).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 2, 1]) = false :=
  node_of_kids (specL 2 7) [0, 2, 1] 6
    (any_drop_split _ _ 0 19 c_0_2_1x0
      (any_drop_split _ _ 19 6 c_0_2_1x1
      (any_drop_split _ _ 25 18 c_0_2_1x2
      (any_drop_split _ _ 43 16 c_0_2_1x3
      (c_0_2_1x4)))))

theorem c_0_3_1x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 1])).drop 0).take 11).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 1])).drop 11).take 10).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x2 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 1])).drop 21).take 6).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x3 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 1])).drop 27).take 8).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x4 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 1])).drop 35).take 4).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x5 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 1])).drop 39).take 8).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x6 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 1])).drop 47).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 3, 1]) = false :=
  node_of_kids (specL 2 7) [0, 3, 1] 6
    (any_drop_split _ _ 0 11 c_0_3_1x0
      (any_drop_split _ _ 11 10 c_0_3_1x1
      (any_drop_split _ _ 21 6 c_0_3_1x2
      (any_drop_split _ _ 27 8 c_0_3_1x3
      (any_drop_split _ _ 35 4 c_0_3_1x4
      (any_drop_split _ _ 39 8 c_0_3_1x5
      (c_0_3_1x6)))))))

theorem c_0_3_2x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 2])).drop 0).take 16).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 2])).drop 16).take 13).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 2])).drop 29).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 3, 2]) = false :=
  node_of_kids (specL 2 7) [0, 3, 2] 6
    (any_drop_split _ _ 0 16 c_0_3_2x0
      (any_drop_split _ _ 16 13 c_0_3_2x1
      (c_0_3_2x2)))

theorem c_0_3_5x0 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 5])).drop 0).take 17).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    (((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 5])).drop 17).take 15).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x2 :
    ((expand (specL 2 7) 3 (nodeAt (specL 2 7) [0, 3, 5])).drop 32).any (dfsOpt (specL 2 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 2 7) 7 3 (nodeAt (specL 2 7) [0, 3, 5]) = false :=
  node_of_kids (specL 2 7) [0, 3, 5] 6
    (any_drop_split _ _ 0 17 c_0_3_5x0
      (any_drop_split _ _ 17 15 c_0_3_5x1
      (c_0_3_5x2)))

end Triple2All

end LineGram

end Conway99
