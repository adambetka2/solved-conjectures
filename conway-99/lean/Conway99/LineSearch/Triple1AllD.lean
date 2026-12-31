module

public import Conway99.LineSearch.Triple1AllB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1All

open GramSearch

theorem c_0_0_12x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 0).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 2).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 5).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 10).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 16).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 20).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 22).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 26).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 34).take 4).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 38).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 40).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 41).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x12 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 12])).drop 47).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 12]) = false :=
  node_of_kids (specL 1 7) [0, 0, 12] 6
    (any_drop_split _ _ 0 2 c_0_0_12x0
      (any_drop_split _ _ 2 3 c_0_0_12x1
      (any_drop_split _ _ 5 5 c_0_0_12x2
      (any_drop_split _ _ 10 6 c_0_0_12x3
      (any_drop_split _ _ 16 4 c_0_0_12x4
      (any_drop_split _ _ 20 2 c_0_0_12x5
      (any_drop_split _ _ 22 4 c_0_0_12x6
      (any_drop_split _ _ 26 8 c_0_0_12x7
      (any_drop_split _ _ 34 4 c_0_0_12x8
      (any_drop_split _ _ 38 2 c_0_0_12x9
      (any_drop_split _ _ 40 1 c_0_0_12x10
      (any_drop_split _ _ 41 6 c_0_0_12x11
      (c_0_0_12x12)))))))))))))

theorem c_0_0_5x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 0).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 7).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 13).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 22).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 29).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 35).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 45).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 51).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 57).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 65).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 73).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x11 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 5])).drop 86).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 5]) = false :=
  node_of_kids (specL 1 7) [0, 0, 5] 6
    (any_drop_split _ _ 0 7 c_0_0_5x0
      (any_drop_split _ _ 7 6 c_0_0_5x1
      (any_drop_split _ _ 13 9 c_0_0_5x2
      (any_drop_split _ _ 22 7 c_0_0_5x3
      (any_drop_split _ _ 29 6 c_0_0_5x4
      (any_drop_split _ _ 35 10 c_0_0_5x5
      (any_drop_split _ _ 45 6 c_0_0_5x6
      (any_drop_split _ _ 51 6 c_0_0_5x7
      (any_drop_split _ _ 57 8 c_0_0_5x8
      (any_drop_split _ _ 65 8 c_0_0_5x9
      (any_drop_split _ _ 73 13 c_0_0_5x10
      (c_0_0_5x11))))))))))))

theorem c_0_0_7x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 7])).drop 0).take 18).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 7])).drop 18).take 16).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 7])).drop 34).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 0, 7])).drop 54).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 0, 7]) = false :=
  node_of_kids (specL 1 7) [0, 0, 7] 6
    (any_drop_split _ _ 0 18 c_0_0_7x0
      (any_drop_split _ _ 18 16 c_0_0_7x1
      (any_drop_split _ _ 34 20 c_0_0_7x2
      (c_0_0_7x3))))

theorem c_0_1_1x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 0).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 7).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 13).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 22).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 29).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 35).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 49).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 55).take 5).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 60).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 68).take 11).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x10 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 1, 1])).drop 79).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 1, 1]) = false :=
  node_of_kids (specL 1 7) [0, 1, 1] 6
    (any_drop_split _ _ 0 7 c_0_1_1x0
      (any_drop_split _ _ 7 6 c_0_1_1x1
      (any_drop_split _ _ 13 9 c_0_1_1x2
      (any_drop_split _ _ 22 7 c_0_1_1x3
      (any_drop_split _ _ 29 6 c_0_1_1x4
      (any_drop_split _ _ 35 14 c_0_1_1x5
      (any_drop_split _ _ 49 6 c_0_1_1x6
      (any_drop_split _ _ 55 5 c_0_1_1x7
      (any_drop_split _ _ 60 8 c_0_1_1x8
      (any_drop_split _ _ 68 11 c_0_1_1x9
      (c_0_1_1x10)))))))))))

theorem c_0_2_0x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 0])).drop 0).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 0])).drop 22).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 0])).drop 42).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 0])).drop 64).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 0]) = false :=
  node_of_kids (specL 1 7) [0, 2, 0] 6
    (any_drop_split _ _ 0 22 c_0_2_0x0
      (any_drop_split _ _ 22 20 c_0_2_0x1
      (any_drop_split _ _ 42 22 c_0_2_0x2
      (c_0_2_0x3))))

theorem c_0_2_1x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 1])).drop 0).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 1])).drop 12).take 16).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 1])).drop 28).take 15).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 1])).drop 43).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 1])).drop 55).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x5 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 1])).drop 69).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 1]) = false :=
  node_of_kids (specL 1 7) [0, 2, 1] 6
    (any_drop_split _ _ 0 12 c_0_2_1x0
      (any_drop_split _ _ 12 16 c_0_2_1x1
      (any_drop_split _ _ 28 15 c_0_2_1x2
      (any_drop_split _ _ 43 12 c_0_2_1x3
      (any_drop_split _ _ 55 14 c_0_2_1x4
      (c_0_2_1x5))))))

theorem c_0_2_12x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 12])).drop 0).take 12).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 12])).drop 12).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 12])).drop 22).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 12])).drop 32).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 12]) = false :=
  node_of_kids (specL 1 7) [0, 2, 12] 6
    (any_drop_split _ _ 0 12 c_0_2_12x0
      (any_drop_split _ _ 12 10 c_0_2_12x1
      (any_drop_split _ _ 22 10 c_0_2_12x2
      (c_0_2_12x3))))

theorem c_0_2_8x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 8])).drop 0).take 20).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 8])).drop 20).take 22).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 8])).drop 42).take 21).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 8])).drop 63).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 8]) = false :=
  node_of_kids (specL 1 7) [0, 2, 8] 6
    (any_drop_split _ _ 0 20 c_0_2_8x0
      (any_drop_split _ _ 20 22 c_0_2_8x1
      (any_drop_split _ _ 42 21 c_0_2_8x2
      (c_0_2_8x3))))

theorem c_0_2_9x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 9])).drop 0).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 9])).drop 8).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 9])).drop 18).take 14).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 9])).drop 32).take 13).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 9])).drop 45).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x5 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 2, 9])).drop 53).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_2_9 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 2, 9]) = false :=
  node_of_kids (specL 1 7) [0, 2, 9] 6
    (any_drop_split _ _ 0 8 c_0_2_9x0
      (any_drop_split _ _ 8 10 c_0_2_9x1
      (any_drop_split _ _ 18 14 c_0_2_9x2
      (any_drop_split _ _ 32 13 c_0_2_9x3
      (any_drop_split _ _ 45 8 c_0_2_9x4
      (c_0_2_9x5))))))

theorem c_0_3_1x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 1])).drop 0).take 19).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 1])).drop 19).take 16).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 1])).drop 35).take 19).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x3 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 1])).drop 54).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 3, 1]) = false :=
  node_of_kids (specL 1 7) [0, 3, 1] 6
    (any_drop_split _ _ 0 19 c_0_3_1x0
      (any_drop_split _ _ 19 16 c_0_3_1x1
      (any_drop_split _ _ 35 19 c_0_3_1x2
      (c_0_3_1x3))))

theorem c_0_3_2x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 2])).drop 0).take 10).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 2])).drop 10).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 2])).drop 19).take 9).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 2])).drop 28).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x4 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 2])).drop 36).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 3, 2]) = false :=
  node_of_kids (specL 1 7) [0, 3, 2] 6
    (any_drop_split _ _ 0 10 c_0_3_2x0
      (any_drop_split _ _ 10 9 c_0_3_2x1
      (any_drop_split _ _ 19 9 c_0_3_2x2
      (any_drop_split _ _ 28 8 c_0_3_2x3
      (c_0_3_2x4)))))

theorem c_0_3_4x0 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 0).take 7).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 7).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 10).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x3 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 12).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x4 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 20).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x5 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 21).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x6 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 29).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x7 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 30).take 6).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x8 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 36).take 2).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x9 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 38).take 3).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x10 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 41).take 1).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x11 :
    (((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 42).take 8).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x12 :
    ((expand (specL 1 7) 3 (nodeAt (specL 1 7) [0, 3, 4])).drop 50).any (dfsOpt (specL 1 7) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 1 7) 7 3 (nodeAt (specL 1 7) [0, 3, 4]) = false :=
  node_of_kids (specL 1 7) [0, 3, 4] 6
    (any_drop_split _ _ 0 7 c_0_3_4x0
      (any_drop_split _ _ 7 3 c_0_3_4x1
      (any_drop_split _ _ 10 2 c_0_3_4x2
      (any_drop_split _ _ 12 8 c_0_3_4x3
      (any_drop_split _ _ 20 1 c_0_3_4x4
      (any_drop_split _ _ 21 8 c_0_3_4x5
      (any_drop_split _ _ 29 1 c_0_3_4x6
      (any_drop_split _ _ 30 6 c_0_3_4x7
      (any_drop_split _ _ 36 2 c_0_3_4x8
      (any_drop_split _ _ 38 3 c_0_3_4x9
      (any_drop_split _ _ 41 1 c_0_3_4x10
      (any_drop_split _ _ 42 8 c_0_3_4x11
      (c_0_3_4x12)))))))))))))

end Triple1All

end LineGram

end Conway99
