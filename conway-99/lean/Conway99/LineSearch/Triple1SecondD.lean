module

public import Conway99.LineSearch.Triple1SecondB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1Second

open GramSearch

theorem c_0_1_0_38x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 0, 38])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_0_38x1 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 0, 38])).drop 2).take 1).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_0_38x2 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 0, 38])).drop 3).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_1_0_38 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 1, 0, 38]) = false :=
  node_of_kids (specL 1 2) [0, 1, 0, 38] 5
    (any_drop_split _ _ 0 2 c_0_1_0_38x0
      (any_drop_split _ _ 2 1 c_0_1_0_38x1
      (c_0_1_0_38x2)))

theorem c_0_1_0_70x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 0, 70])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_0_70x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 0, 70])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_1_0_70 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 1, 0, 70]) = false :=
  node_of_kids (specL 1 2) [0, 1, 0, 70] 5
    (any_drop_split _ _ 0 2 c_0_1_0_70x0
      (c_0_1_0_70x1))

theorem c_0_0_14x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 14])).drop 0).take 20).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 14])).drop 20).take 12).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 14])).drop 32).take 10).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_14x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 14])).drop 42).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_14 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 14]) = false :=
  node_of_kids (specL 1 2) [0, 0, 14] 6
    (any_drop_split _ _ 0 20 c_0_0_14x0
      (any_drop_split _ _ 20 12 c_0_0_14x1
      (any_drop_split _ _ 32 10 c_0_0_14x2
      (c_0_0_14x3))))

theorem c_0_0_8x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 8])).drop 0).take 45).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 8])).drop 45).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 8]) = false :=
  node_of_kids (specL 1 2) [0, 0, 8] 6
    (any_drop_split _ _ 0 45 c_0_0_8x0
      (c_0_0_8x1))

theorem c_0_0_9x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 9])).drop 0).take 33).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 9])).drop 33).take 14).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 9])).drop 47).take 24).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 9])).drop 71).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_9 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 9]) = false :=
  node_of_kids (specL 1 2) [0, 0, 9] 6
    (any_drop_split _ _ 0 33 c_0_0_9x0
      (any_drop_split _ _ 33 14 c_0_0_9x1
      (any_drop_split _ _ 47 24 c_0_0_9x2
      (c_0_0_9x3))))

theorem c_0_1_0x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 0).take 15).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 15).take 10).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 25).take 9).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 34).take 4).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x5 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 39).take 12).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x6 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 51).take 7).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x7 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 58).take 5).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x8 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 63).take 7).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x10 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 71).take 6).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x11 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 77).take 5).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x12 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 82).take 4).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x13 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 0])).drop 86).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 0]) = false :=
  node_of_kids (specL 1 2) [0, 1, 0] 6
    (any_drop_split _ _ 0 15 c_0_1_0x0
      (any_drop_split _ _ 15 10 c_0_1_0x1
      (any_drop_split _ _ 25 9 c_0_1_0x2
      (any_drop_split _ _ 34 4 c_0_1_0x3
      (any_drop_split _ _ 38 1 (heavy_step (specL 1 2) [0, 1, 0] 38 6 n_0_1_0_38)
      (any_drop_split _ _ 39 12 c_0_1_0x5
      (any_drop_split _ _ 51 7 c_0_1_0x6
      (any_drop_split _ _ 58 5 c_0_1_0x7
      (any_drop_split _ _ 63 7 c_0_1_0x8
      (any_drop_split _ _ 70 1 (heavy_step (specL 1 2) [0, 1, 0] 70 6 n_0_1_0_70)
      (any_drop_split _ _ 71 6 c_0_1_0x10
      (any_drop_split _ _ 77 5 c_0_1_0x11
      (any_drop_split _ _ 82 4 c_0_1_0x12
      (c_0_1_0x13))))))))))))))

theorem c_0_1_11x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 11])).drop 0).take 31).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 11])).drop 31).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 11]) = false :=
  node_of_kids (specL 1 2) [0, 1, 11] 6
    (any_drop_split _ _ 0 31 c_0_1_11x0
      (c_0_1_11x1))

theorem c_0_1_12x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 12])).drop 0).take 27).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 12])).drop 27).take 22).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 12])).drop 49).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 12]) = false :=
  node_of_kids (specL 1 2) [0, 1, 12] 6
    (any_drop_split _ _ 0 27 c_0_1_12x0
      (any_drop_split _ _ 27 22 c_0_1_12x1
      (c_0_1_12x2)))

theorem c_0_1_7x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 7])).drop 0).take 18).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 7])).drop 18).take 16).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_7x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 7])).drop 34).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 7]) = false :=
  node_of_kids (specL 1 2) [0, 1, 7] 6
    (any_drop_split _ _ 0 18 c_0_1_7x0
      (any_drop_split _ _ 18 16 c_0_1_7x1
      (c_0_1_7x2)))

theorem c_0_2_1x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 1])).drop 0).take 29).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 1])).drop 29).take 26).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 1])).drop 55).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 1])).drop 72).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 1]) = false :=
  node_of_kids (specL 1 2) [0, 2, 1] 6
    (any_drop_split _ _ 0 29 c_0_2_1x0
      (any_drop_split _ _ 29 26 c_0_2_1x1
      (any_drop_split _ _ 55 17 c_0_2_1x2
      (c_0_2_1x3))))

theorem c_0_2_10x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 10])).drop 0).take 19).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 10])).drop 19).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 10])).drop 36).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 10]) = false :=
  node_of_kids (specL 1 2) [0, 2, 10] 6
    (any_drop_split _ _ 0 19 c_0_2_10x0
      (any_drop_split _ _ 19 17 c_0_2_10x1
      (c_0_2_10x2)))

theorem c_0_2_12x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 12])).drop 0).take 26).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 12])).drop 26).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 12]) = false :=
  node_of_kids (specL 1 2) [0, 2, 12] 6
    (any_drop_split _ _ 0 26 c_0_2_12x0
      (c_0_2_12x1))

theorem c_0_2_5x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 5])).drop 0).take 42).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 5])).drop 42).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 5]) = false :=
  node_of_kids (specL 1 2) [0, 2, 5] 6
    (any_drop_split _ _ 0 42 c_0_2_5x0
      (c_0_2_5x1))

theorem c_0_2_9x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 0).take 25).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 25).take 5).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 30).take 6).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 36).take 1).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x4 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 37).take 7).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x5 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 44).take 8).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x6 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 52).take 5).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x7 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 57).take 3).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x8 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 9])).drop 60).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_9 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 9]) = false :=
  node_of_kids (specL 1 2) [0, 2, 9] 6
    (any_drop_split _ _ 0 25 c_0_2_9x0
      (any_drop_split _ _ 25 5 c_0_2_9x1
      (any_drop_split _ _ 30 6 c_0_2_9x2
      (any_drop_split _ _ 36 1 c_0_2_9x3
      (any_drop_split _ _ 37 7 c_0_2_9x4
      (any_drop_split _ _ 44 8 c_0_2_9x5
      (any_drop_split _ _ 52 5 c_0_2_9x6
      (any_drop_split _ _ 57 3 c_0_2_9x7
      (c_0_2_9x8)))))))))

theorem c_0_3_6x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 6])).drop 0).take 18).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 6])).drop 18).take 14).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 6])).drop 32).take 12).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_6x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 6])).drop 44).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 3, 6]) = false :=
  node_of_kids (specL 1 2) [0, 3, 6] 6
    (any_drop_split _ _ 0 18 c_0_3_6x0
      (any_drop_split _ _ 18 14 c_0_3_6x1
      (any_drop_split _ _ 32 12 c_0_3_6x2
      (c_0_3_6x3))))

end Triple1Second

end LineGram

end Conway99
