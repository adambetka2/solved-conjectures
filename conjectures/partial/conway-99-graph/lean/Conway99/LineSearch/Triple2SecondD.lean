module

public import Conway99.LineSearch.Triple2SecondB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2Second

open GramSearch

theorem c_0_0_3x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 3])).drop 0).take 7).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 3])).drop 7).take 7).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 3])).drop 14).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 3]) = false :=
  node_of_kids (specL 2 2) [0, 0, 3] 6
    (any_drop_split _ _ 0 7 c_0_0_3x0
      (any_drop_split _ _ 7 7 c_0_0_3x1
      (c_0_0_3x2)))

theorem c_0_0_7x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 7])).drop 0).take 18).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 7])).drop 18).take 20).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 0, 7])).drop 38).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 0, 7]) = false :=
  node_of_kids (specL 2 2) [0, 0, 7] 6
    (any_drop_split _ _ 0 18 c_0_0_7x0
      (any_drop_split _ _ 18 20 c_0_0_7x1
      (c_0_0_7x2)))

theorem c_0_1_1x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 1])).drop 0).take 24).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 1])).drop 24).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 1])).drop 47).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 1])).drop 68).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 1]) = false :=
  node_of_kids (specL 2 2) [0, 1, 1] 6
    (any_drop_split _ _ 0 24 c_0_1_1x0
      (any_drop_split _ _ 24 23 c_0_1_1x1
      (any_drop_split _ _ 47 21 c_0_1_1x2
      (c_0_1_1x3))))

theorem c_0_1_15x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 15])).drop 0).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_15x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 15])).drop 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_15 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 15]) = false :=
  node_of_kids (specL 2 2) [0, 1, 15] 6
    (any_drop_split _ _ 0 21 c_0_1_15x0
      (c_0_1_15x1))

theorem c_0_1_6x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 6])).drop 0).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 6])).drop 21).take 22).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 6])).drop 43).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 1, 6])).drop 66).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 1, 6]) = false :=
  node_of_kids (specL 2 2) [0, 1, 6] 6
    (any_drop_split _ _ 0 21 c_0_1_6x0
      (any_drop_split _ _ 21 22 c_0_1_6x1
      (any_drop_split _ _ 43 23 c_0_1_6x2
      (c_0_1_6x3))))

theorem c_0_2_1x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 1])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 1])).drop 19).take 12).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 1])).drop 31).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 1])).drop 50).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 1])).drop 69).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 1]) = false :=
  node_of_kids (specL 2 2) [0, 2, 1] 6
    (any_drop_split _ _ 0 19 c_0_2_1x0
      (any_drop_split _ _ 19 12 c_0_2_1x1
      (any_drop_split _ _ 31 19 c_0_2_1x2
      (any_drop_split _ _ 50 19 c_0_2_1x3
      (c_0_2_1x4)))))

theorem c_0_2_10x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 10])).drop 0).take 23).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 10])).drop 23).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_10x2 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 10])).drop 42).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 10]) = false :=
  node_of_kids (specL 2 2) [0, 2, 10] 6
    (any_drop_split _ _ 0 23 c_0_2_10x0
      (any_drop_split _ _ 23 19 c_0_2_10x1
      (c_0_2_10x2)))

theorem c_0_2_5x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 5])).drop 0).take 13).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 5])).drop 13).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 5])).drop 34).take 20).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 5])).drop 54).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 5]) = false :=
  node_of_kids (specL 2 2) [0, 2, 5] 6
    (any_drop_split _ _ 0 13 c_0_2_5x0
      (any_drop_split _ _ 13 21 c_0_2_5x1
      (any_drop_split _ _ 34 20 c_0_2_5x2
      (c_0_2_5x3))))

theorem c_0_2_6x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 6])).drop 0).take 21).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x1 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 6])).drop 21).take 16).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 6])).drop 37).take 15).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_6x3 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 2, 6])).drop 52).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 2, 6]) = false :=
  node_of_kids (specL 2 2) [0, 2, 6] 6
    (any_drop_split _ _ 0 21 c_0_2_6x0
      (any_drop_split _ _ 21 16 c_0_2_6x1
      (any_drop_split _ _ 37 15 c_0_2_6x2
      (c_0_2_6x3))))

theorem c_0_3_2x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 2])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 2])).drop 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 3, 2]) = false :=
  node_of_kids (specL 2 2) [0, 3, 2] 6
    (any_drop_split _ _ 0 19 c_0_3_2x0
      (c_0_3_2x1))

theorem c_0_3_9x0 :
    (((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 9])).drop 0).take 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_9x1 :
    ((expand (specL 2 2) 3 (nodeAt (specL 2 2) [0, 3, 9])).drop 19).any (dfsOpt (specL 2 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_9 :
    dfsOpt (specL 2 2) 7 3 (nodeAt (specL 2 2) [0, 3, 9]) = false :=
  node_of_kids (specL 2 2) [0, 3, 9] 6
    (any_drop_split _ _ 0 19 c_0_3_9x0
      (c_0_3_9x1))

end Triple2Second

end LineGram

end Conway99
