module

public import Conway99.LineSearch.Triple2NoneA

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2None

open GramSearch

theorem c_0_0_1x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 1])).drop 0).take 23).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 1])).drop 23).take 18).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 1])).drop 41).take 16).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 1])).drop 57).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 1]) = false :=
  node_of_kids (specL 2 0) [0, 0, 1] 6
    (any_drop_split _ _ 0 23 c_0_0_1x0
      (any_drop_split _ _ 23 18 c_0_0_1x1
      (any_drop_split _ _ 41 16 c_0_0_1x2
      (c_0_0_1x3))))

theorem c_0_0_9x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 9])).drop 0).take 21).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x1 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 9])).drop 21).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_9 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 9]) = false :=
  node_of_kids (specL 2 0) [0, 0, 9] 6
    (any_drop_split _ _ 0 21 c_0_0_9x0
      (c_0_0_9x1))

theorem c_0_1_4x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 4])).drop 0).take 9).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 4])).drop 9).take 22).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 4])).drop 31).take 13).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 4])).drop 44).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 4]) = false :=
  node_of_kids (specL 2 0) [0, 1, 4] 6
    (any_drop_split _ _ 0 9 c_0_1_4x0
      (any_drop_split _ _ 9 22 c_0_1_4x1
      (any_drop_split _ _ 31 13 c_0_1_4x2
      (c_0_1_4x3))))

theorem c_0_2_4x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 4])).drop 0).take 10).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 4])).drop 10).take 18).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 4])).drop 28).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x3 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 4])).drop 40).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_4 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 2, 4]) = false :=
  node_of_kids (specL 2 0) [0, 2, 4] 6
    (any_drop_split _ _ 0 10 c_0_2_4x0
      (any_drop_split _ _ 10 18 c_0_2_4x1
      (any_drop_split _ _ 28 12 c_0_2_4x2
      (c_0_2_4x3))))

theorem c_0_2_5x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 5])).drop 0).take 19).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 5])).drop 19).take 19).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 5])).drop 38).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 2, 5]) = false :=
  node_of_kids (specL 2 0) [0, 2, 5] 6
    (any_drop_split _ _ 0 19 c_0_2_5x0
      (any_drop_split _ _ 19 19 c_0_2_5x1
      (c_0_2_5x2)))

theorem c_0_2_7x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 7])).drop 0).take 21).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 7])).drop 21).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 2, 7]) = false :=
  node_of_kids (specL 2 0) [0, 2, 7] 6
    (any_drop_split _ _ 0 21 c_0_2_7x0
      (c_0_2_7x1))

end Triple2None

end LineGram

end Conway99
