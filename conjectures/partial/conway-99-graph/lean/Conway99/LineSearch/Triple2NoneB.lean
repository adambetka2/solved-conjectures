module

public import Conway99.LineSearch.Triple1First

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2None

open GramSearch

theorem c_0_0_2x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 2])).drop 0).take 17).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 2])).drop 17).take 11).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 2])).drop 28).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 2]) = false :=
  node_of_kids (specL 2 0) [0, 0, 2] 6
    (any_drop_split _ _ 0 17 c_0_0_2x0
      (any_drop_split _ _ 17 11 c_0_0_2x1
      (c_0_0_2x2)))

theorem c_0_0_5x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 5])).drop 0).take 22).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 5])).drop 22).take 20).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 5])).drop 42).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 5]) = false :=
  node_of_kids (specL 2 0) [0, 0, 5] 6
    (any_drop_split _ _ 0 22 c_0_0_5x0
      (any_drop_split _ _ 22 20 c_0_0_5x1
      (c_0_0_5x2)))

theorem c_0_0_6x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 6])).drop 0).take 22).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_6x1 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 6])).drop 22).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_6 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 6]) = false :=
  node_of_kids (specL 2 0) [0, 0, 6] 6
    (any_drop_split _ _ 0 22 c_0_0_6x0
      (c_0_0_6x1))

theorem c_0_0_8x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 8])).drop 0).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 8])).drop 12).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 8])).drop 24).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_8x3 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 8])).drop 36).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_8 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 8]) = false :=
  node_of_kids (specL 2 0) [0, 0, 8] 6
    (any_drop_split _ _ 0 12 c_0_0_8x0
      (any_drop_split _ _ 12 12 c_0_0_8x1
      (any_drop_split _ _ 24 12 c_0_0_8x2
      (c_0_0_8x3))))

theorem c_0_1_1x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 1])).drop 0).take 14).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 1])).drop 14).take 16).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 1])).drop 30).take 13).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 1])).drop 43).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x4 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 1])).drop 55).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 1]) = false :=
  node_of_kids (specL 2 0) [0, 1, 1] 6
    (any_drop_split _ _ 0 14 c_0_1_1x0
      (any_drop_split _ _ 14 16 c_0_1_1x1
      (any_drop_split _ _ 30 13 c_0_1_1x2
      (any_drop_split _ _ 43 12 c_0_1_1x3
      (c_0_1_1x4)))))

theorem c_0_2_2x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 2])).drop 0).take 23).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 2])).drop 23).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 2, 2]) = false :=
  node_of_kids (specL 2 0) [0, 2, 2] 6
    (any_drop_split _ _ 0 23 c_0_2_2x0
      (c_0_2_2x1))

theorem c_0_2_8x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 8])).drop 0).take 14).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 8])).drop 14).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 2, 8]) = false :=
  node_of_kids (specL 2 0) [0, 2, 8] 6
    (any_drop_split _ _ 0 14 c_0_2_8x0
      (c_0_2_8x1))

end Triple2None

end LineGram

end Conway99
