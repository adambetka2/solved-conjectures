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

theorem c_0_1_0x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 0])).drop 0).take 26).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 0])).drop 26).take 15).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 0])).drop 41).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 0])).drop 53).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 0]) = false :=
  node_of_kids (specL 2 0) [0, 1, 0] 6
    (any_drop_split _ _ 0 26 c_0_1_0x0
      (any_drop_split _ _ 26 15 c_0_1_0x1
      (any_drop_split _ _ 41 12 c_0_1_0x2
      (c_0_1_0x3))))

theorem c_0_1_5x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 5])).drop 0).take 23).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 5])).drop 23).take 16).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 5])).drop 39).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 5]) = false :=
  node_of_kids (specL 2 0) [0, 1, 5] 6
    (any_drop_split _ _ 0 23 c_0_1_5x0
      (any_drop_split _ _ 23 16 c_0_1_5x1
      (c_0_1_5x2)))

theorem c_0_1_6x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 6])).drop 0).take 14).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 6])).drop 14).take 17).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 6])).drop 31).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 6]) = false :=
  node_of_kids (specL 2 0) [0, 1, 6] 6
    (any_drop_split _ _ 0 14 c_0_1_6x0
      (any_drop_split _ _ 14 17 c_0_1_6x1
      (c_0_1_6x2)))

theorem c_0_1_9x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 9])).drop 0).take 20).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 9])).drop 20).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 9]) = false :=
  node_of_kids (specL 2 0) [0, 1, 9] 6
    (any_drop_split _ _ 0 20 c_0_1_9x0
      (c_0_1_9x1))

theorem c_0_2_0x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 0])).drop 0).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 0])).drop 12).take 14).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 0])).drop 26).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 2, 0]) = false :=
  node_of_kids (specL 2 0) [0, 2, 0] 6
    (any_drop_split _ _ 0 12 c_0_2_0x0
      (any_drop_split _ _ 12 14 c_0_2_0x1
      (c_0_2_0x2)))

theorem c_0_2_1x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 1])).drop 0).take 11).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 1])).drop 11).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 1])).drop 23).take 13).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x3 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 1])).drop 36).take 9).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x4 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 2, 1])).drop 45).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 2, 1]) = false :=
  node_of_kids (specL 2 0) [0, 2, 1] 6
    (any_drop_split _ _ 0 11 c_0_2_1x0
      (any_drop_split _ _ 11 12 c_0_2_1x1
      (any_drop_split _ _ 23 13 c_0_2_1x2
      (any_drop_split _ _ 36 9 c_0_2_1x3
      (c_0_2_1x4)))))

end Triple2None

end LineGram

end Conway99
