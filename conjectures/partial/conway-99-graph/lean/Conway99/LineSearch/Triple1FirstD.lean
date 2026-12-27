module

public import Conway99.LineSearch.Triple1FirstB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1First

open GramSearch

theorem c_0_0_0x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 0])).drop 0).take 16).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 0])).drop 16).take 10).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 0])).drop 26).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 0]) = false :=
  node_of_kids (specL 1 1) [0, 0, 0] 6
    (any_drop_split _ _ 0 16 c_0_0_0x0
      (any_drop_split _ _ 16 10 c_0_0_0x1
      (c_0_0_0x2)))

theorem c_0_0_3x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 3])).drop 0).take 11).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 3])).drop 11).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 3])).drop 12).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 3]) = false :=
  node_of_kids (specL 1 1) [0, 0, 3] 6
    (any_drop_split _ _ 0 11 c_0_0_3x0
      (any_drop_split _ _ 11 1 c_0_0_3x1
      (c_0_0_3x2)))

theorem c_0_0_7x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 7])).drop 0).take 22).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_7x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 7])).drop 22).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_7 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 7]) = false :=
  node_of_kids (specL 1 1) [0, 0, 7] 6
    (any_drop_split _ _ 0 22 c_0_0_7x0
      (c_0_0_7x1))

theorem c_0_0_9x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 9])).drop 0).take 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 9])).drop 15).take 13).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_9x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 9])).drop 28).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_9 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 9]) = false :=
  node_of_kids (specL 1 1) [0, 0, 9] 6
    (any_drop_split _ _ 0 15 c_0_0_9x0
      (any_drop_split _ _ 15 13 c_0_0_9x1
      (c_0_0_9x2)))

theorem c_0_1_0x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 0).take 8).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 8).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 11).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x3 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 14).take 7).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x4 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 21).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x5 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 26).take 2).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x6 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 28).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x7 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 29).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x8 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 32).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x9 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 36).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x10 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 42).take 2).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x11 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 44).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x12 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 48).take 2).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x13 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 0])).drop 50).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 0]) = false :=
  node_of_kids (specL 1 1) [0, 1, 0] 6
    (any_drop_split _ _ 0 8 c_0_1_0x0
      (any_drop_split _ _ 8 3 c_0_1_0x1
      (any_drop_split _ _ 11 3 c_0_1_0x2
      (any_drop_split _ _ 14 7 c_0_1_0x3
      (any_drop_split _ _ 21 5 c_0_1_0x4
      (any_drop_split _ _ 26 2 c_0_1_0x5
      (any_drop_split _ _ 28 1 c_0_1_0x6
      (any_drop_split _ _ 29 3 c_0_1_0x7
      (any_drop_split _ _ 32 4 c_0_1_0x8
      (any_drop_split _ _ 36 6 c_0_1_0x9
      (any_drop_split _ _ 42 2 c_0_1_0x10
      (any_drop_split _ _ 44 4 c_0_1_0x11
      (any_drop_split _ _ 48 2 c_0_1_0x12
      (c_0_1_0x13))))))))))))))

theorem c_0_1_11x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 11])).drop 0).take 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_11x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 11])).drop 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_11 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 11]) = false :=
  node_of_kids (specL 1 1) [0, 1, 11] 6
    (any_drop_split _ _ 0 19 c_0_1_11x0
      (c_0_1_11x1))

theorem c_0_1_12x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 12])).drop 0).take 26).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 12])).drop 26).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 12]) = false :=
  node_of_kids (specL 1 1) [0, 1, 12] 6
    (any_drop_split _ _ 0 26 c_0_1_12x0
      (c_0_1_12x1))

theorem c_0_1_9x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 9])).drop 0).take 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 9])).drop 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 9]) = false :=
  node_of_kids (specL 1 1) [0, 1, 9] 6
    (any_drop_split _ _ 0 29 c_0_1_9x0
      (c_0_1_9x1))

theorem c_0_2_0x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 0])).drop 0).take 30).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 0])).drop 30).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 0]) = false :=
  node_of_kids (specL 1 1) [0, 2, 0] 6
    (any_drop_split _ _ 0 30 c_0_2_0x0
      (c_0_2_0x1))

theorem c_0_2_1x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 1])).drop 0).take 14).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 1])).drop 14).take 15).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 1])).drop 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 1]) = false :=
  node_of_kids (specL 1 1) [0, 2, 1] 6
    (any_drop_split _ _ 0 14 c_0_2_1x0
      (any_drop_split _ _ 14 15 c_0_2_1x1
      (c_0_2_1x2)))

theorem c_0_2_3x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 3])).drop 0).take 12).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 3])).drop 12).take 12).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 3])).drop 24).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 3]) = false :=
  node_of_kids (specL 1 1) [0, 2, 3] 6
    (any_drop_split _ _ 0 12 c_0_2_3x0
      (any_drop_split _ _ 12 12 c_0_2_3x1
      (c_0_2_3x2)))

theorem c_0_2_9x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 9])).drop 0).take 7).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 9])).drop 7).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 9])).drop 11).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x3 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 9])).drop 16).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x4 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 9])).drop 22).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x5 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 9])).drop 28).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_9x6 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 9])).drop 32).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_9 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 9]) = false :=
  node_of_kids (specL 1 1) [0, 2, 9] 6
    (any_drop_split _ _ 0 7 c_0_2_9x0
      (any_drop_split _ _ 7 4 c_0_2_9x1
      (any_drop_split _ _ 11 5 c_0_2_9x2
      (any_drop_split _ _ 16 6 c_0_2_9x3
      (any_drop_split _ _ 22 6 c_0_2_9x4
      (any_drop_split _ _ 28 4 c_0_2_9x5
      (c_0_2_9x6)))))))

theorem c_0_3_5x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 5])).drop 0).take 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 5])).drop 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 3, 5]) = false :=
  node_of_kids (specL 1 1) [0, 3, 5] 6
    (any_drop_split _ _ 0 19 c_0_3_5x0
      (c_0_3_5x1))

end Triple1First

end LineGram

end Conway99
