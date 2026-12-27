module

public import Conway99.LineSearch.Triple2FirstB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2First

open GramSearch

theorem c_0_0_1x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 1])).drop 0).take 24).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 1])).drop 24).take 21).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 1])).drop 45).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 1]) = false :=
  node_of_kids (specL 2 1) [0, 0, 1] 6
    (any_drop_split _ _ 0 24 c_0_0_1x0
      (any_drop_split _ _ 24 21 c_0_0_1x1
      (c_0_0_1x2)))

theorem c_0_0_10x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 10])).drop 0).take 20).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 10])).drop 20).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 10]) = false :=
  node_of_kids (specL 2 1) [0, 0, 10] 6
    (any_drop_split _ _ 0 20 c_0_0_10x0
      (c_0_0_10x1))

theorem c_0_0_11x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 11])).drop 0).take 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_11x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 11])).drop 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_11 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 11]) = false :=
  node_of_kids (specL 2 1) [0, 0, 11] 6
    (any_drop_split _ _ 0 26 c_0_0_11x0
      (c_0_0_11x1))

theorem c_0_0_12x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 12])).drop 0).take 18).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 12])).drop 18).take 18).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 12])).drop 36).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 12]) = false :=
  node_of_kids (specL 2 1) [0, 0, 12] 6
    (any_drop_split _ _ 0 18 c_0_0_12x0
      (any_drop_split _ _ 18 18 c_0_0_12x1
      (c_0_0_12x2)))

theorem c_0_0_13x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 13])).drop 0).take 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 13])).drop 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_13 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 13]) = false :=
  node_of_kids (specL 2 1) [0, 0, 13] 6
    (any_drop_split _ _ 0 22 c_0_0_13x0
      (c_0_0_13x1))

theorem c_0_0_20x0 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 20])).drop 0).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_20 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 20]) = false :=
  node_of_kids (specL 2 1) [0, 0, 20] 6
    (c_0_0_20x0)

theorem c_0_0_21x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 21])).drop 0).take 14).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_21x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 21])).drop 14).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_21 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 21]) = false :=
  node_of_kids (specL 2 1) [0, 0, 21] 6
    (any_drop_split _ _ 0 14 c_0_0_21x0
      (c_0_0_21x1))

theorem c_0_0_9x0 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 0, 9])).drop 0).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_9 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 0, 9]) = false :=
  node_of_kids (specL 2 1) [0, 0, 9] 6
    (c_0_0_9x0)

theorem c_0_1_0x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 0])).drop 0).take 28).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_0x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 0])).drop 28).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 0]) = false :=
  node_of_kids (specL 2 1) [0, 1, 0] 6
    (any_drop_split _ _ 0 28 c_0_1_0x0
      (c_0_1_0x1))

theorem c_0_1_10x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 10])).drop 0).take 18).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 10])).drop 18).take 16).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 10])).drop 34).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 10]) = false :=
  node_of_kids (specL 2 1) [0, 1, 10] 6
    (any_drop_split _ _ 0 18 c_0_1_10x0
      (any_drop_split _ _ 18 16 c_0_1_10x1
      (c_0_1_10x2)))

theorem c_0_1_13x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 13])).drop 0).take 13).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 13])).drop 13).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_13 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 13]) = false :=
  node_of_kids (specL 2 1) [0, 1, 13] 6
    (any_drop_split _ _ 0 13 c_0_1_13x0
      (c_0_1_13x1))

theorem c_0_1_3x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 3])).drop 0).take 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 3])).drop 26).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 3]) = false :=
  node_of_kids (specL 2 1) [0, 1, 3] 6
    (any_drop_split _ _ 0 26 c_0_1_3x0
      (c_0_1_3x1))

theorem c_0_1_9x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 9])).drop 0).take 14).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 1, 9])).drop 14).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 1, 9]) = false :=
  node_of_kids (specL 2 1) [0, 1, 9] 6
    (any_drop_split _ _ 0 14 c_0_1_9x0
      (c_0_1_9x1))

theorem c_0_2_0x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 0])).drop 0).take 17).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 0])).drop 17).take 9).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x2 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 0])).drop 26).take 10).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x3 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 2, 0])).drop 36).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 2, 0]) = false :=
  node_of_kids (specL 2 1) [0, 2, 0] 6
    (any_drop_split _ _ 0 17 c_0_2_0x0
      (any_drop_split _ _ 17 9 c_0_2_0x1
      (any_drop_split _ _ 26 10 c_0_2_0x2
      (c_0_2_0x3))))

theorem c_0_3_0x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 0])).drop 0).take 13).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_0x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 0])).drop 13).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_0 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 0]) = false :=
  node_of_kids (specL 2 1) [0, 3, 0] 6
    (any_drop_split _ _ 0 13 c_0_3_0x0
      (c_0_3_0x1))

theorem c_0_3_1x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 1])).drop 0).take 12).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 1])).drop 12).take 10).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 1])).drop 22).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 1]) = false :=
  node_of_kids (specL 2 1) [0, 3, 1] 6
    (any_drop_split _ _ 0 12 c_0_3_1x0
      (any_drop_split _ _ 12 10 c_0_3_1x1
      (c_0_3_1x2)))

theorem c_0_3_12x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 12])).drop 0).take 11).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_12x1 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 12])).drop 11).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_12 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 12]) = false :=
  node_of_kids (specL 2 1) [0, 3, 12] 6
    (any_drop_split _ _ 0 11 c_0_3_12x0
      (c_0_3_12x1))

theorem c_0_3_9x0 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 9])).drop 0).take 11).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_9x1 :
    (((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 9])).drop 11).take 14).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_9x2 :
    ((expand (specL 2 1) 3 (nodeAt (specL 2 1) [0, 3, 9])).drop 25).any (dfsOpt (specL 2 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_9 :
    dfsOpt (specL 2 1) 7 3 (nodeAt (specL 2 1) [0, 3, 9]) = false :=
  node_of_kids (specL 2 1) [0, 3, 9] 6
    (any_drop_split _ _ 0 11 c_0_3_9x0
      (any_drop_split _ _ 11 14 c_0_3_9x1
      (c_0_3_9x2)))

end Triple2First

end LineGram

end Conway99
