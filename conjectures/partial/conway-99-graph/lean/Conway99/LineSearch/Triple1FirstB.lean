module

public import Conway99.LineSearch.Triple1None

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1First

open GramSearch

theorem c_0_0_1x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 0).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 3).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 7).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 11).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 15).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x5 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 18).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x6 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 22).take 9).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x7 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 31).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x8 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 36).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x9 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 41).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x10 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 42).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x11 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 47).take 2).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x12 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 1])).drop 49).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 1]) = false :=
  node_of_kids (specL 1 1) [0, 0, 1] 6
    (any_drop_split _ _ 0 3 c_0_0_1x0
      (any_drop_split _ _ 3 4 c_0_0_1x1
      (any_drop_split _ _ 7 4 c_0_0_1x2
      (any_drop_split _ _ 11 4 c_0_0_1x3
      (any_drop_split _ _ 15 3 c_0_0_1x4
      (any_drop_split _ _ 18 4 c_0_0_1x5
      (any_drop_split _ _ 22 9 c_0_0_1x6
      (any_drop_split _ _ 31 5 c_0_0_1x7
      (any_drop_split _ _ 36 5 c_0_0_1x8
      (any_drop_split _ _ 41 1 c_0_0_1x9
      (any_drop_split _ _ 42 5 c_0_0_1x10
      (any_drop_split _ _ 47 2 c_0_0_1x11
      (c_0_0_1x12)))))))))))))

theorem c_0_0_12x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 12])).drop 0).take 13).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 12])).drop 13).take 1).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 12])).drop 14).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 12]) = false :=
  node_of_kids (specL 1 1) [0, 0, 12] 6
    (any_drop_split _ _ 0 13 c_0_0_12x0
      (any_drop_split _ _ 13 1 c_0_0_12x1
      (c_0_0_12x2)))

theorem c_0_0_13x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 13])).drop 0).take 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 0, 13])).drop 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_0_13 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 0, 13]) = false :=
  node_of_kids (specL 1 1) [0, 0, 13] 6
    (any_drop_split _ _ 0 18 c_0_0_13x0
      (c_0_0_13x1))

theorem c_0_1_10x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 10])).drop 0).take 8).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 10])).drop 8).take 8).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 10])).drop 16).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x3 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 10])).drop 21).take 4).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x4 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 10])).drop 25).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x5 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 10])).drop 31).take 5).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x6 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 10])).drop 36).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 10]) = false :=
  node_of_kids (specL 1 1) [0, 1, 10] 6
    (any_drop_split _ _ 0 8 c_0_1_10x0
      (any_drop_split _ _ 8 8 c_0_1_10x1
      (any_drop_split _ _ 16 5 c_0_1_10x2
      (any_drop_split _ _ 21 4 c_0_1_10x3
      (any_drop_split _ _ 25 6 c_0_1_10x4
      (any_drop_split _ _ 31 5 c_0_1_10x5
      (c_0_1_10x6)))))))

theorem c_0_1_13x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 13])).drop 0).take 14).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 13])).drop 14).take 3).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 13])).drop 17).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_13 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 13]) = false :=
  node_of_kids (specL 1 1) [0, 1, 13] 6
    (any_drop_split _ _ 0 14 c_0_1_13x0
      (any_drop_split _ _ 14 3 c_0_1_13x1
      (c_0_1_13x2)))

theorem c_0_1_4x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 4])).drop 0).take 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 4])).drop 18).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 4])).drop 24).take 16).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 1, 4])).drop 40).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 1, 4]) = false :=
  node_of_kids (specL 1 1) [0, 1, 4] 6
    (any_drop_split _ _ 0 18 c_0_1_4x0
      (any_drop_split _ _ 18 6 c_0_1_4x1
      (any_drop_split _ _ 24 16 c_0_1_4x2
      (c_0_1_4x3))))

theorem c_0_2_11x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 11])).drop 0).take 14).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 11])).drop 14).take 6).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 11])).drop 20).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 11]) = false :=
  node_of_kids (specL 1 1) [0, 2, 11] 6
    (any_drop_split _ _ 0 14 c_0_2_11x0
      (any_drop_split _ _ 14 6 c_0_2_11x1
      (c_0_2_11x2)))

theorem c_0_2_2x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 2])).drop 0).take 26).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 2])).drop 26).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 2]) = false :=
  node_of_kids (specL 1 1) [0, 2, 2] 6
    (any_drop_split _ _ 0 26 c_0_2_2x0
      (c_0_2_2x1))

theorem c_0_2_4x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 4])).drop 0).take 21).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x1 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 4])).drop 21).take 11).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x2 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 4])).drop 32).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_4 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 4]) = false :=
  node_of_kids (specL 1 1) [0, 2, 4] 6
    (any_drop_split _ _ 0 21 c_0_2_4x0
      (any_drop_split _ _ 21 11 c_0_2_4x1
      (c_0_2_4x2)))

theorem c_0_2_5x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 5])).drop 0).take 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 5])).drop 29).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 5]) = false :=
  node_of_kids (specL 1 1) [0, 2, 5] 6
    (any_drop_split _ _ 0 29 c_0_2_5x0
      (c_0_2_5x1))

theorem c_0_2_7x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 7])).drop 0).take 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 2, 7])).drop 19).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 2, 7]) = false :=
  node_of_kids (specL 1 1) [0, 2, 7] 6
    (any_drop_split _ _ 0 19 c_0_2_7x0
      (c_0_2_7x1))

theorem c_0_3_1x0 :
    (((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 1])).drop 0).take 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem c_0_3_1x1 :
    ((expand (specL 1 1) 3 (nodeAt (specL 1 1) [0, 3, 1])).drop 18).any (dfsOpt (specL 1 1) 6 4) = false := by
  decide +kernel

theorem n_0_3_1 :
    dfsOpt (specL 1 1) 7 3 (nodeAt (specL 1 1) [0, 3, 1]) = false :=
  node_of_kids (specL 1 1) [0, 3, 1] 6
    (any_drop_split _ _ 0 18 c_0_3_1x0
      (c_0_3_1x1))

end Triple1First

end LineGram

end Conway99
