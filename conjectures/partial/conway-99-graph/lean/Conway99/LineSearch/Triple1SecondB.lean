module

public import Conway99.LineSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1Second

open GramSearch

theorem c_0_0_1_50x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 1, 50])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_50x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 1, 50])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_0_1_50 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 0, 1, 50]) = false :=
  node_of_kids (specL 1 2) [0, 0, 1, 50] 5
    (any_drop_split _ _ 0 2 c_0_0_1_50x0
      (c_0_0_1_50x1))

theorem c_0_0_1_58x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 1, 58])).drop 0).take 1).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_58x1 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 1, 58])).drop 1).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_0_1_58x2 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 0, 1, 58])).drop 3).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_0_1_58 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 0, 1, 58]) = false :=
  node_of_kids (specL 1 2) [0, 0, 1, 58] 5
    (any_drop_split _ _ 0 1 c_0_0_1_58x0
      (any_drop_split _ _ 1 2 c_0_0_1_58x1
      (c_0_0_1_58x2)))

theorem c_0_0_1x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 0).take 19).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 19).take 15).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 34).take 1).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 35).take 3).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x4 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 38).take 3).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x5 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 41).take 9).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x7 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 51).take 7).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x9 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 59).take 11).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x10 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 70).take 1).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x11 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 71).take 2).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x12 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 73).take 3).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x13 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 76).take 4).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x14 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 80).take 6).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_1x15 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 1])).drop 86).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 1]) = false :=
  node_of_kids (specL 1 2) [0, 0, 1] 6
    (any_drop_split _ _ 0 19 c_0_0_1x0
      (any_drop_split _ _ 19 15 c_0_0_1x1
      (any_drop_split _ _ 34 1 c_0_0_1x2
      (any_drop_split _ _ 35 3 c_0_0_1x3
      (any_drop_split _ _ 38 3 c_0_0_1x4
      (any_drop_split _ _ 41 9 c_0_0_1x5
      (any_drop_split _ _ 50 1 (heavy_step (specL 1 2) [0, 0, 1] 50 6 n_0_0_1_50)
      (any_drop_split _ _ 51 7 c_0_0_1x7
      (any_drop_split _ _ 58 1 (heavy_step (specL 1 2) [0, 0, 1] 58 6 n_0_0_1_58)
      (any_drop_split _ _ 59 11 c_0_0_1x9
      (any_drop_split _ _ 70 1 c_0_0_1x10
      (any_drop_split _ _ 71 2 c_0_0_1x11
      (any_drop_split _ _ 73 3 c_0_0_1x12
      (any_drop_split _ _ 76 4 c_0_0_1x13
      (any_drop_split _ _ 80 6 c_0_0_1x14
      (c_0_0_1x15))))))))))))))))

theorem c_0_0_13x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 13])).drop 0).take 27).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 13])).drop 27).take 19).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_13x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 13])).drop 46).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_13 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 13]) = false :=
  node_of_kids (specL 1 2) [0, 0, 13] 6
    (any_drop_split _ _ 0 27 c_0_0_13x0
      (any_drop_split _ _ 27 19 c_0_0_13x1
      (c_0_0_13x2)))

theorem c_0_0_3x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 3])).drop 0).take 16).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 3])).drop 16).take 20).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 3])).drop 36).take 13).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_3x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 3])).drop 49).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 3]) = false :=
  node_of_kids (specL 1 2) [0, 0, 3] 6
    (any_drop_split _ _ 0 16 c_0_0_3x0
      (any_drop_split _ _ 16 20 c_0_0_3x1
      (any_drop_split _ _ 36 13 c_0_0_3x2
      (c_0_0_3x3))))

theorem c_0_1_10x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 0).take 13).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 13).take 5).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 18).take 10).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 28).take 2).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x4 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 30).take 7).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x5 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 37).take 4).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x6 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 41).take 8).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x7 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 49).take 3).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x8 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 52).take 8).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_10x9 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 10])).drop 60).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 10]) = false :=
  node_of_kids (specL 1 2) [0, 1, 10] 6
    (any_drop_split _ _ 0 13 c_0_1_10x0
      (any_drop_split _ _ 13 5 c_0_1_10x1
      (any_drop_split _ _ 18 10 c_0_1_10x2
      (any_drop_split _ _ 28 2 c_0_1_10x3
      (any_drop_split _ _ 30 7 c_0_1_10x4
      (any_drop_split _ _ 37 4 c_0_1_10x5
      (any_drop_split _ _ 41 8 c_0_1_10x6
      (any_drop_split _ _ 49 3 c_0_1_10x7
      (any_drop_split _ _ 52 8 c_0_1_10x8
      (c_0_1_10x9))))))))))

theorem c_0_1_13x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 13])).drop 0).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 13])).drop 17).take 21).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 13])).drop 38).take 14).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_13x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 13])).drop 52).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_13 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 13]) = false :=
  node_of_kids (specL 1 2) [0, 1, 13] 6
    (any_drop_split _ _ 0 17 c_0_1_13x0
      (any_drop_split _ _ 17 21 c_0_1_13x1
      (any_drop_split _ _ 38 14 c_0_1_13x2
      (c_0_1_13x3))))

theorem c_0_1_4x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 4])).drop 0).take 42).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 4])).drop 42).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 4])).drop 59).take 14).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 4])).drop 73).take 6).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_4x4 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 4])).drop 79).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 4]) = false :=
  node_of_kids (specL 1 2) [0, 1, 4] 6
    (any_drop_split _ _ 0 42 c_0_1_4x0
      (any_drop_split _ _ 42 17 c_0_1_4x1
      (any_drop_split _ _ 59 14 c_0_1_4x2
      (any_drop_split _ _ 73 6 c_0_1_4x3
      (c_0_1_4x4)))))

theorem c_0_1_9x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 9])).drop 0).take 42).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 9])).drop 42).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 9]) = false :=
  node_of_kids (specL 1 2) [0, 1, 9] 6
    (any_drop_split _ _ 0 42 c_0_1_9x0
      (c_0_1_9x1))

theorem c_0_2_2x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 2])).drop 0).take 36).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 2])).drop 36).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 2]) = false :=
  node_of_kids (specL 1 2) [0, 2, 2] 6
    (any_drop_split _ _ 0 36 c_0_2_2x0
      (c_0_2_2x1))

theorem c_0_2_3x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 3])).drop 0).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 3])).drop 17).take 6).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 3])).drop 23).take 16).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_3x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 3])).drop 39).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 3]) = false :=
  node_of_kids (specL 1 2) [0, 2, 3] 6
    (any_drop_split _ _ 0 17 c_0_2_3x0
      (any_drop_split _ _ 17 6 c_0_2_3x1
      (any_drop_split _ _ 23 16 c_0_2_3x2
      (c_0_2_3x3))))

theorem c_0_2_4x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 4])).drop 0).take 30).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 4])).drop 30).take 23).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 4])).drop 53).take 19).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_4x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 4])).drop 72).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_4 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 4]) = false :=
  node_of_kids (specL 1 2) [0, 2, 4] 6
    (any_drop_split _ _ 0 30 c_0_2_4x0
      (any_drop_split _ _ 30 23 c_0_2_4x1
      (any_drop_split _ _ 53 19 c_0_2_4x2
      (c_0_2_4x3))))

theorem c_0_2_7x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 7])).drop 0).take 29).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 7])).drop 29).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 7]) = false :=
  node_of_kids (specL 1 2) [0, 2, 7] 6
    (any_drop_split _ _ 0 29 c_0_2_7x0
      (c_0_2_7x1))

theorem c_0_3_3x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 3])).drop 0).take 25).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 3])).drop 25).take 22).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_3x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 3])).drop 47).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_3 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 3, 3]) = false :=
  node_of_kids (specL 1 2) [0, 3, 3] 6
    (any_drop_split _ _ 0 25 c_0_3_3x0
      (any_drop_split _ _ 25 22 c_0_3_3x1
      (c_0_3_3x2)))

end Triple1Second

end LineGram

end Conway99
