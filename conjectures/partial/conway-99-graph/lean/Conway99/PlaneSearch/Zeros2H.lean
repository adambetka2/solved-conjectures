module

public import Conway99.PlaneSearch.Zeros2F

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros2

open GramSearch

theorem c_0_0_0_0_3_43x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 3, 43])).drop 0).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_43x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 3, 43])).drop 17).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_43x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 3, 43])).drop 34).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_43 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 3, 43]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 3, 43] 4
    (any_drop_split _ _ 0 17 c_0_0_0_0_3_43x0
      (any_drop_split _ _ 17 17 c_0_0_0_0_3_43x1
      (c_0_0_0_0_3_43x2)))

theorem c_0_0_0_0_8_45x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 8, 45])).drop 0).take 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_8_45x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 8, 45])).drop 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_8_45 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 8, 45]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 8, 45] 4
    (any_drop_split _ _ 0 23 c_0_0_0_0_8_45x0
      (c_0_0_0_0_8_45x1))

theorem c_0_0_0_0_9_36x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 9, 36])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_9_36x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 9, 36])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_9_36 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 9, 36]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 9, 36] 4
    (any_drop_split _ _ 0 12 c_0_0_0_0_9_36x0
      (c_0_0_0_0_9_36x1))

theorem c_0_0_0_1_2_14x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 2, 14])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_2_14x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 2, 14])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_2_14 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 2, 14]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 2, 14] 4
    (any_drop_split _ _ 0 21 c_0_0_0_1_2_14x0
      (c_0_0_0_1_2_14x1))

theorem c_0_0_0_2_10_44x0 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 10, 44])).drop 0).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_10_44 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 10, 44]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 10, 44] 4
    (c_0_0_0_2_10_44x0)

theorem c_0_0_0_3_10_48x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 10, 48])).drop 0).take 26).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_10_48x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 10, 48])).drop 26).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_10_48 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 10, 48]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 10, 48] 4
    (any_drop_split _ _ 0 26 c_0_0_0_3_10_48x0
      (c_0_0_0_3_10_48x1))

theorem c_0_0_0_3_2_69x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 2, 69])).drop 0).take 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_2_69x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 2, 69])).drop 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_2_69 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 2, 69]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 2, 69] 4
    (any_drop_split _ _ 0 24 c_0_0_0_3_2_69x0
      (c_0_0_0_3_2_69x1))

theorem c_0_0_0_0_3x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 0).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 1).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 7).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 12).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 18).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 25).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 34).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 38).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 41).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 44).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 51).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 57).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x13 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3])).drop 64).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_3 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 3]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 3] 5
    (any_drop_split _ _ 0 1 c_0_0_0_0_3x0
      (any_drop_split _ _ 1 6 c_0_0_0_0_3x1
      (any_drop_split _ _ 7 5 c_0_0_0_0_3x2
      (any_drop_split _ _ 12 6 c_0_0_0_0_3x3
      (any_drop_split _ _ 18 7 c_0_0_0_0_3x4
      (any_drop_split _ _ 25 9 c_0_0_0_0_3x5
      (any_drop_split _ _ 34 4 c_0_0_0_0_3x6
      (any_drop_split _ _ 38 3 c_0_0_0_0_3x7
      (any_drop_split _ _ 41 2 c_0_0_0_0_3x8
      (any_drop_split _ _ 43 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 3] 43 5 n_0_0_0_0_3_43)
      (any_drop_split _ _ 44 7 c_0_0_0_0_3x10
      (any_drop_split _ _ 51 6 c_0_0_0_0_3x11
      (any_drop_split _ _ 57 7 c_0_0_0_0_3x12
      (c_0_0_0_0_3x13))))))))))))))

theorem c_0_0_0_0_5x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 4).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 9).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 12).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 14).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 19).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 20).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 26).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 33).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 40).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 44).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 48).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 51).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 55).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 61).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 69).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 74).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 82).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 84).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 85).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_5x20 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5])).drop 88).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_5 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 5]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 5] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_5x0
      (any_drop_split _ _ 4 5 c_0_0_0_0_5x1
      (any_drop_split _ _ 9 3 c_0_0_0_0_5x2
      (any_drop_split _ _ 12 2 c_0_0_0_0_5x3
      (any_drop_split _ _ 14 5 c_0_0_0_0_5x4
      (any_drop_split _ _ 19 1 c_0_0_0_0_5x5
      (any_drop_split _ _ 20 6 c_0_0_0_0_5x6
      (any_drop_split _ _ 26 7 c_0_0_0_0_5x7
      (any_drop_split _ _ 33 7 c_0_0_0_0_5x8
      (any_drop_split _ _ 40 4 c_0_0_0_0_5x9
      (any_drop_split _ _ 44 4 c_0_0_0_0_5x10
      (any_drop_split _ _ 48 3 c_0_0_0_0_5x11
      (any_drop_split _ _ 51 4 c_0_0_0_0_5x12
      (any_drop_split _ _ 55 6 c_0_0_0_0_5x13
      (any_drop_split _ _ 61 8 c_0_0_0_0_5x14
      (any_drop_split _ _ 69 5 c_0_0_0_0_5x15
      (any_drop_split _ _ 74 8 c_0_0_0_0_5x16
      (any_drop_split _ _ 82 2 c_0_0_0_0_5x17
      (any_drop_split _ _ 84 1 c_0_0_0_0_5x18
      (any_drop_split _ _ 85 3 c_0_0_0_0_5x19
      (c_0_0_0_0_5x20)))))))))))))))))))))

theorem c_0_0_0_0_8x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 0).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 5).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 12).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 20).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 26).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 33).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 39).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 46).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 52).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 59).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_8x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8])).drop 64).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_8 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 8]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 8] 5
    (any_drop_split _ _ 0 5 c_0_0_0_0_8x0
      (any_drop_split _ _ 5 7 c_0_0_0_0_8x1
      (any_drop_split _ _ 12 8 c_0_0_0_0_8x2
      (any_drop_split _ _ 20 6 c_0_0_0_0_8x3
      (any_drop_split _ _ 26 7 c_0_0_0_0_8x4
      (any_drop_split _ _ 33 6 c_0_0_0_0_8x5
      (any_drop_split _ _ 39 6 c_0_0_0_0_8x6
      (any_drop_split _ _ 45 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 8] 45 5 n_0_0_0_0_8_45)
      (any_drop_split _ _ 46 6 c_0_0_0_0_8x8
      (any_drop_split _ _ 52 7 c_0_0_0_0_8x9
      (any_drop_split _ _ 59 5 c_0_0_0_0_8x10
      (c_0_0_0_0_8x11))))))))))))

theorem c_0_0_0_0_9x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 0).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 3).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 6).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 8).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 10).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 14).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 18).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 20).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 23).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 25).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 30).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 35).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_9x13 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9])).drop 37).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_9 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 9]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 9] 5
    (any_drop_split _ _ 0 3 c_0_0_0_0_9x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_9x1
      (any_drop_split _ _ 6 2 c_0_0_0_0_9x2
      (any_drop_split _ _ 8 2 c_0_0_0_0_9x3
      (any_drop_split _ _ 10 4 c_0_0_0_0_9x4
      (any_drop_split _ _ 14 4 c_0_0_0_0_9x5
      (any_drop_split _ _ 18 2 c_0_0_0_0_9x6
      (any_drop_split _ _ 20 3 c_0_0_0_0_9x7
      (any_drop_split _ _ 23 2 c_0_0_0_0_9x8
      (any_drop_split _ _ 25 5 c_0_0_0_0_9x9
      (any_drop_split _ _ 30 5 c_0_0_0_0_9x10
      (any_drop_split _ _ 35 1 c_0_0_0_0_9x11
      (any_drop_split _ _ 36 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 9] 36 5 n_0_0_0_0_9_36)
      (c_0_0_0_0_9x13))))))))))))))

theorem c_0_0_0_1_1x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 0).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 9).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 17).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 25).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 32).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 39).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 48).take 10).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 58).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 65).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 72).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 81).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_1x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1])).drop 86).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_1 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 1]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 1] 5
    (any_drop_split _ _ 0 9 c_0_0_0_1_1x0
      (any_drop_split _ _ 9 8 c_0_0_0_1_1x1
      (any_drop_split _ _ 17 8 c_0_0_0_1_1x2
      (any_drop_split _ _ 25 7 c_0_0_0_1_1x3
      (any_drop_split _ _ 32 7 c_0_0_0_1_1x4
      (any_drop_split _ _ 39 9 c_0_0_0_1_1x5
      (any_drop_split _ _ 48 10 c_0_0_0_1_1x6
      (any_drop_split _ _ 58 7 c_0_0_0_1_1x7
      (any_drop_split _ _ 65 7 c_0_0_0_1_1x8
      (any_drop_split _ _ 72 9 c_0_0_0_1_1x9
      (any_drop_split _ _ 81 5 c_0_0_0_1_1x10
      (c_0_0_0_1_1x11))))))))))))

theorem c_0_0_0_1_2x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 2).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 5).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 13).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 15).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 21).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 26).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 31).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 38).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 42).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 47).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 54).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 56).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 60).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 64).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 67).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 73).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 80).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 84).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 89).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_2x21 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2])).drop 90).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_2 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 2] 5
    (any_drop_split _ _ 0 2 c_0_0_0_1_2x0
      (any_drop_split _ _ 2 3 c_0_0_0_1_2x1
      (any_drop_split _ _ 5 8 c_0_0_0_1_2x2
      (any_drop_split _ _ 13 1 c_0_0_0_1_2x3
      (any_drop_split _ _ 14 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 2] 14 5 n_0_0_0_1_2_14)
      (any_drop_split _ _ 15 6 c_0_0_0_1_2x5
      (any_drop_split _ _ 21 5 c_0_0_0_1_2x6
      (any_drop_split _ _ 26 5 c_0_0_0_1_2x7
      (any_drop_split _ _ 31 7 c_0_0_0_1_2x8
      (any_drop_split _ _ 38 4 c_0_0_0_1_2x9
      (any_drop_split _ _ 42 5 c_0_0_0_1_2x10
      (any_drop_split _ _ 47 7 c_0_0_0_1_2x11
      (any_drop_split _ _ 54 2 c_0_0_0_1_2x12
      (any_drop_split _ _ 56 4 c_0_0_0_1_2x13
      (any_drop_split _ _ 60 4 c_0_0_0_1_2x14
      (any_drop_split _ _ 64 3 c_0_0_0_1_2x15
      (any_drop_split _ _ 67 6 c_0_0_0_1_2x16
      (any_drop_split _ _ 73 7 c_0_0_0_1_2x17
      (any_drop_split _ _ 80 4 c_0_0_0_1_2x18
      (any_drop_split _ _ 84 5 c_0_0_0_1_2x19
      (any_drop_split _ _ 89 1 c_0_0_0_1_2x20
      (c_0_0_0_1_2x21))))))))))))))))))))))

theorem c_0_0_0_1_9x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9])).drop 0).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_9x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9])).drop 7).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_9x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9])).drop 13).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_9x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9])).drop 19).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_9x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9])).drop 26).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_9x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9])).drop 30).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_9x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9])).drop 34).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_9x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9])).drop 39).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_9 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 9]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 9] 5
    (any_drop_split _ _ 0 7 c_0_0_0_1_9x0
      (any_drop_split _ _ 7 6 c_0_0_0_1_9x1
      (any_drop_split _ _ 13 6 c_0_0_0_1_9x2
      (any_drop_split _ _ 19 7 c_0_0_0_1_9x3
      (any_drop_split _ _ 26 4 c_0_0_0_1_9x4
      (any_drop_split _ _ 30 4 c_0_0_0_1_9x5
      (any_drop_split _ _ 34 5 c_0_0_0_1_9x6
      (c_0_0_0_1_9x7))))))))

theorem c_0_0_0_2_10x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 4).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 6).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 12).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 13).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 20).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 24).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 28).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 32).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 35).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 39).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 43).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 45).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 48).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 51).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 55).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 58).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 59).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 63).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 65).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 70).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x22 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 76).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x23 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 80).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x24 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 86).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_10x25 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10])).drop 89).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_10 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 10]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 10] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_10x0
      (any_drop_split _ _ 4 2 c_0_0_0_2_10x1
      (any_drop_split _ _ 6 6 c_0_0_0_2_10x2
      (any_drop_split _ _ 12 1 c_0_0_0_2_10x3
      (any_drop_split _ _ 13 7 c_0_0_0_2_10x4
      (any_drop_split _ _ 20 4 c_0_0_0_2_10x5
      (any_drop_split _ _ 24 4 c_0_0_0_2_10x6
      (any_drop_split _ _ 28 4 c_0_0_0_2_10x7
      (any_drop_split _ _ 32 3 c_0_0_0_2_10x8
      (any_drop_split _ _ 35 4 c_0_0_0_2_10x9
      (any_drop_split _ _ 39 4 c_0_0_0_2_10x10
      (any_drop_split _ _ 43 1 c_0_0_0_2_10x11
      (any_drop_split _ _ 44 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 10] 44 5 n_0_0_0_2_10_44)
      (any_drop_split _ _ 45 3 c_0_0_0_2_10x13
      (any_drop_split _ _ 48 3 c_0_0_0_2_10x14
      (any_drop_split _ _ 51 4 c_0_0_0_2_10x15
      (any_drop_split _ _ 55 3 c_0_0_0_2_10x16
      (any_drop_split _ _ 58 1 c_0_0_0_2_10x17
      (any_drop_split _ _ 59 4 c_0_0_0_2_10x18
      (any_drop_split _ _ 63 2 c_0_0_0_2_10x19
      (any_drop_split _ _ 65 5 c_0_0_0_2_10x20
      (any_drop_split _ _ 70 6 c_0_0_0_2_10x21
      (any_drop_split _ _ 76 4 c_0_0_0_2_10x22
      (any_drop_split _ _ 80 6 c_0_0_0_2_10x23
      (any_drop_split _ _ 86 3 c_0_0_0_2_10x24
      (c_0_0_0_2_10x25))))))))))))))))))))))))))

theorem c_0_0_0_2_6x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 0).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 9).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 17).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 25).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 33).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 41).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 47).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 54).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 63).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 70).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 79).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 86).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_6x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6])).drop 90).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_6 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 6]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 6] 5
    (any_drop_split _ _ 0 9 c_0_0_0_2_6x0
      (any_drop_split _ _ 9 8 c_0_0_0_2_6x1
      (any_drop_split _ _ 17 8 c_0_0_0_2_6x2
      (any_drop_split _ _ 25 8 c_0_0_0_2_6x3
      (any_drop_split _ _ 33 8 c_0_0_0_2_6x4
      (any_drop_split _ _ 41 6 c_0_0_0_2_6x5
      (any_drop_split _ _ 47 7 c_0_0_0_2_6x6
      (any_drop_split _ _ 54 9 c_0_0_0_2_6x7
      (any_drop_split _ _ 63 7 c_0_0_0_2_6x8
      (any_drop_split _ _ 70 9 c_0_0_0_2_6x9
      (any_drop_split _ _ 79 7 c_0_0_0_2_6x10
      (any_drop_split _ _ 86 4 c_0_0_0_2_6x11
      (c_0_0_0_2_6x12)))))))))))))

theorem c_0_0_0_3_10x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 0).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_10x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 3).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_10x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 12).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_10x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 21).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_10x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 27).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_10x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 35).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_10x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 42).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_10x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 49).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_10x9 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10])).drop 57).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_10 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 10]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 10] 5
    (any_drop_split _ _ 0 3 c_0_0_0_3_10x0
      (any_drop_split _ _ 3 9 c_0_0_0_3_10x1
      (any_drop_split _ _ 12 9 c_0_0_0_3_10x2
      (any_drop_split _ _ 21 6 c_0_0_0_3_10x3
      (any_drop_split _ _ 27 8 c_0_0_0_3_10x4
      (any_drop_split _ _ 35 7 c_0_0_0_3_10x5
      (any_drop_split _ _ 42 6 c_0_0_0_3_10x6
      (any_drop_split _ _ 48 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 10] 48 5 n_0_0_0_3_10_48)
      (any_drop_split _ _ 49 8 c_0_0_0_3_10x8
      (c_0_0_0_3_10x9))))))))))

theorem c_0_0_0_3_2x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 0).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 5).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 11).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 20).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 26).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 31).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 39).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 43).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 49).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 56).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_2x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 62).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_3_2 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2])).drop 70).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_2 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 2] 5
    (any_drop_split _ _ 0 5 c_0_0_0_3_2x0
      (any_drop_split _ _ 5 6 c_0_0_0_3_2x1
      (any_drop_split _ _ 11 9 c_0_0_0_3_2x2
      (any_drop_split _ _ 20 6 c_0_0_0_3_2x3
      (any_drop_split _ _ 26 5 c_0_0_0_3_2x4
      (any_drop_split _ _ 31 8 c_0_0_0_3_2x5
      (any_drop_split _ _ 39 4 c_0_0_0_3_2x6
      (any_drop_split _ _ 43 6 c_0_0_0_3_2x7
      (any_drop_split _ _ 49 7 c_0_0_0_3_2x8
      (any_drop_split _ _ 56 6 c_0_0_0_3_2x9
      (any_drop_split _ _ 62 7 c_0_0_0_3_2x10
      (any_drop_split _ _ 69 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 2] 69 5 n_0_0_0_3_2_69)
      (t_0_0_0_3_2)))))))))))))

theorem c_0_0_0_4_2x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_2x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 4).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_2x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 8).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_2x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 14).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_2x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 19).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_2x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 26).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_2x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 31).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_2x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 36).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_2x8 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2])).drop 41).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_2 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_0_4_2x0
      (any_drop_split _ _ 4 4 c_0_0_0_4_2x1
      (any_drop_split _ _ 8 6 c_0_0_0_4_2x2
      (any_drop_split _ _ 14 5 c_0_0_0_4_2x3
      (any_drop_split _ _ 19 7 c_0_0_0_4_2x4
      (any_drop_split _ _ 26 5 c_0_0_0_4_2x5
      (any_drop_split _ _ 31 5 c_0_0_0_4_2x6
      (any_drop_split _ _ 36 5 c_0_0_0_4_2x7
      (c_0_0_0_4_2x8)))))))))

end Zeros2

end PlaneGram

end Conway99
