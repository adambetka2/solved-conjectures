module

public import Conway99.PlaneSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros4

open GramSearch

theorem c_0_0_0_0_0_0_10_10x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10, 10])).drop 0).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10_10x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10, 10])).drop 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_10_10 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10, 10]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 10, 10] 2
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_0_10_10x0
      (c_0_0_0_0_0_0_10_10x1))

theorem c_0_0_0_0_0_0_10_45x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10, 45])).drop 0).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10_45x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10, 45])).drop 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_10_45 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10, 45]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 10, 45] 2
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_0_10_45x0
      (c_0_0_0_0_0_0_10_45x1))

theorem c_0_0_0_0_0_1_0_4x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0, 4])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0_4x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0, 4])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_0_4 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0, 4]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 0, 4] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_1_0_4x0
      (c_0_0_0_0_0_1_0_4x1))

theorem c_0_0_0_0_0_1_17_58x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17, 58])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17_58x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17, 58])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17_58x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17, 58])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_17_58 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17, 58]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 17, 58] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_1_17_58x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_1_17_58x1
      (c_0_0_0_0_0_1_17_58x2)))

theorem c_0_0_0_0_0_1_8_30x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8, 30])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8_30x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8, 30])).drop 12).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8_30x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8, 30])).drop 25).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8_30x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8, 30])).drop 37).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_8_30 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8, 30]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 8, 30] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_1_8_30x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_0_1_8_30x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_0_1_8_30x2
      (c_0_0_0_0_0_1_8_30x3))))

theorem c_0_0_0_0_0_2_20_29x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20, 29])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20_29x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20, 29])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_20_29 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20, 29]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 20, 29] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_2_20_29x0
      (c_0_0_0_0_0_2_20_29x1))

theorem c_0_0_0_0_0_3_10_48x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10, 48])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10_48x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10, 48])).drop 13).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10_48x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10, 48])).drop 27).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_10_48 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10, 48]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 10, 48] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_10_48x0
      (any_drop_split _ _ 13 14 c_0_0_0_0_0_3_10_48x1
      (c_0_0_0_0_0_3_10_48x2)))

theorem c_0_0_0_0_0_3_4_68x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4, 68])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4_68x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4, 68])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4_68x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4, 68])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_4_68 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4, 68]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 4, 68] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_4_68x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_4_68x1
      (c_0_0_0_0_0_3_4_68x2)))

theorem c_0_0_0_0_0_3_5_69x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5, 69])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5_69x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5, 69])).drop 12).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5_69x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5, 69])).drop 25).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5_69x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5, 69])).drop 37).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_5_69 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5, 69]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 5, 69] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_3_5_69x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_0_3_5_69x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_0_3_5_69x2
      (c_0_0_0_0_0_3_5_69x3))))

theorem c_0_0_0_0_0_0_10x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 7).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 9).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 11).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 19).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 20).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 21).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 25).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 31).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 35).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 39).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 42).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 46).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 51).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 53).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 56).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 59).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 62).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 66).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 72).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 79).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 80).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x25 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 81).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x26 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 83).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x27 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 85).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_10x28 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10])).drop 86).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_10 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 10]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 10] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_0_10x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_0_10x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_0_10x2
      (any_drop_split _ _ 9 1 c_0_0_0_0_0_0_10x3
      (any_drop_split _ _ 10 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 10] 10 3 n_0_0_0_0_0_0_10_10)
      (any_drop_split _ _ 11 8 c_0_0_0_0_0_0_10x5
      (any_drop_split _ _ 19 1 c_0_0_0_0_0_0_10x6
      (any_drop_split _ _ 20 1 c_0_0_0_0_0_0_10x7
      (any_drop_split _ _ 21 4 c_0_0_0_0_0_0_10x8
      (any_drop_split _ _ 25 6 c_0_0_0_0_0_0_10x9
      (any_drop_split _ _ 31 4 c_0_0_0_0_0_0_10x10
      (any_drop_split _ _ 35 4 c_0_0_0_0_0_0_10x11
      (any_drop_split _ _ 39 3 c_0_0_0_0_0_0_10x12
      (any_drop_split _ _ 42 3 c_0_0_0_0_0_0_10x13
      (any_drop_split _ _ 45 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 10] 45 3 n_0_0_0_0_0_0_10_45)
      (any_drop_split _ _ 46 5 c_0_0_0_0_0_0_10x15
      (any_drop_split _ _ 51 2 c_0_0_0_0_0_0_10x16
      (any_drop_split _ _ 53 3 c_0_0_0_0_0_0_10x17
      (any_drop_split _ _ 56 3 c_0_0_0_0_0_0_10x18
      (any_drop_split _ _ 59 3 c_0_0_0_0_0_0_10x19
      (any_drop_split _ _ 62 4 c_0_0_0_0_0_0_10x20
      (any_drop_split _ _ 66 6 c_0_0_0_0_0_0_10x21
      (any_drop_split _ _ 72 7 c_0_0_0_0_0_0_10x22
      (any_drop_split _ _ 79 1 c_0_0_0_0_0_0_10x23
      (any_drop_split _ _ 80 1 c_0_0_0_0_0_0_10x24
      (any_drop_split _ _ 81 2 c_0_0_0_0_0_0_10x25
      (any_drop_split _ _ 83 2 c_0_0_0_0_0_0_10x26
      (any_drop_split _ _ 85 1 c_0_0_0_0_0_0_10x27
      (c_0_0_0_0_0_0_10x28)))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_0_14x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 7).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 8).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 12).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 18).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 19).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 23).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 26).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 30).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 36).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_14x11 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14])).drop 40).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_14 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 14]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 14] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_14x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_0_14x1
      (any_drop_split _ _ 7 1 c_0_0_0_0_0_0_14x2
      (any_drop_split _ _ 8 4 c_0_0_0_0_0_0_14x3
      (any_drop_split _ _ 12 6 c_0_0_0_0_0_0_14x4
      (any_drop_split _ _ 18 1 c_0_0_0_0_0_0_14x5
      (any_drop_split _ _ 19 4 c_0_0_0_0_0_0_14x6
      (any_drop_split _ _ 23 3 c_0_0_0_0_0_0_14x7
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_0_14x8
      (any_drop_split _ _ 30 6 c_0_0_0_0_0_0_14x9
      (any_drop_split _ _ 36 4 c_0_0_0_0_0_0_14x10
      (c_0_0_0_0_0_0_14x11))))))))))))

theorem c_0_0_0_0_0_1_0x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 5).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 10).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 12).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 15).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 20).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 21).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 26).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 30).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 35).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 39).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 42).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 45).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 47).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 54).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 59).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 63).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 67).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 72).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 76).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 82).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 84).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_0x23 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0])).drop 87).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_0 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 0]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 0] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_1_0x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 0] 4 3 n_0_0_0_0_0_1_0_4)
      (any_drop_split _ _ 5 5 c_0_0_0_0_0_1_0x2
      (any_drop_split _ _ 10 2 c_0_0_0_0_0_1_0x3
      (any_drop_split _ _ 12 3 c_0_0_0_0_0_1_0x4
      (any_drop_split _ _ 15 5 c_0_0_0_0_0_1_0x5
      (any_drop_split _ _ 20 1 c_0_0_0_0_0_1_0x6
      (any_drop_split _ _ 21 5 c_0_0_0_0_0_1_0x7
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_1_0x8
      (any_drop_split _ _ 30 5 c_0_0_0_0_0_1_0x9
      (any_drop_split _ _ 35 4 c_0_0_0_0_0_1_0x10
      (any_drop_split _ _ 39 3 c_0_0_0_0_0_1_0x11
      (any_drop_split _ _ 42 3 c_0_0_0_0_0_1_0x12
      (any_drop_split _ _ 45 2 c_0_0_0_0_0_1_0x13
      (any_drop_split _ _ 47 7 c_0_0_0_0_0_1_0x14
      (any_drop_split _ _ 54 5 c_0_0_0_0_0_1_0x15
      (any_drop_split _ _ 59 4 c_0_0_0_0_0_1_0x16
      (any_drop_split _ _ 63 4 c_0_0_0_0_0_1_0x17
      (any_drop_split _ _ 67 5 c_0_0_0_0_0_1_0x18
      (any_drop_split _ _ 72 4 c_0_0_0_0_0_1_0x19
      (any_drop_split _ _ 76 6 c_0_0_0_0_0_1_0x20
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_1_0x21
      (any_drop_split _ _ 84 3 c_0_0_0_0_0_1_0x22
      (c_0_0_0_0_0_1_0x23))))))))))))))))))))))))

theorem c_0_0_0_0_0_1_17x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 0).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 7).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 13).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 18).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 22).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 27).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 32).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 36).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 41).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 48).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 53).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 57).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 59).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_17x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17])).drop 64).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_17 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 17]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 17] 3
    (any_drop_split _ _ 0 7 c_0_0_0_0_0_1_17x0
      (any_drop_split _ _ 7 6 c_0_0_0_0_0_1_17x1
      (any_drop_split _ _ 13 5 c_0_0_0_0_0_1_17x2
      (any_drop_split _ _ 18 4 c_0_0_0_0_0_1_17x3
      (any_drop_split _ _ 22 5 c_0_0_0_0_0_1_17x4
      (any_drop_split _ _ 27 5 c_0_0_0_0_0_1_17x5
      (any_drop_split _ _ 32 4 c_0_0_0_0_0_1_17x6
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_1_17x7
      (any_drop_split _ _ 41 7 c_0_0_0_0_0_1_17x8
      (any_drop_split _ _ 48 5 c_0_0_0_0_0_1_17x9
      (any_drop_split _ _ 53 4 c_0_0_0_0_0_1_17x10
      (any_drop_split _ _ 57 1 c_0_0_0_0_0_1_17x11
      (any_drop_split _ _ 58 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 17] 58 3 n_0_0_0_0_0_1_17_58)
      (any_drop_split _ _ 59 5 c_0_0_0_0_0_1_17x13
      (c_0_0_0_0_0_1_17x14)))))))))))))))

theorem c_0_0_0_0_0_1_7x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 0).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 9).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 16).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 21).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 29).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 36).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 43).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 52).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 59).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 65).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 70).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 73).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 78).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 84).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_7x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_7 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 7]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 7] 3
    (any_drop_split _ _ 0 9 c_0_0_0_0_0_1_7x0
      (any_drop_split _ _ 9 7 c_0_0_0_0_0_1_7x1
      (any_drop_split _ _ 16 5 c_0_0_0_0_0_1_7x2
      (any_drop_split _ _ 21 8 c_0_0_0_0_0_1_7x3
      (any_drop_split _ _ 29 7 c_0_0_0_0_0_1_7x4
      (any_drop_split _ _ 36 7 c_0_0_0_0_0_1_7x5
      (any_drop_split _ _ 43 9 c_0_0_0_0_0_1_7x6
      (any_drop_split _ _ 52 7 c_0_0_0_0_0_1_7x7
      (any_drop_split _ _ 59 6 c_0_0_0_0_0_1_7x8
      (any_drop_split _ _ 65 5 c_0_0_0_0_0_1_7x9
      (any_drop_split _ _ 70 3 c_0_0_0_0_0_1_7x10
      (any_drop_split _ _ 73 5 c_0_0_0_0_0_1_7x11
      (any_drop_split _ _ 78 6 c_0_0_0_0_0_1_7x12
      (any_drop_split _ _ 84 6 c_0_0_0_0_0_1_7x13
      (c_0_0_0_0_0_1_7x14)))))))))))))))

theorem c_0_0_0_0_0_1_8x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 3).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 6).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 9).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 12).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 17).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 22).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 27).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 31).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 37).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 40).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 43).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 47).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 50).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 53).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 56).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 60).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_8x19 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8])).drop 65).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_8 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 8]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 8] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_1_8x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_1_8x1
      (any_drop_split _ _ 6 3 c_0_0_0_0_0_1_8x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_0_1_8x3
      (any_drop_split _ _ 12 5 c_0_0_0_0_0_1_8x4
      (any_drop_split _ _ 17 5 c_0_0_0_0_0_1_8x5
      (any_drop_split _ _ 22 5 c_0_0_0_0_0_1_8x6
      (any_drop_split _ _ 27 3 c_0_0_0_0_0_1_8x7
      (any_drop_split _ _ 30 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 8] 30 3 n_0_0_0_0_0_1_8_30)
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_1_8x9
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_1_8x10
      (any_drop_split _ _ 37 3 c_0_0_0_0_0_1_8x11
      (any_drop_split _ _ 40 3 c_0_0_0_0_0_1_8x12
      (any_drop_split _ _ 43 4 c_0_0_0_0_0_1_8x13
      (any_drop_split _ _ 47 3 c_0_0_0_0_0_1_8x14
      (any_drop_split _ _ 50 3 c_0_0_0_0_0_1_8x15
      (any_drop_split _ _ 53 3 c_0_0_0_0_0_1_8x16
      (any_drop_split _ _ 56 4 c_0_0_0_0_0_1_8x17
      (any_drop_split _ _ 60 5 c_0_0_0_0_0_1_8x18
      (c_0_0_0_0_0_1_8x19))))))))))))))))))))

theorem c_0_0_0_0_0_2_20x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 2).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 7).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 11).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 16).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 19).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 22).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 27).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 34).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 36).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 38).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_20x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_20 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 20]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 20] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_2_20x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_2_20x1
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_2_20x2
      (any_drop_split _ _ 7 4 c_0_0_0_0_0_2_20x3
      (any_drop_split _ _ 11 5 c_0_0_0_0_0_2_20x4
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_2_20x5
      (any_drop_split _ _ 19 3 c_0_0_0_0_0_2_20x6
      (any_drop_split _ _ 22 5 c_0_0_0_0_0_2_20x7
      (any_drop_split _ _ 27 2 c_0_0_0_0_0_2_20x8
      (any_drop_split _ _ 29 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 20] 29 3 n_0_0_0_0_0_2_20_29)
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_2_20x10
      (any_drop_split _ _ 34 2 c_0_0_0_0_0_2_20x11
      (any_drop_split _ _ 36 2 c_0_0_0_0_0_2_20x12
      (any_drop_split _ _ 38 3 c_0_0_0_0_0_2_20x13
      (c_0_0_0_0_0_2_20x14)))))))))))))))

theorem c_0_0_0_0_0_3_10x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 4).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 11).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 17).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 22).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 27).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 33).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 37).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 43).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 49).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_10x11 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10])).drop 55).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_10 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 10]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 10] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_3_10x0
      (any_drop_split _ _ 4 7 c_0_0_0_0_0_3_10x1
      (any_drop_split _ _ 11 6 c_0_0_0_0_0_3_10x2
      (any_drop_split _ _ 17 5 c_0_0_0_0_0_3_10x3
      (any_drop_split _ _ 22 5 c_0_0_0_0_0_3_10x4
      (any_drop_split _ _ 27 6 c_0_0_0_0_0_3_10x5
      (any_drop_split _ _ 33 4 c_0_0_0_0_0_3_10x6
      (any_drop_split _ _ 37 6 c_0_0_0_0_0_3_10x7
      (any_drop_split _ _ 43 5 c_0_0_0_0_0_3_10x8
      (any_drop_split _ _ 48 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 10] 48 3 n_0_0_0_0_0_3_10_48)
      (any_drop_split _ _ 49 6 c_0_0_0_0_0_3_10x10
      (c_0_0_0_0_0_3_10x11))))))))))))

theorem c_0_0_0_0_0_3_4x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 0).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 7).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 11).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 18).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 22).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 25).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 29).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 34).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 39).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 44).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 49).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 56).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 59).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_4x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 63).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_3_4 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4])).drop 69).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_4 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 4]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 4] 3
    (any_drop_split _ _ 0 7 c_0_0_0_0_0_3_4x0
      (any_drop_split _ _ 7 4 c_0_0_0_0_0_3_4x1
      (any_drop_split _ _ 11 7 c_0_0_0_0_0_3_4x2
      (any_drop_split _ _ 18 4 c_0_0_0_0_0_3_4x3
      (any_drop_split _ _ 22 3 c_0_0_0_0_0_3_4x4
      (any_drop_split _ _ 25 4 c_0_0_0_0_0_3_4x5
      (any_drop_split _ _ 29 5 c_0_0_0_0_0_3_4x6
      (any_drop_split _ _ 34 5 c_0_0_0_0_0_3_4x7
      (any_drop_split _ _ 39 5 c_0_0_0_0_0_3_4x8
      (any_drop_split _ _ 44 5 c_0_0_0_0_0_3_4x9
      (any_drop_split _ _ 49 7 c_0_0_0_0_0_3_4x10
      (any_drop_split _ _ 56 3 c_0_0_0_0_0_3_4x11
      (any_drop_split _ _ 59 4 c_0_0_0_0_0_3_4x12
      (any_drop_split _ _ 63 5 c_0_0_0_0_0_3_4x13
      (any_drop_split _ _ 68 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 4] 68 3 n_0_0_0_0_0_3_4_68)
      (t_0_0_0_0_0_3_4))))))))))))))))

theorem c_0_0_0_0_0_3_5x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 7).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 10).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 16).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 19).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 22).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 26).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 34).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 38).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 41).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 45).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 48).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 52).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 57).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 60).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 64).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_5x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 68).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_3_5 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5])).drop 70).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_5 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 5]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 5] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_3_5x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_3_5x1
      (any_drop_split _ _ 7 3 c_0_0_0_0_0_3_5x2
      (any_drop_split _ _ 10 3 c_0_0_0_0_0_3_5x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_3_5x4
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_3_5x5
      (any_drop_split _ _ 19 3 c_0_0_0_0_0_3_5x6
      (any_drop_split _ _ 22 4 c_0_0_0_0_0_3_5x7
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_3_5x8
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_3_5x9
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_3_5x10
      (any_drop_split _ _ 38 3 c_0_0_0_0_0_3_5x11
      (any_drop_split _ _ 41 4 c_0_0_0_0_0_3_5x12
      (any_drop_split _ _ 45 3 c_0_0_0_0_0_3_5x13
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_3_5x14
      (any_drop_split _ _ 52 5 c_0_0_0_0_0_3_5x15
      (any_drop_split _ _ 57 3 c_0_0_0_0_0_3_5x16
      (any_drop_split _ _ 60 4 c_0_0_0_0_0_3_5x17
      (any_drop_split _ _ 64 4 c_0_0_0_0_0_3_5x18
      (any_drop_split _ _ 68 1 c_0_0_0_0_0_3_5x19
      (any_drop_split _ _ 69 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 5] 69 3 n_0_0_0_0_0_3_5_69)
      (t_0_0_0_0_0_3_5))))))))))))))))))))))

theorem c_0_0_0_0_0_4_6x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 2).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 7).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 16).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 18).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 24).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 27).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 34).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 38).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 39).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_6x12 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_6 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 6]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 6] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_4_6x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_4_6x1
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_4_6x2
      (any_drop_split _ _ 7 6 c_0_0_0_0_0_4_6x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_4_6x4
      (any_drop_split _ _ 16 2 c_0_0_0_0_0_4_6x5
      (any_drop_split _ _ 18 6 c_0_0_0_0_0_4_6x6
      (any_drop_split _ _ 24 3 c_0_0_0_0_0_4_6x7
      (any_drop_split _ _ 27 7 c_0_0_0_0_0_4_6x8
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_4_6x9
      (any_drop_split _ _ 38 1 c_0_0_0_0_0_4_6x10
      (any_drop_split _ _ 39 2 c_0_0_0_0_0_4_6x11
      (c_0_0_0_0_0_4_6x12)))))))))))))

end Zeros4

end PlaneGram

end Conway99
