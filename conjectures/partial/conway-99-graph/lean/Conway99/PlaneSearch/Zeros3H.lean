module

public import Conway99.PlaneSearch.Zeros3F

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros3

open GramSearch

theorem c_0_0_0_0_0_10_10x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10, 10])).drop 0).take 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10_10x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10, 10])).drop 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_10_10 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10, 10]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 10, 10] 3
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_10_10x0
      (c_0_0_0_0_0_10_10x1))

theorem c_0_0_0_0_0_10_45x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10, 45])).drop 0).take 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10_45x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10, 45])).drop 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_10_45 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10, 45]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 10, 45] 3
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_10_45x0
      (c_0_0_0_0_0_10_45x1))

theorem c_0_0_0_0_0_2_12x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2, 12])).drop 0).take 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_12x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2, 12])).drop 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_12 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2, 12]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 2, 12] 3
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_2_12x0
      (c_0_0_0_0_0_2_12x1))

theorem c_0_0_0_0_0_2_41x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2, 41])).drop 0).take 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_41x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2, 41])).drop 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_41 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2, 41]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 2, 41] 3
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_2_41x0
      (c_0_0_0_0_0_2_41x1))

theorem c_0_0_0_0_1_17_58x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17, 58])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17_58x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17, 58])).drop 12).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17_58x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17, 58])).drop 24).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17_58x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17, 58])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_17_58 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17, 58]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 17, 58] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_1_17_58x0
      (any_drop_split _ _ 12 12 c_0_0_0_0_1_17_58x1
      (any_drop_split _ _ 24 13 c_0_0_0_0_1_17_58x2
      (c_0_0_0_0_1_17_58x3))))

theorem c_0_0_0_0_1_21_41x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21, 41])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21_41x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21, 41])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_21_41 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21, 41]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 21, 41] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_1_21_41x0
      (c_0_0_0_0_1_21_41x1))

theorem c_0_0_0_0_3_4_68x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4, 68])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4_68x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4, 68])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4_68x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4, 68])).drop 25).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4_68x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4, 68])).drop 38).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_4_68 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4, 68]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 4, 68] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_4_68x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_3_4_68x1
      (any_drop_split _ _ 25 13 c_0_0_0_0_3_4_68x2
      (c_0_0_0_0_3_4_68x3))))

theorem c_0_0_0_0_3_5_69x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5, 69])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5_69x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5, 69])).drop 11).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5_69x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5, 69])).drop 22).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5_69x3 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5, 69])).drop 33).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5_69x4 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5, 69])).drop 43).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_5_69 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5, 69]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 5, 69] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_3_5_69x0
      (any_drop_split _ _ 11 11 c_0_0_0_0_3_5_69x1
      (any_drop_split _ _ 22 11 c_0_0_0_0_3_5_69x2
      (any_drop_split _ _ 33 10 c_0_0_0_0_3_5_69x3
      (c_0_0_0_0_3_5_69x4)))))

theorem c_0_0_0_0_3_7_50x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7, 50])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7_50x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7, 50])).drop 11).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7_50x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7, 50])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_7_50 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7, 50]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 7, 50] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_3_7_50x0
      (any_drop_split _ _ 11 12 c_0_0_0_0_3_7_50x1
      (c_0_0_0_0_3_7_50x2)))

theorem c_0_0_0_0_0_10x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 4).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 7).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 9).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 11).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 19).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 20).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 21).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 25).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 31).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 35).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 39).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 42).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 46).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 51).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 53).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 56).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 59).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 62).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 66).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 72).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 79).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 80).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 81).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 83).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x27 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 85).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_10x28 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10])).drop 86).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_10 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 10]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 10] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_10x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_10x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_10x2
      (any_drop_split _ _ 9 1 c_0_0_0_0_0_10x3
      (any_drop_split _ _ 10 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 10] 10 4 n_0_0_0_0_0_10_10)
      (any_drop_split _ _ 11 8 c_0_0_0_0_0_10x5
      (any_drop_split _ _ 19 1 c_0_0_0_0_0_10x6
      (any_drop_split _ _ 20 1 c_0_0_0_0_0_10x7
      (any_drop_split _ _ 21 4 c_0_0_0_0_0_10x8
      (any_drop_split _ _ 25 6 c_0_0_0_0_0_10x9
      (any_drop_split _ _ 31 4 c_0_0_0_0_0_10x10
      (any_drop_split _ _ 35 4 c_0_0_0_0_0_10x11
      (any_drop_split _ _ 39 3 c_0_0_0_0_0_10x12
      (any_drop_split _ _ 42 3 c_0_0_0_0_0_10x13
      (any_drop_split _ _ 45 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 10] 45 4 n_0_0_0_0_0_10_45)
      (any_drop_split _ _ 46 5 c_0_0_0_0_0_10x15
      (any_drop_split _ _ 51 2 c_0_0_0_0_0_10x16
      (any_drop_split _ _ 53 3 c_0_0_0_0_0_10x17
      (any_drop_split _ _ 56 3 c_0_0_0_0_0_10x18
      (any_drop_split _ _ 59 3 c_0_0_0_0_0_10x19
      (any_drop_split _ _ 62 4 c_0_0_0_0_0_10x20
      (any_drop_split _ _ 66 6 c_0_0_0_0_0_10x21
      (any_drop_split _ _ 72 7 c_0_0_0_0_0_10x22
      (any_drop_split _ _ 79 1 c_0_0_0_0_0_10x23
      (any_drop_split _ _ 80 1 c_0_0_0_0_0_10x24
      (any_drop_split _ _ 81 2 c_0_0_0_0_0_10x25
      (any_drop_split _ _ 83 2 c_0_0_0_0_0_10x26
      (any_drop_split _ _ 85 1 c_0_0_0_0_0_10x27
      (c_0_0_0_0_0_10x28)))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_14x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 3).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 7).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 8).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 12).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 18).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 19).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 23).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 30).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 36).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_14x11 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14])).drop 40).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_14 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 14]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 14] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_14x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_14x1
      (any_drop_split _ _ 7 1 c_0_0_0_0_0_14x2
      (any_drop_split _ _ 8 4 c_0_0_0_0_0_14x3
      (any_drop_split _ _ 12 6 c_0_0_0_0_0_14x4
      (any_drop_split _ _ 18 1 c_0_0_0_0_0_14x5
      (any_drop_split _ _ 19 4 c_0_0_0_0_0_14x6
      (any_drop_split _ _ 23 3 c_0_0_0_0_0_14x7
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_14x8
      (any_drop_split _ _ 30 6 c_0_0_0_0_0_14x9
      (any_drop_split _ _ 36 4 c_0_0_0_0_0_14x10
      (c_0_0_0_0_0_14x11))))))))))))

theorem c_0_0_0_0_0_2x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 4).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 5).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 9).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 13).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 17).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 18).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 21).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 23).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 29).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 33).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 36).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 40).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 42).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 49).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 52).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 55).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 59).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 62).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 66).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 72).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 79).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 80).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 81).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 83).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x27 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 84).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2x28 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2])).drop 85).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 2]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 2] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_2x0
      (any_drop_split _ _ 4 1 c_0_0_0_0_0_2x1
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_2x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_0_2x3
      (any_drop_split _ _ 12 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 2] 12 4 n_0_0_0_0_0_2_12)
      (any_drop_split _ _ 13 4 c_0_0_0_0_0_2x5
      (any_drop_split _ _ 17 1 c_0_0_0_0_0_2x6
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_2x7
      (any_drop_split _ _ 21 2 c_0_0_0_0_0_2x8
      (any_drop_split _ _ 23 6 c_0_0_0_0_0_2x9
      (any_drop_split _ _ 29 4 c_0_0_0_0_0_2x10
      (any_drop_split _ _ 33 3 c_0_0_0_0_0_2x11
      (any_drop_split _ _ 36 4 c_0_0_0_0_0_2x12
      (any_drop_split _ _ 40 1 c_0_0_0_0_0_2x13
      (any_drop_split _ _ 41 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 2] 41 4 n_0_0_0_0_0_2_41)
      (any_drop_split _ _ 42 7 c_0_0_0_0_0_2x15
      (any_drop_split _ _ 49 3 c_0_0_0_0_0_2x16
      (any_drop_split _ _ 52 3 c_0_0_0_0_0_2x17
      (any_drop_split _ _ 55 4 c_0_0_0_0_0_2x18
      (any_drop_split _ _ 59 3 c_0_0_0_0_0_2x19
      (any_drop_split _ _ 62 4 c_0_0_0_0_0_2x20
      (any_drop_split _ _ 66 6 c_0_0_0_0_0_2x21
      (any_drop_split _ _ 72 7 c_0_0_0_0_0_2x22
      (any_drop_split _ _ 79 1 c_0_0_0_0_0_2x23
      (any_drop_split _ _ 80 1 c_0_0_0_0_0_2x24
      (any_drop_split _ _ 81 2 c_0_0_0_0_0_2x25
      (any_drop_split _ _ 83 1 c_0_0_0_0_0_2x26
      (any_drop_split _ _ 84 1 c_0_0_0_0_0_2x27
      (c_0_0_0_0_0_2x28)))))))))))))))))))))))))))))

theorem c_0_0_0_0_1_17x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 0).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 7).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 13).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 18).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 21).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 30).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 38).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 45).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 50).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 54).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 59).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_17x14 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17])).drop 64).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_17 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 17]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 17] 4
    (any_drop_split _ _ 0 7 c_0_0_0_0_1_17x0
      (any_drop_split _ _ 7 6 c_0_0_0_0_1_17x1
      (any_drop_split _ _ 13 5 c_0_0_0_0_1_17x2
      (any_drop_split _ _ 18 3 c_0_0_0_0_1_17x3
      (any_drop_split _ _ 21 5 c_0_0_0_0_1_17x4
      (any_drop_split _ _ 26 4 c_0_0_0_0_1_17x5
      (any_drop_split _ _ 30 4 c_0_0_0_0_1_17x6
      (any_drop_split _ _ 34 4 c_0_0_0_0_1_17x7
      (any_drop_split _ _ 38 7 c_0_0_0_0_1_17x8
      (any_drop_split _ _ 45 5 c_0_0_0_0_1_17x9
      (any_drop_split _ _ 50 4 c_0_0_0_0_1_17x10
      (any_drop_split _ _ 54 4 c_0_0_0_0_1_17x11
      (any_drop_split _ _ 58 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 17] 58 4 n_0_0_0_0_1_17_58)
      (any_drop_split _ _ 59 5 c_0_0_0_0_1_17x13
      (c_0_0_0_0_1_17x14)))))))))))))))

theorem c_0_0_0_0_1_21x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 6).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 8).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 10).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 14).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 17).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 21).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 30).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 32).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 36).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_21x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_1_21 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21])).drop 42).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_21 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 21]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 21] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_1_21x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_1_21x1
      (any_drop_split _ _ 6 2 c_0_0_0_0_1_21x2
      (any_drop_split _ _ 8 2 c_0_0_0_0_1_21x3
      (any_drop_split _ _ 10 4 c_0_0_0_0_1_21x4
      (any_drop_split _ _ 14 3 c_0_0_0_0_1_21x5
      (any_drop_split _ _ 17 2 c_0_0_0_0_1_21x6
      (any_drop_split _ _ 19 2 c_0_0_0_0_1_21x7
      (any_drop_split _ _ 21 5 c_0_0_0_0_1_21x8
      (any_drop_split _ _ 26 4 c_0_0_0_0_1_21x9
      (any_drop_split _ _ 30 2 c_0_0_0_0_1_21x10
      (any_drop_split _ _ 32 4 c_0_0_0_0_1_21x11
      (any_drop_split _ _ 36 3 c_0_0_0_0_1_21x12
      (any_drop_split _ _ 39 2 c_0_0_0_0_1_21x13
      (any_drop_split _ _ 41 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 21] 41 4 n_0_0_0_0_1_21_41)
      (t_0_0_0_0_1_21))))))))))))))))

theorem c_0_0_0_0_1_6x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 4).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 8).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 13).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 15).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 21).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 25).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 32).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 39).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 44).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 48).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 52).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 57).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 59).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 63).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 65).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 68).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 73).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 77).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 80).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 83).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 86).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_6x23 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6])).drop 89).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_6 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 6]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 6] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_1_6x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_1_6x1
      (any_drop_split _ _ 8 5 c_0_0_0_0_1_6x2
      (any_drop_split _ _ 13 2 c_0_0_0_0_1_6x3
      (any_drop_split _ _ 15 4 c_0_0_0_0_1_6x4
      (any_drop_split _ _ 19 2 c_0_0_0_0_1_6x5
      (any_drop_split _ _ 21 4 c_0_0_0_0_1_6x6
      (any_drop_split _ _ 25 7 c_0_0_0_0_1_6x7
      (any_drop_split _ _ 32 7 c_0_0_0_0_1_6x8
      (any_drop_split _ _ 39 5 c_0_0_0_0_1_6x9
      (any_drop_split _ _ 44 4 c_0_0_0_0_1_6x10
      (any_drop_split _ _ 48 4 c_0_0_0_0_1_6x11
      (any_drop_split _ _ 52 5 c_0_0_0_0_1_6x12
      (any_drop_split _ _ 57 2 c_0_0_0_0_1_6x13
      (any_drop_split _ _ 59 4 c_0_0_0_0_1_6x14
      (any_drop_split _ _ 63 2 c_0_0_0_0_1_6x15
      (any_drop_split _ _ 65 3 c_0_0_0_0_1_6x16
      (any_drop_split _ _ 68 5 c_0_0_0_0_1_6x17
      (any_drop_split _ _ 73 4 c_0_0_0_0_1_6x18
      (any_drop_split _ _ 77 3 c_0_0_0_0_1_6x19
      (any_drop_split _ _ 80 3 c_0_0_0_0_1_6x20
      (any_drop_split _ _ 83 3 c_0_0_0_0_1_6x21
      (any_drop_split _ _ 86 3 c_0_0_0_0_1_6x22
      (c_0_0_0_0_1_6x23))))))))))))))))))))))))

theorem c_0_0_0_0_1_7x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 0).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 9).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 15).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 20).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 26).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 35).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 42).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 51).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 58).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 64).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 67).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 70).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 72).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 75).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 80).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_7x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7])).drop 85).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_7 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 7]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 7] 4
    (any_drop_split _ _ 0 9 c_0_0_0_0_1_7x0
      (any_drop_split _ _ 9 6 c_0_0_0_0_1_7x1
      (any_drop_split _ _ 15 5 c_0_0_0_0_1_7x2
      (any_drop_split _ _ 20 6 c_0_0_0_0_1_7x3
      (any_drop_split _ _ 26 9 c_0_0_0_0_1_7x4
      (any_drop_split _ _ 35 7 c_0_0_0_0_1_7x5
      (any_drop_split _ _ 42 9 c_0_0_0_0_1_7x6
      (any_drop_split _ _ 51 7 c_0_0_0_0_1_7x7
      (any_drop_split _ _ 58 6 c_0_0_0_0_1_7x8
      (any_drop_split _ _ 64 3 c_0_0_0_0_1_7x9
      (any_drop_split _ _ 67 3 c_0_0_0_0_1_7x10
      (any_drop_split _ _ 70 2 c_0_0_0_0_1_7x11
      (any_drop_split _ _ 72 3 c_0_0_0_0_1_7x12
      (any_drop_split _ _ 75 5 c_0_0_0_0_1_7x13
      (any_drop_split _ _ 80 5 c_0_0_0_0_1_7x14
      (c_0_0_0_0_1_7x15))))))))))))))))

theorem c_0_0_0_0_3_4x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 0).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 7).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 10).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 16).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 22).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 25).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 28).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 33).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 37).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 41).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 45).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 50).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 57).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 60).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_4x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 64).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_3_4 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4])).drop 69).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_4 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 4]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 4] 4
    (any_drop_split _ _ 0 7 c_0_0_0_0_3_4x0
      (any_drop_split _ _ 7 3 c_0_0_0_0_3_4x1
      (any_drop_split _ _ 10 6 c_0_0_0_0_3_4x2
      (any_drop_split _ _ 16 6 c_0_0_0_0_3_4x3
      (any_drop_split _ _ 22 3 c_0_0_0_0_3_4x4
      (any_drop_split _ _ 25 3 c_0_0_0_0_3_4x5
      (any_drop_split _ _ 28 5 c_0_0_0_0_3_4x6
      (any_drop_split _ _ 33 4 c_0_0_0_0_3_4x7
      (any_drop_split _ _ 37 4 c_0_0_0_0_3_4x8
      (any_drop_split _ _ 41 4 c_0_0_0_0_3_4x9
      (any_drop_split _ _ 45 5 c_0_0_0_0_3_4x10
      (any_drop_split _ _ 50 7 c_0_0_0_0_3_4x11
      (any_drop_split _ _ 57 3 c_0_0_0_0_3_4x12
      (any_drop_split _ _ 60 4 c_0_0_0_0_3_4x13
      (any_drop_split _ _ 64 4 c_0_0_0_0_3_4x14
      (any_drop_split _ _ 68 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 4] 68 4 n_0_0_0_0_3_4_68)
      (t_0_0_0_0_3_4)))))))))))))))))

theorem c_0_0_0_0_3_5x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 4).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 7).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 10).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 16).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 19).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 22).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 26).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 29).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 32).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 36).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 40).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 43).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 46).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 50).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 54).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 58).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 62).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_5x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 66).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_3_5 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5])).drop 70).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_5 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 5]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 5] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_3_5x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_3_5x1
      (any_drop_split _ _ 7 3 c_0_0_0_0_3_5x2
      (any_drop_split _ _ 10 3 c_0_0_0_0_3_5x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_3_5x4
      (any_drop_split _ _ 16 3 c_0_0_0_0_3_5x5
      (any_drop_split _ _ 19 3 c_0_0_0_0_3_5x6
      (any_drop_split _ _ 22 4 c_0_0_0_0_3_5x7
      (any_drop_split _ _ 26 3 c_0_0_0_0_3_5x8
      (any_drop_split _ _ 29 3 c_0_0_0_0_3_5x9
      (any_drop_split _ _ 32 4 c_0_0_0_0_3_5x10
      (any_drop_split _ _ 36 4 c_0_0_0_0_3_5x11
      (any_drop_split _ _ 40 3 c_0_0_0_0_3_5x12
      (any_drop_split _ _ 43 3 c_0_0_0_0_3_5x13
      (any_drop_split _ _ 46 4 c_0_0_0_0_3_5x14
      (any_drop_split _ _ 50 4 c_0_0_0_0_3_5x15
      (any_drop_split _ _ 54 4 c_0_0_0_0_3_5x16
      (any_drop_split _ _ 58 4 c_0_0_0_0_3_5x17
      (any_drop_split _ _ 62 4 c_0_0_0_0_3_5x18
      (any_drop_split _ _ 66 3 c_0_0_0_0_3_5x19
      (any_drop_split _ _ 69 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 5] 69 4 n_0_0_0_0_3_5_69)
      (t_0_0_0_0_3_5))))))))))))))))))))))

theorem c_0_0_0_0_3_7x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 3).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 7).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 10).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 15).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 19).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 24).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 29).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 33).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 38).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 43).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 47).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_7x13 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7])).drop 51).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_7 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 7]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 7] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_3_7x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_3_7x1
      (any_drop_split _ _ 7 3 c_0_0_0_0_3_7x2
      (any_drop_split _ _ 10 5 c_0_0_0_0_3_7x3
      (any_drop_split _ _ 15 4 c_0_0_0_0_3_7x4
      (any_drop_split _ _ 19 5 c_0_0_0_0_3_7x5
      (any_drop_split _ _ 24 5 c_0_0_0_0_3_7x6
      (any_drop_split _ _ 29 4 c_0_0_0_0_3_7x7
      (any_drop_split _ _ 33 5 c_0_0_0_0_3_7x8
      (any_drop_split _ _ 38 5 c_0_0_0_0_3_7x9
      (any_drop_split _ _ 43 4 c_0_0_0_0_3_7x10
      (any_drop_split _ _ 47 3 c_0_0_0_0_3_7x11
      (any_drop_split _ _ 50 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 7] 50 4 n_0_0_0_0_3_7_50)
      (c_0_0_0_0_3_7x13))))))))))))))

theorem c_0_0_0_0_4_2x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 2).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 5).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 8).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 16).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 24).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 28).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 33).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 36).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_2x11 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_2 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 2]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 2] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_4_2x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_4_2x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_4_2x2
      (any_drop_split _ _ 8 5 c_0_0_0_0_4_2x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_4_2x4
      (any_drop_split _ _ 16 8 c_0_0_0_0_4_2x5
      (any_drop_split _ _ 24 4 c_0_0_0_0_4_2x6
      (any_drop_split _ _ 28 5 c_0_0_0_0_4_2x7
      (any_drop_split _ _ 33 3 c_0_0_0_0_4_2x8
      (any_drop_split _ _ 36 3 c_0_0_0_0_4_2x9
      (any_drop_split _ _ 39 2 c_0_0_0_0_4_2x10
      (c_0_0_0_0_4_2x11))))))))))))

end Zeros3

end PlaneGram

end Conway99
