module

public import Conway99.PlaneSearch.Zeros4

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros3

open GramSearch

theorem c_0_0_0_0_0_13_30x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13, 30])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13_30x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13, 30])).drop 13).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13_30x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13, 30])).drop 26).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13_30x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13, 30])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_13_30 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13, 30]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 13, 30] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_13_30x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_13_30x1
      (any_drop_split _ _ 26 11 c_0_0_0_0_0_13_30x2
      (c_0_0_0_0_0_13_30x3))))

theorem c_0_0_0_0_0_3_43x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3, 43])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_43x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3, 43])).drop 12).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_43x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3, 43])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_43x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3, 43])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_43 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3, 43]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 3, 43] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_3_43x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_0_3_43x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_0_3_43x2
      (c_0_0_0_0_0_3_43x3))))

theorem c_0_0_0_0_0_8_45x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8, 45])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8_45x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8, 45])).drop 13).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8_45x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8, 45])).drop 26).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8_45x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8, 45])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_8_45 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8, 45]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 8, 45] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_8_45x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_8_45x1
      (any_drop_split _ _ 26 11 c_0_0_0_0_0_8_45x2
      (c_0_0_0_0_0_8_45x3))))

theorem c_0_0_0_0_1_12_58x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12, 58])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12_58x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12, 58])).drop 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_12_58 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12, 58]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 12, 58] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_1_12_58x0
      (c_0_0_0_0_1_12_58x1))

theorem c_0_0_0_0_1_4_35x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4, 35])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4_35x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4, 35])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_4_35 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4, 35]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 4, 35] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_1_4_35x0
      (c_0_0_0_0_1_4_35x1))

theorem c_0_0_0_0_1_8_30x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8, 30])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8_30x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8, 30])).drop 10).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8_30x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8, 30])).drop 22).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8_30x3 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8, 30])).drop 32).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8_30x4 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8, 30])).drop 44).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_8_30 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8, 30]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 8, 30] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_1_8_30x0
      (any_drop_split _ _ 10 12 c_0_0_0_0_1_8_30x1
      (any_drop_split _ _ 22 10 c_0_0_0_0_1_8_30x2
      (any_drop_split _ _ 32 12 c_0_0_0_0_1_8_30x3
      (c_0_0_0_0_1_8_30x4)))))

theorem c_0_0_0_0_2_16_58x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16, 58])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16_58x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16, 58])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16_58x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16, 58])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16_58x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16, 58])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_16_58 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16, 58]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 16, 58] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_2_16_58x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_2_16_58x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_2_16_58x2
      (c_0_0_0_0_2_16_58x3))))

theorem c_0_0_0_0_3_15_1x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 1])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_1x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 1])).drop 13).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_1x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 1])).drop 24).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_1x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 1])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_15_1 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 1]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 15, 1] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_15_1x0
      (any_drop_split _ _ 13 11 c_0_0_0_0_3_15_1x1
      (any_drop_split _ _ 24 13 c_0_0_0_0_3_15_1x2
      (c_0_0_0_0_3_15_1x3))))

theorem c_0_0_0_0_3_15_2x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 2])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_2x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 2])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_2x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 2])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_2x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 2])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_15_2 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 2]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 15, 2] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_15_2x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_3_15_2x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_3_15_2x2
      (c_0_0_0_0_3_15_2x3))))

theorem c_0_0_0_0_3_15_4x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 4])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_4x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 4])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_4x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 4])).drop 25).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_4x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 4])).drop 38).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_15_4 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 4]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 15, 4] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_15_4x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_3_15_4x1
      (any_drop_split _ _ 25 13 c_0_0_0_0_3_15_4x2
      (c_0_0_0_0_3_15_4x3))))

theorem c_0_0_0_0_3_15_5x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 5])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_5x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 5])).drop 11).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_5x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 5])).drop 22).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_5x3 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 5])).drop 33).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_5x4 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 5])).drop 43).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_15_5 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 5]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 15, 5] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_3_15_5x0
      (any_drop_split _ _ 11 11 c_0_0_0_0_3_15_5x1
      (any_drop_split _ _ 22 11 c_0_0_0_0_3_15_5x2
      (any_drop_split _ _ 33 10 c_0_0_0_0_3_15_5x3
      (c_0_0_0_0_3_15_5x4)))))

theorem c_0_0_0_0_3_15_6x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 6])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_6x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 6])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_6x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 6])).drop 25).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_6x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 6])).drop 38).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_15_6 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 6]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 15, 6] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_15_6x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_3_15_6x1
      (any_drop_split _ _ 25 13 c_0_0_0_0_3_15_6x2
      (c_0_0_0_0_3_15_6x3))))

theorem c_0_0_0_0_3_15_7x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 7])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_7x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 7])).drop 13).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_7x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 7])).drop 24).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_7x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 7])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_15_7 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 7]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 15, 7] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_15_7x0
      (any_drop_split _ _ 13 11 c_0_0_0_0_3_15_7x1
      (any_drop_split _ _ 24 13 c_0_0_0_0_3_15_7x2
      (c_0_0_0_0_3_15_7x3))))

theorem c_0_0_0_0_3_15_8x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 8])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_8x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 8])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_8x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 8])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15_8x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 8])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_15_8 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15, 8]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 15, 8] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_15_8x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_3_15_8x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_3_15_8x2
      (c_0_0_0_0_3_15_8x3))))

theorem c_0_0_0_0_4_5_38x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5, 38])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5_38x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5, 38])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_4_5_38 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5, 38]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 5, 38] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_4_5_38x0
      (c_0_0_0_0_4_5_38x1))

theorem c_0_0_0_0_0_13x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 5).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 9).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 14).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 20).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 27).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 31).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 36).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 39).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 46).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 50).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 54).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 59).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 62).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 65).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_13x16 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13])).drop 69).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_13 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 13]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 13] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_13x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_13x1
      (any_drop_split _ _ 9 5 c_0_0_0_0_0_13x2
      (any_drop_split _ _ 14 6 c_0_0_0_0_0_13x3
      (any_drop_split _ _ 20 7 c_0_0_0_0_0_13x4
      (any_drop_split _ _ 27 3 c_0_0_0_0_0_13x5
      (any_drop_split _ _ 30 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 13] 30 4 n_0_0_0_0_0_13_30)
      (any_drop_split _ _ 31 5 c_0_0_0_0_0_13x7
      (any_drop_split _ _ 36 3 c_0_0_0_0_0_13x8
      (any_drop_split _ _ 39 7 c_0_0_0_0_0_13x9
      (any_drop_split _ _ 46 4 c_0_0_0_0_0_13x10
      (any_drop_split _ _ 50 4 c_0_0_0_0_0_13x11
      (any_drop_split _ _ 54 5 c_0_0_0_0_0_13x12
      (any_drop_split _ _ 59 3 c_0_0_0_0_0_13x13
      (any_drop_split _ _ 62 3 c_0_0_0_0_0_13x14
      (any_drop_split _ _ 65 4 c_0_0_0_0_0_13x15
      (c_0_0_0_0_0_13x16)))))))))))))))))

theorem c_0_0_0_0_0_3x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 6).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 11).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 15).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 20).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 24).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 30).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 35).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 38).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 41).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 44).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 49).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 53).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 56).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 58).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3x17 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3])).drop 59).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 3]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_3x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_3x1
      (any_drop_split _ _ 6 5 c_0_0_0_0_0_3x2
      (any_drop_split _ _ 11 4 c_0_0_0_0_0_3x3
      (any_drop_split _ _ 15 5 c_0_0_0_0_0_3x4
      (any_drop_split _ _ 20 4 c_0_0_0_0_0_3x5
      (any_drop_split _ _ 24 6 c_0_0_0_0_0_3x6
      (any_drop_split _ _ 30 5 c_0_0_0_0_0_3x7
      (any_drop_split _ _ 35 3 c_0_0_0_0_0_3x8
      (any_drop_split _ _ 38 3 c_0_0_0_0_0_3x9
      (any_drop_split _ _ 41 2 c_0_0_0_0_0_3x10
      (any_drop_split _ _ 43 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 3] 43 4 n_0_0_0_0_0_3_43)
      (any_drop_split _ _ 44 5 c_0_0_0_0_0_3x12
      (any_drop_split _ _ 49 4 c_0_0_0_0_0_3x13
      (any_drop_split _ _ 53 3 c_0_0_0_0_0_3x14
      (any_drop_split _ _ 56 2 c_0_0_0_0_0_3x15
      (any_drop_split _ _ 58 1 c_0_0_0_0_0_3x16
      (c_0_0_0_0_0_3x17))))))))))))))))))

theorem c_0_0_0_0_0_8x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 5).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 9).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 19).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 25).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 31).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 35).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 39).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 46).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 50).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 53).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 57).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 62).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_8x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8])).drop 65).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_8 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 8]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 8] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_8x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_8x1
      (any_drop_split _ _ 9 5 c_0_0_0_0_0_8x2
      (any_drop_split _ _ 14 5 c_0_0_0_0_0_8x3
      (any_drop_split _ _ 19 6 c_0_0_0_0_0_8x4
      (any_drop_split _ _ 25 6 c_0_0_0_0_0_8x5
      (any_drop_split _ _ 31 4 c_0_0_0_0_0_8x6
      (any_drop_split _ _ 35 4 c_0_0_0_0_0_8x7
      (any_drop_split _ _ 39 6 c_0_0_0_0_0_8x8
      (any_drop_split _ _ 45 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 8] 45 4 n_0_0_0_0_0_8_45)
      (any_drop_split _ _ 46 4 c_0_0_0_0_0_8x10
      (any_drop_split _ _ 50 3 c_0_0_0_0_0_8x11
      (any_drop_split _ _ 53 4 c_0_0_0_0_0_8x12
      (any_drop_split _ _ 57 5 c_0_0_0_0_0_8x13
      (any_drop_split _ _ 62 3 c_0_0_0_0_0_8x14
      (c_0_0_0_0_0_8x15))))))))))))))))

theorem c_0_0_0_0_1_12x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 3).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 10).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 12).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 15).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 20).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 22).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 29).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 31).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 36).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 38).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 42).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 44).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 46).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 50).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 55).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 59).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 65).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 69).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 72).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 77).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 81).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 82).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 84).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_12x25 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12])).drop 89).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_12 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 12]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 12] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_1_12x0
      (any_drop_split _ _ 3 7 c_0_0_0_0_1_12x1
      (any_drop_split _ _ 10 2 c_0_0_0_0_1_12x2
      (any_drop_split _ _ 12 3 c_0_0_0_0_1_12x3
      (any_drop_split _ _ 15 5 c_0_0_0_0_1_12x4
      (any_drop_split _ _ 20 2 c_0_0_0_0_1_12x5
      (any_drop_split _ _ 22 7 c_0_0_0_0_1_12x6
      (any_drop_split _ _ 29 2 c_0_0_0_0_1_12x7
      (any_drop_split _ _ 31 5 c_0_0_0_0_1_12x8
      (any_drop_split _ _ 36 2 c_0_0_0_0_1_12x9
      (any_drop_split _ _ 38 4 c_0_0_0_0_1_12x10
      (any_drop_split _ _ 42 2 c_0_0_0_0_1_12x11
      (any_drop_split _ _ 44 2 c_0_0_0_0_1_12x12
      (any_drop_split _ _ 46 4 c_0_0_0_0_1_12x13
      (any_drop_split _ _ 50 5 c_0_0_0_0_1_12x14
      (any_drop_split _ _ 55 3 c_0_0_0_0_1_12x15
      (any_drop_split _ _ 58 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 12] 58 4 n_0_0_0_0_1_12_58)
      (any_drop_split _ _ 59 6 c_0_0_0_0_1_12x17
      (any_drop_split _ _ 65 4 c_0_0_0_0_1_12x18
      (any_drop_split _ _ 69 3 c_0_0_0_0_1_12x19
      (any_drop_split _ _ 72 5 c_0_0_0_0_1_12x20
      (any_drop_split _ _ 77 4 c_0_0_0_0_1_12x21
      (any_drop_split _ _ 81 1 c_0_0_0_0_1_12x22
      (any_drop_split _ _ 82 2 c_0_0_0_0_1_12x23
      (any_drop_split _ _ 84 5 c_0_0_0_0_1_12x24
      (c_0_0_0_0_1_12x25))))))))))))))))))))))))))

theorem c_0_0_0_0_1_4x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 4).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 8).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 10).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 12).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 14).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 16).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 18).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 21).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 24).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 25).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 27).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 30).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 36).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_4x16 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_4 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 4]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 4] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_1_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_1_4x1
      (any_drop_split _ _ 4 4 c_0_0_0_0_1_4x2
      (any_drop_split _ _ 8 2 c_0_0_0_0_1_4x3
      (any_drop_split _ _ 10 2 c_0_0_0_0_1_4x4
      (any_drop_split _ _ 12 2 c_0_0_0_0_1_4x5
      (any_drop_split _ _ 14 2 c_0_0_0_0_1_4x6
      (any_drop_split _ _ 16 2 c_0_0_0_0_1_4x7
      (any_drop_split _ _ 18 3 c_0_0_0_0_1_4x8
      (any_drop_split _ _ 21 3 c_0_0_0_0_1_4x9
      (any_drop_split _ _ 24 1 c_0_0_0_0_1_4x10
      (any_drop_split _ _ 25 2 c_0_0_0_0_1_4x11
      (any_drop_split _ _ 27 3 c_0_0_0_0_1_4x12
      (any_drop_split _ _ 30 5 c_0_0_0_0_1_4x13
      (any_drop_split _ _ 35 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 4] 35 4 n_0_0_0_0_1_4_35)
      (any_drop_split _ _ 36 5 c_0_0_0_0_1_4x15
      (c_0_0_0_0_1_4x16)))))))))))))))))

theorem c_0_0_0_0_1_8x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 6).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 9).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 12).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 17).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 22).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 27).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 34).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 37).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 40).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 43).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 47).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 50).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 53).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 56).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 60).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_8x19 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8])).drop 65).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_8 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 8]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 8] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_1_8x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_1_8x1
      (any_drop_split _ _ 6 3 c_0_0_0_0_1_8x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_1_8x3
      (any_drop_split _ _ 12 5 c_0_0_0_0_1_8x4
      (any_drop_split _ _ 17 5 c_0_0_0_0_1_8x5
      (any_drop_split _ _ 22 5 c_0_0_0_0_1_8x6
      (any_drop_split _ _ 27 3 c_0_0_0_0_1_8x7
      (any_drop_split _ _ 30 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 8] 30 4 n_0_0_0_0_1_8_30)
      (any_drop_split _ _ 31 3 c_0_0_0_0_1_8x9
      (any_drop_split _ _ 34 3 c_0_0_0_0_1_8x10
      (any_drop_split _ _ 37 3 c_0_0_0_0_1_8x11
      (any_drop_split _ _ 40 3 c_0_0_0_0_1_8x12
      (any_drop_split _ _ 43 4 c_0_0_0_0_1_8x13
      (any_drop_split _ _ 47 3 c_0_0_0_0_1_8x14
      (any_drop_split _ _ 50 3 c_0_0_0_0_1_8x15
      (any_drop_split _ _ 53 3 c_0_0_0_0_1_8x16
      (any_drop_split _ _ 56 4 c_0_0_0_0_1_8x17
      (any_drop_split _ _ 60 5 c_0_0_0_0_1_8x18
      (c_0_0_0_0_1_8x19))))))))))))))))))))

theorem c_0_0_0_0_2_16x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 5).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 10).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 19).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 23).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 28).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 32).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 36).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 40).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 46).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 51).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 55).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 59).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_16x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16])).drop 66).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_16 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 16]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 16] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_2_16x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_2_16x1
      (any_drop_split _ _ 10 4 c_0_0_0_0_2_16x2
      (any_drop_split _ _ 14 5 c_0_0_0_0_2_16x3
      (any_drop_split _ _ 19 4 c_0_0_0_0_2_16x4
      (any_drop_split _ _ 23 5 c_0_0_0_0_2_16x5
      (any_drop_split _ _ 28 4 c_0_0_0_0_2_16x6
      (any_drop_split _ _ 32 4 c_0_0_0_0_2_16x7
      (any_drop_split _ _ 36 4 c_0_0_0_0_2_16x8
      (any_drop_split _ _ 40 6 c_0_0_0_0_2_16x9
      (any_drop_split _ _ 46 5 c_0_0_0_0_2_16x10
      (any_drop_split _ _ 51 4 c_0_0_0_0_2_16x11
      (any_drop_split _ _ 55 3 c_0_0_0_0_2_16x12
      (any_drop_split _ _ 58 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 16] 58 4 n_0_0_0_0_2_16_58)
      (any_drop_split _ _ 59 7 c_0_0_0_0_2_16x14
      (c_0_0_0_0_2_16x15))))))))))))))))

theorem c_0_0_0_0_2_4x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 0).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 1).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 5).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 8).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 11).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 18).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 21).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 25).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 26).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 29).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 37).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_4x11 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_4 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 4]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 4] 4
    (any_drop_split _ _ 0 1 c_0_0_0_0_2_4x0
      (any_drop_split _ _ 1 4 c_0_0_0_0_2_4x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_2_4x2
      (any_drop_split _ _ 8 3 c_0_0_0_0_2_4x3
      (any_drop_split _ _ 11 7 c_0_0_0_0_2_4x4
      (any_drop_split _ _ 18 3 c_0_0_0_0_2_4x5
      (any_drop_split _ _ 21 4 c_0_0_0_0_2_4x6
      (any_drop_split _ _ 25 1 c_0_0_0_0_2_4x7
      (any_drop_split _ _ 26 3 c_0_0_0_0_2_4x8
      (any_drop_split _ _ 29 8 c_0_0_0_0_2_4x9
      (any_drop_split _ _ 37 4 c_0_0_0_0_2_4x10
      (c_0_0_0_0_2_4x11))))))))))))

theorem c_0_0_0_0_3_15x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15])).drop 0).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15])).drop 3).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_15x9 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15])).drop 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_15 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 15]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 15] 4
    (any_drop_split _ _ 0 1 c_0_0_0_0_3_15x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 15] 1 4 n_0_0_0_0_3_15_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 15] 2 4 n_0_0_0_0_3_15_2)
      (any_drop_split _ _ 3 1 c_0_0_0_0_3_15x3
      (any_drop_split _ _ 4 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 15] 4 4 n_0_0_0_0_3_15_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 15] 5 4 n_0_0_0_0_3_15_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 15] 6 4 n_0_0_0_0_3_15_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 15] 7 4 n_0_0_0_0_3_15_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 15] 8 4 n_0_0_0_0_3_15_8)
      (c_0_0_0_0_3_15x9))))))))))

theorem c_0_0_0_0_3_3x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 6).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 12).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 15).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 16).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 22).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 29).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 36).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 41).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 47).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 52).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_3x12 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3])).drop 57).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_3 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 3]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 3] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_3_3x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_3_3x1
      (any_drop_split _ _ 6 6 c_0_0_0_0_3_3x2
      (any_drop_split _ _ 12 3 c_0_0_0_0_3_3x3
      (any_drop_split _ _ 15 1 c_0_0_0_0_3_3x4
      (any_drop_split _ _ 16 6 c_0_0_0_0_3_3x5
      (any_drop_split _ _ 22 7 c_0_0_0_0_3_3x6
      (any_drop_split _ _ 29 7 c_0_0_0_0_3_3x7
      (any_drop_split _ _ 36 5 c_0_0_0_0_3_3x8
      (any_drop_split _ _ 41 6 c_0_0_0_0_3_3x9
      (any_drop_split _ _ 47 5 c_0_0_0_0_3_3x10
      (any_drop_split _ _ 52 5 c_0_0_0_0_3_3x11
      (c_0_0_0_0_3_3x12)))))))))))))

theorem c_0_0_0_0_4_5x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 4).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 7).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 10).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 14).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 16).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 18).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 25).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 27).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 34).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 36).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_5x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_5 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 5]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 5] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_4_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_4_5x1
      (any_drop_split _ _ 4 3 c_0_0_0_0_4_5x2
      (any_drop_split _ _ 7 3 c_0_0_0_0_4_5x3
      (any_drop_split _ _ 10 4 c_0_0_0_0_4_5x4
      (any_drop_split _ _ 14 2 c_0_0_0_0_4_5x5
      (any_drop_split _ _ 16 2 c_0_0_0_0_4_5x6
      (any_drop_split _ _ 18 7 c_0_0_0_0_4_5x7
      (any_drop_split _ _ 25 2 c_0_0_0_0_4_5x8
      (any_drop_split _ _ 27 4 c_0_0_0_0_4_5x9
      (any_drop_split _ _ 31 3 c_0_0_0_0_4_5x10
      (any_drop_split _ _ 34 2 c_0_0_0_0_4_5x11
      (any_drop_split _ _ 36 2 c_0_0_0_0_4_5x12
      (any_drop_split _ _ 38 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 4, 5] 38 4 n_0_0_0_0_4_5_38)
      (any_drop_split _ _ 39 2 c_0_0_0_0_4_5x14
      (c_0_0_0_0_4_5x15))))))))))))))))

end Zeros3

end PlaneGram

end Conway99
