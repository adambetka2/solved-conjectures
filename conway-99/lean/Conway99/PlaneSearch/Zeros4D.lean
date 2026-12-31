module

public import Conway99.PlaneSearch.Zeros4B

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros4

open GramSearch

theorem c_0_0_0_0_0_0_1_82x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1, 82])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1_82x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1, 82])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_1_82 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1, 82]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 1, 82] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_1_82x0
      (c_0_0_0_0_0_0_1_82x1))

theorem c_0_0_0_0_0_0_4_16x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4, 16])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4_16x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4, 16])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_4_16 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4, 16]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 4, 16] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_4_16x0
      (c_0_0_0_0_0_0_4_16x1))

theorem c_0_0_0_0_0_0_4_8x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4, 8])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4_8x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4, 8])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_4_8 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4, 8]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 4, 8] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_4_8x0
      (c_0_0_0_0_0_0_4_8x1))

theorem c_0_0_0_0_0_2_17_49x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17, 49])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17_49x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17, 49])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17_49x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17, 49])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_17_49 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17, 49]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 17, 49] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_17_49x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_2_17_49x1
      (c_0_0_0_0_0_2_17_49x2)))

theorem c_0_0_0_0_0_2_21_2x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21, 2])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21_2x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21, 2])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_21_2 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21, 2]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 21, 2] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_21_2x0
      (c_0_0_0_0_0_2_21_2x1))

theorem c_0_0_0_0_0_2_21_30x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21, 30])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21_30x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21, 30])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_21_30 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21, 30]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 21, 30] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_21_30x0
      (c_0_0_0_0_0_2_21_30x1))

theorem c_0_0_0_0_0_2_3_30x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3, 30])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3_30x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3, 30])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3_30x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3, 30])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_3_30 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3, 30]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 3, 30] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_3_30x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_2_3_30x1
      (c_0_0_0_0_0_2_3_30x2)))

theorem c_0_0_0_0_0_2_9_40x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9, 40])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9_40x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9, 40])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_9_40 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9, 40]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 9, 40] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_2_9_40x0
      (c_0_0_0_0_0_2_9_40x1))

theorem c_0_0_0_0_0_3_15_1x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 1])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_1x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 1])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_1x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 1])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_15_1 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 1]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 1] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_15_1x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_15_1x1
      (c_0_0_0_0_0_3_15_1x2)))

theorem c_0_0_0_0_0_3_15_2x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 2])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_2x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 2])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_2x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 2])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_15_2 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 2]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 2] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_15_2x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_15_2x1
      (c_0_0_0_0_0_3_15_2x2)))

theorem c_0_0_0_0_0_3_15_4x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 4])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_4x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 4])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_4x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 4])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_15_4 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 4]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 4] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_15_4x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_15_4x1
      (c_0_0_0_0_0_3_15_4x2)))

theorem c_0_0_0_0_0_3_15_5x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 5])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_5x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 5])).drop 12).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_5x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 5])).drop 25).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_5x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 5])).drop 37).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_15_5 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 5]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 5] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_3_15_5x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_0_3_15_5x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_0_3_15_5x2
      (c_0_0_0_0_0_3_15_5x3))))

theorem c_0_0_0_0_0_3_15_6x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 6])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_6x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 6])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_6x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 6])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_15_6 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 6]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 6] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_15_6x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_15_6x1
      (c_0_0_0_0_0_3_15_6x2)))

theorem c_0_0_0_0_0_3_15_7x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 7])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_7x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 7])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_7x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 7])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_15_7 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 7]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 7] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_15_7x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_15_7x1
      (c_0_0_0_0_0_3_15_7x2)))

theorem c_0_0_0_0_0_3_15_8x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 8])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_8x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 8])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15_8x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 8])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_15_8 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 8]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 15, 8] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_15_8x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_15_8x1
      (c_0_0_0_0_0_3_15_8x2)))

theorem c_0_0_0_0_0_3_9_66x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9, 66])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9_66x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9, 66])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9_66x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9, 66])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_9_66 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9, 66]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 9, 66] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_9_66x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_9_66x1
      (c_0_0_0_0_0_3_9_66x2)))

theorem c_0_0_0_0_0_0_1x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 3).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 8).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 10).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 14).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 17).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 20).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 22).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 34).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 38).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 41).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 46).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 48).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 52).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 56).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 60).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 63).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 67).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 72).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 77).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 83).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 86).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_1x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1])).drop 89).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_1 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 1]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 1] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_1x0
      (any_drop_split _ _ 3 5 c_0_0_0_0_0_0_1x1
      (any_drop_split _ _ 8 2 c_0_0_0_0_0_0_1x2
      (any_drop_split _ _ 10 4 c_0_0_0_0_0_0_1x3
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_0_1x4
      (any_drop_split _ _ 17 3 c_0_0_0_0_0_0_1x5
      (any_drop_split _ _ 20 2 c_0_0_0_0_0_0_1x6
      (any_drop_split _ _ 22 3 c_0_0_0_0_0_0_1x7
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_0_1x8
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_0_1x9
      (any_drop_split _ _ 34 4 c_0_0_0_0_0_0_1x10
      (any_drop_split _ _ 38 3 c_0_0_0_0_0_0_1x11
      (any_drop_split _ _ 41 5 c_0_0_0_0_0_0_1x12
      (any_drop_split _ _ 46 2 c_0_0_0_0_0_0_1x13
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_0_1x14
      (any_drop_split _ _ 52 4 c_0_0_0_0_0_0_1x15
      (any_drop_split _ _ 56 4 c_0_0_0_0_0_0_1x16
      (any_drop_split _ _ 60 3 c_0_0_0_0_0_0_1x17
      (any_drop_split _ _ 63 4 c_0_0_0_0_0_0_1x18
      (any_drop_split _ _ 67 5 c_0_0_0_0_0_0_1x19
      (any_drop_split _ _ 72 5 c_0_0_0_0_0_0_1x20
      (any_drop_split _ _ 77 5 c_0_0_0_0_0_0_1x21
      (any_drop_split _ _ 82 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 1] 82 3 n_0_0_0_0_0_0_1_82)
      (any_drop_split _ _ 83 3 c_0_0_0_0_0_0_1x23
      (any_drop_split _ _ 86 3 c_0_0_0_0_0_0_1x24
      (c_0_0_0_0_0_0_1x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_0_4x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 2).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 4).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 6).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 7).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 9).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 17).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 18).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 19).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 21).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 23).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 26).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 29).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 31).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_4x17 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4])).drop 33).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_4 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 4]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 4] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_0_4x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_0_4x1
      (any_drop_split _ _ 4 2 c_0_0_0_0_0_0_4x2
      (any_drop_split _ _ 6 1 c_0_0_0_0_0_0_4x3
      (any_drop_split _ _ 7 1 c_0_0_0_0_0_0_4x4
      (any_drop_split _ _ 8 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 4] 8 3 n_0_0_0_0_0_0_4_8)
      (any_drop_split _ _ 9 4 c_0_0_0_0_0_0_4x6
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_0_4x7
      (any_drop_split _ _ 16 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 4] 16 3 n_0_0_0_0_0_0_4_16)
      (any_drop_split _ _ 17 1 c_0_0_0_0_0_0_4x9
      (any_drop_split _ _ 18 1 c_0_0_0_0_0_0_4x10
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_0_4x11
      (any_drop_split _ _ 21 2 c_0_0_0_0_0_0_4x12
      (any_drop_split _ _ 23 3 c_0_0_0_0_0_0_4x13
      (any_drop_split _ _ 26 3 c_0_0_0_0_0_0_4x14
      (any_drop_split _ _ 29 2 c_0_0_0_0_0_0_4x15
      (any_drop_split _ _ 31 2 c_0_0_0_0_0_0_4x16
      (c_0_0_0_0_0_0_4x17))))))))))))))))))

theorem c_0_0_0_0_0_2_17x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 0).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 6).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 10).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 14).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 20).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 24).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 30).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 36).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 41).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 50).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_17x11 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17])).drop 55).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_17 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 17]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 17] 3
    (any_drop_split _ _ 0 6 c_0_0_0_0_0_2_17x0
      (any_drop_split _ _ 6 4 c_0_0_0_0_0_2_17x1
      (any_drop_split _ _ 10 4 c_0_0_0_0_0_2_17x2
      (any_drop_split _ _ 14 6 c_0_0_0_0_0_2_17x3
      (any_drop_split _ _ 20 4 c_0_0_0_0_0_2_17x4
      (any_drop_split _ _ 24 6 c_0_0_0_0_0_2_17x5
      (any_drop_split _ _ 30 6 c_0_0_0_0_0_2_17x6
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_2_17x7
      (any_drop_split _ _ 41 8 c_0_0_0_0_0_2_17x8
      (any_drop_split _ _ 49 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 17] 49 3 n_0_0_0_0_0_2_17_49)
      (any_drop_split _ _ 50 5 c_0_0_0_0_0_2_17x10
      (c_0_0_0_0_0_2_17x11))))))))))))

theorem c_0_0_0_0_0_2_19x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 0).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 1).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 5).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 8).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 16).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 20).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 37).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_19x11 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_19 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 19]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 19] 3
    (any_drop_split _ _ 0 1 c_0_0_0_0_0_2_19x0
      (any_drop_split _ _ 1 4 c_0_0_0_0_0_2_19x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_0_2_19x2
      (any_drop_split _ _ 8 5 c_0_0_0_0_0_2_19x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_2_19x4
      (any_drop_split _ _ 16 4 c_0_0_0_0_0_2_19x5
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_2_19x6
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_2_19x7
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_2_19x8
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_2_19x9
      (any_drop_split _ _ 37 4 c_0_0_0_0_0_2_19x10
      (c_0_0_0_0_0_2_19x11))))))))))))

theorem c_0_0_0_0_0_2_2x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 7).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 10).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 16).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 21).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 22).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 26).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 32).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 40).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 44).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 49).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 52).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 56).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 60).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 63).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 65).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 70).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 74).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 78).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 83).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 87).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_2x24 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_2 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 2]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 2] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_2_2x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_2_2x1
      (any_drop_split _ _ 7 3 c_0_0_0_0_0_2_2x2
      (any_drop_split _ _ 10 3 c_0_0_0_0_0_2_2x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_2_2x4
      (any_drop_split _ _ 16 5 c_0_0_0_0_0_2_2x5
      (any_drop_split _ _ 21 1 c_0_0_0_0_0_2_2x6
      (any_drop_split _ _ 22 4 c_0_0_0_0_0_2_2x7
      (any_drop_split _ _ 26 6 c_0_0_0_0_0_2_2x8
      (any_drop_split _ _ 32 3 c_0_0_0_0_0_2_2x9
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_2_2x10
      (any_drop_split _ _ 40 4 c_0_0_0_0_0_2_2x11
      (any_drop_split _ _ 44 5 c_0_0_0_0_0_2_2x12
      (any_drop_split _ _ 49 3 c_0_0_0_0_0_2_2x13
      (any_drop_split _ _ 52 4 c_0_0_0_0_0_2_2x14
      (any_drop_split _ _ 56 4 c_0_0_0_0_0_2_2x15
      (any_drop_split _ _ 60 3 c_0_0_0_0_0_2_2x16
      (any_drop_split _ _ 63 2 c_0_0_0_0_0_2_2x17
      (any_drop_split _ _ 65 5 c_0_0_0_0_0_2_2x18
      (any_drop_split _ _ 70 4 c_0_0_0_0_0_2_2x19
      (any_drop_split _ _ 74 4 c_0_0_0_0_0_2_2x20
      (any_drop_split _ _ 78 5 c_0_0_0_0_0_2_2x21
      (any_drop_split _ _ 83 4 c_0_0_0_0_0_2_2x22
      (any_drop_split _ _ 87 3 c_0_0_0_0_0_2_2x23
      (c_0_0_0_0_0_2_2x24)))))))))))))))))))))))))

theorem c_0_0_0_0_0_2_21x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 0).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 1).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 3).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 6).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 8).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 11).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 13).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 15).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 18).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 21).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 23).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 25).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 27).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 31).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_21x16 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21])).drop 32).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_21 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 21]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 21] 3
    (any_drop_split _ _ 0 1 c_0_0_0_0_0_2_21x0
      (any_drop_split _ _ 1 1 c_0_0_0_0_0_2_21x1
      (any_drop_split _ _ 2 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 21] 2 3 n_0_0_0_0_0_2_21_2)
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_2_21x3
      (any_drop_split _ _ 6 2 c_0_0_0_0_0_2_21x4
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_2_21x5
      (any_drop_split _ _ 11 2 c_0_0_0_0_0_2_21x6
      (any_drop_split _ _ 13 2 c_0_0_0_0_0_2_21x7
      (any_drop_split _ _ 15 3 c_0_0_0_0_0_2_21x8
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_2_21x9
      (any_drop_split _ _ 21 2 c_0_0_0_0_0_2_21x10
      (any_drop_split _ _ 23 2 c_0_0_0_0_0_2_21x11
      (any_drop_split _ _ 25 2 c_0_0_0_0_0_2_21x12
      (any_drop_split _ _ 27 3 c_0_0_0_0_0_2_21x13
      (any_drop_split _ _ 30 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 21] 30 3 n_0_0_0_0_0_2_21_30)
      (any_drop_split _ _ 31 1 c_0_0_0_0_0_2_21x15
      (c_0_0_0_0_0_2_21x16)))))))))))))))))

theorem c_0_0_0_0_0_2_3x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 5).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 9).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 15).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 21).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 28).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 31).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 36).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 40).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 45).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 50).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 54).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 58).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 64).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_3x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3])).drop 68).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_3 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 3]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 3] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_2_3x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_2_3x1
      (any_drop_split _ _ 9 6 c_0_0_0_0_0_2_3x2
      (any_drop_split _ _ 15 6 c_0_0_0_0_0_2_3x3
      (any_drop_split _ _ 21 7 c_0_0_0_0_0_2_3x4
      (any_drop_split _ _ 28 2 c_0_0_0_0_0_2_3x5
      (any_drop_split _ _ 30 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 3] 30 3 n_0_0_0_0_0_2_3_30)
      (any_drop_split _ _ 31 5 c_0_0_0_0_0_2_3x7
      (any_drop_split _ _ 36 4 c_0_0_0_0_0_2_3x8
      (any_drop_split _ _ 40 5 c_0_0_0_0_0_2_3x9
      (any_drop_split _ _ 45 5 c_0_0_0_0_0_2_3x10
      (any_drop_split _ _ 50 4 c_0_0_0_0_0_2_3x11
      (any_drop_split _ _ 54 4 c_0_0_0_0_0_2_3x12
      (any_drop_split _ _ 58 6 c_0_0_0_0_0_2_3x13
      (any_drop_split _ _ 64 4 c_0_0_0_0_0_2_3x14
      (c_0_0_0_0_0_2_3x15))))))))))))))))

theorem c_0_0_0_0_0_2_9x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 2).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 5).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 7).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 10).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 16).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 18).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 21).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 24).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 26).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 28).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 32).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_9x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_9 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 9]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 9] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_2_9x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_0_2_9x1
      (any_drop_split _ _ 5 2 c_0_0_0_0_0_2_9x2
      (any_drop_split _ _ 7 3 c_0_0_0_0_0_2_9x3
      (any_drop_split _ _ 10 3 c_0_0_0_0_0_2_9x4
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_2_9x5
      (any_drop_split _ _ 16 2 c_0_0_0_0_0_2_9x6
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_2_9x7
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_2_9x8
      (any_drop_split _ _ 24 2 c_0_0_0_0_0_2_9x9
      (any_drop_split _ _ 26 2 c_0_0_0_0_0_2_9x10
      (any_drop_split _ _ 28 4 c_0_0_0_0_0_2_9x11
      (any_drop_split _ _ 32 3 c_0_0_0_0_0_2_9x12
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_2_9x13
      (any_drop_split _ _ 40 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 9] 40 3 n_0_0_0_0_0_2_9_40)
      (c_0_0_0_0_0_2_9x15))))))))))))))))

theorem c_0_0_0_0_0_3_12x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 4).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 13).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 18).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 21).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 24).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 28).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 33).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 42).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 48).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 50).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 51).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_12x12 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12])).drop 57).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_12 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 12]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 12] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_3_12x0
      (any_drop_split _ _ 4 9 c_0_0_0_0_0_3_12x1
      (any_drop_split _ _ 13 5 c_0_0_0_0_0_3_12x2
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_3_12x3
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_3_12x4
      (any_drop_split _ _ 24 4 c_0_0_0_0_0_3_12x5
      (any_drop_split _ _ 28 5 c_0_0_0_0_0_3_12x6
      (any_drop_split _ _ 33 9 c_0_0_0_0_0_3_12x7
      (any_drop_split _ _ 42 6 c_0_0_0_0_0_3_12x8
      (any_drop_split _ _ 48 2 c_0_0_0_0_0_3_12x9
      (any_drop_split _ _ 50 1 c_0_0_0_0_0_3_12x10
      (any_drop_split _ _ 51 6 c_0_0_0_0_0_3_12x11
      (c_0_0_0_0_0_3_12x12)))))))))))))

theorem c_0_0_0_0_0_3_15x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15])).drop 0).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15])).drop 3).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_15x9 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15])).drop 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_15 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 15]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 15] 3
    (any_drop_split _ _ 0 1 c_0_0_0_0_0_3_15x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 15] 1 3 n_0_0_0_0_0_3_15_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 15] 2 3 n_0_0_0_0_0_3_15_2)
      (any_drop_split _ _ 3 1 c_0_0_0_0_0_3_15x3
      (any_drop_split _ _ 4 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 15] 4 3 n_0_0_0_0_0_3_15_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 15] 5 3 n_0_0_0_0_0_3_15_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 15] 6 3 n_0_0_0_0_0_3_15_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 15] 7 3 n_0_0_0_0_0_3_15_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 15] 8 3 n_0_0_0_0_0_3_15_8)
      (c_0_0_0_0_0_3_15x9))))))))))

theorem c_0_0_0_0_0_3_9x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 0).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 6).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 11).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 15).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 19).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 24).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 27).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 32).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 35).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 42).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 46).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 51).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 59).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_9x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 65).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_3_9 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9])).drop 67).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_9 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 9]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 9] 3
    (any_drop_split _ _ 0 6 c_0_0_0_0_0_3_9x0
      (any_drop_split _ _ 6 5 c_0_0_0_0_0_3_9x1
      (any_drop_split _ _ 11 4 c_0_0_0_0_0_3_9x2
      (any_drop_split _ _ 15 4 c_0_0_0_0_0_3_9x3
      (any_drop_split _ _ 19 5 c_0_0_0_0_0_3_9x4
      (any_drop_split _ _ 24 3 c_0_0_0_0_0_3_9x5
      (any_drop_split _ _ 27 5 c_0_0_0_0_0_3_9x6
      (any_drop_split _ _ 32 3 c_0_0_0_0_0_3_9x7
      (any_drop_split _ _ 35 7 c_0_0_0_0_0_3_9x8
      (any_drop_split _ _ 42 4 c_0_0_0_0_0_3_9x9
      (any_drop_split _ _ 46 5 c_0_0_0_0_0_3_9x10
      (any_drop_split _ _ 51 8 c_0_0_0_0_0_3_9x11
      (any_drop_split _ _ 59 6 c_0_0_0_0_0_3_9x12
      (any_drop_split _ _ 65 1 c_0_0_0_0_0_3_9x13
      (any_drop_split _ _ 66 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 9] 66 3 n_0_0_0_0_0_3_9_66)
      (t_0_0_0_0_0_3_9))))))))))))))))

end Zeros4

end PlaneGram

end Conway99
