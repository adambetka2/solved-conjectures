module

public import Conway99.PlaneSearch.Zeros1E

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem c_0_0_0_13_54_0x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 0, 13, 54, 0])).drop 0).take 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_13_54_0x1 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 0, 13, 54, 0])).drop 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_13_54_0 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 0, 13, 54, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 13, 54, 0] 4
    (any_drop_split _ _ 0 5 c_0_0_0_13_54_0x0
      (c_0_0_0_13_54_0x1))

theorem c_0_0_0_13_30x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 30])).drop 0).take 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_13_30x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 30])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_13_30 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 30]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 13, 30] 5
    (any_drop_split _ _ 0 14 c_0_0_0_13_30x0
      (c_0_0_0_13_30x1))

theorem c_0_0_0_13_54x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 54])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_13_54x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 54])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_13_54x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 54])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_13_54x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 54])).drop 5).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_13_54x5 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 54])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_13_54 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 13, 54]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 13, 54] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 0, 13, 54] 0 5 n_0_0_0_13_54_0)
      (any_drop_split _ _ 1 1 c_0_0_0_13_54x1
      (any_drop_split _ _ 2 2 c_0_0_0_13_54x2
      (any_drop_split _ _ 4 1 c_0_0_0_13_54x3
      (any_drop_split _ _ 5 2 c_0_0_0_13_54x4
      (c_0_0_0_13_54x5))))))

theorem c_0_0_0_9_36x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 9, 36])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_36x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 9, 36])).drop 1).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_36x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 9, 36])).drop 5).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_36x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 9, 36])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_9_36 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 9, 36]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 9, 36] 5
    (any_drop_split _ _ 0 1 c_0_0_0_9_36x0
      (any_drop_split _ _ 1 4 c_0_0_0_9_36x1
      (any_drop_split _ _ 5 4 c_0_0_0_9_36x2
      (c_0_0_0_9_36x3))))

theorem c_0_0_0_9_37x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 9, 37])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_9_37x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 9, 37])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_9_37 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 9, 37]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 9, 37] 5
    (any_drop_split _ _ 0 2 c_0_0_0_9_37x0
      (c_0_0_0_9_37x1))

theorem c_0_0_1_0_10x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 10])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_10x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 10])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 0, 10] 5
    (any_drop_split _ _ 0 4 c_0_0_1_0_10x0
      (c_0_0_1_0_10x1))

theorem c_0_0_1_0_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 12])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_12x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 12])).drop 1).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_12x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 12])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 0, 12] 5
    (any_drop_split _ _ 0 1 c_0_0_1_0_12x0
      (any_drop_split _ _ 1 2 c_0_0_1_0_12x1
      (c_0_0_1_0_12x2)))

theorem c_0_0_1_0_16x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 16])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_16x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 16])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_16 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 16]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 0, 16] 5
    (any_drop_split _ _ 0 3 c_0_0_1_0_16x0
      (c_0_0_1_0_16x1))

theorem c_0_0_1_0_4x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 4])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_4x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 4])).drop 7).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_4x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 4])).drop 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_4 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 0, 4] 5
    (any_drop_split _ _ 0 7 c_0_0_1_0_4x0
      (any_drop_split _ _ 7 8 c_0_0_1_0_4x1
      (c_0_0_1_0_4x2)))

theorem c_0_0_1_0_44x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 44])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_44x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 44])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 0, 44] 5
    (any_drop_split _ _ 0 2 c_0_0_1_0_44x0
      (c_0_0_1_0_44x1))

theorem c_0_0_1_0_46x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 46])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_46x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 46])).drop 1).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_46x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 46])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_46 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 46]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 0, 46] 5
    (any_drop_split _ _ 0 1 c_0_0_1_0_46x0
      (any_drop_split _ _ 1 5 c_0_0_1_0_46x1
      (c_0_0_1_0_46x2)))

theorem c_0_0_1_0_67x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 67])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_0_67x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 67])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_0_67 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 0, 67]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 0, 67] 5
    (any_drop_split _ _ 0 3 c_0_0_1_0_67x0
      (c_0_0_1_0_67x1))

theorem c_0_0_1_15_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 15, 1])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_15_1x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 15, 1])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_15_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 15, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 15, 1] 5
    (any_drop_split _ _ 0 3 c_0_0_1_15_1x0
      (c_0_0_1_15_1x1))

theorem c_0_0_1_15_61x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 15, 61])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_15_61 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 15, 61]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 15, 61] 5
    (c_0_0_1_15_61x0)

theorem c_0_0_1_15_65x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 15, 65])).drop 0).take 13).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_15_65x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 15, 65])).drop 13).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_15_65 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 15, 65]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 15, 65] 5
    (any_drop_split _ _ 0 13 c_0_0_1_15_65x0
      (c_0_0_1_15_65x1))

theorem c_0_0_2_12_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 0])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_0x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 0])).drop 4).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_0x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 0])).drop 10).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_0x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 0])).drop 14).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_0x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 0])).drop 21).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_0x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 0])).drop 30).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_0x6 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 0])).drop 34).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_12_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_2_12_0x0
      (any_drop_split _ _ 4 6 c_0_0_2_12_0x1
      (any_drop_split _ _ 10 4 c_0_0_2_12_0x2
      (any_drop_split _ _ 14 7 c_0_0_2_12_0x3
      (any_drop_split _ _ 21 9 c_0_0_2_12_0x4
      (any_drop_split _ _ 30 4 c_0_0_2_12_0x5
      (c_0_0_2_12_0x6)))))))

theorem c_0_0_2_12_11x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 11])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_11x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 11])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_12_11 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12, 11] 5
    (any_drop_split _ _ 0 5 c_0_0_2_12_11x0
      (c_0_0_2_12_11x1))

theorem c_0_0_2_12_24x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 24])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_24x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 24])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_12_24 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12, 24] 5
    (any_drop_split _ _ 0 3 c_0_0_2_12_24x0
      (c_0_0_2_12_24x1))

theorem c_0_0_2_12_32x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 32])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_32x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 32])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_12_32 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 32]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12, 32] 5
    (any_drop_split _ _ 0 4 c_0_0_2_12_32x0
      (c_0_0_2_12_32x1))

theorem c_0_0_2_12_45x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 45])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_45x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 45])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_12_45 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 45]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12, 45] 5
    (any_drop_split _ _ 0 4 c_0_0_2_12_45x0
      (c_0_0_2_12_45x1))

theorem c_0_0_2_12_49x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 49])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_49x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 49])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_12_49 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 49]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12, 49] 5
    (any_drop_split _ _ 0 5 c_0_0_2_12_49x0
      (c_0_0_2_12_49x1))

theorem c_0_0_2_12_56x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 6).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 8).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 10).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 12).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x7 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 14).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x8 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 16).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x9 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 18).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x10 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 20).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_56x11 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56])).drop 22).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_12_56 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 56]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12, 56] 5
    (any_drop_split _ _ 0 2 c_0_0_2_12_56x0
      (any_drop_split _ _ 2 2 c_0_0_2_12_56x1
      (any_drop_split _ _ 4 2 c_0_0_2_12_56x2
      (any_drop_split _ _ 6 2 c_0_0_2_12_56x3
      (any_drop_split _ _ 8 2 c_0_0_2_12_56x4
      (any_drop_split _ _ 10 2 c_0_0_2_12_56x5
      (any_drop_split _ _ 12 2 c_0_0_2_12_56x6
      (any_drop_split _ _ 14 2 c_0_0_2_12_56x7
      (any_drop_split _ _ 16 2 c_0_0_2_12_56x8
      (any_drop_split _ _ 18 2 c_0_0_2_12_56x9
      (any_drop_split _ _ 20 2 c_0_0_2_12_56x10
      (c_0_0_2_12_56x11))))))))))))

theorem c_0_0_2_12_7x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 7])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_12_7x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 7])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_12_7 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 12, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12, 7] 5
    (any_drop_split _ _ 0 4 c_0_0_2_12_7x0
      (c_0_0_2_12_7x1))

theorem c_0_0_2_7_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 12])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_7_12x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 12])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_7_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 7, 12] 5
    (any_drop_split _ _ 0 5 c_0_0_2_7_12x0
      (c_0_0_2_7_12x1))

theorem c_0_0_2_7_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 2])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_7_2x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 2])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_7_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 7, 2] 5
    (any_drop_split _ _ 0 3 c_0_0_2_7_2x0
      (c_0_0_2_7_2x1))

theorem c_0_0_2_7_44x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 44])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_7_44x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 44])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_7_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 7, 44] 5
    (any_drop_split _ _ 0 4 c_0_0_2_7_44x0
      (c_0_0_2_7_44x1))

theorem c_0_0_2_7_54x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 54])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_7_54x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 54])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_7_54 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 54]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 7, 54] 5
    (any_drop_split _ _ 0 4 c_0_0_2_7_54x0
      (c_0_0_2_7_54x1))

theorem c_0_0_2_7_65x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 65])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_7_65x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 65])).drop 7).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_7_65x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 65])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_7_65 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 7, 65]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 7, 65] 5
    (any_drop_split _ _ 0 7 c_0_0_2_7_65x0
      (any_drop_split _ _ 7 7 c_0_0_2_7_65x1
      (c_0_0_2_7_65x2)))

theorem c_0_0_2_8_15x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 8, 15])).drop 0).take 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_8_15x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 8, 15])).drop 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_8_15 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 8, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 8, 15] 5
    (any_drop_split _ _ 0 15 c_0_0_2_8_15x0
      (c_0_0_2_8_15x1))

theorem c_0_0_3_12_47x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 12, 47])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_12_47 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 12, 47]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 12, 47] 5
    (c_0_0_3_12_47x0)

theorem c_0_0_3_14_15x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 14, 15])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_14_15 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 14, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 14, 15] 5
    (c_0_0_3_14_15x0)

theorem c_0_0_3_14_18x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 14, 18])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_14_18 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 14, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 14, 18] 5
    (c_0_0_3_14_18x0)

theorem c_0_0_3_5_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 1])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_1x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 1])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_5_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 5, 1] 5
    (any_drop_split _ _ 0 8 c_0_0_3_5_1x0
      (c_0_0_3_5_1x1))

theorem c_0_0_3_5_25x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 25])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_25x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 25])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_5_25 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 25]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 5, 25] 5
    (any_drop_split _ _ 0 6 c_0_0_3_5_25x0
      (c_0_0_3_5_25x1))

theorem c_0_0_3_5_27x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 27])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_27x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 27])).drop 6).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_27x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 27])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_5_27 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 27]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 5, 27] 5
    (any_drop_split _ _ 0 6 c_0_0_3_5_27x0
      (any_drop_split _ _ 6 8 c_0_0_3_5_27x1
      (c_0_0_3_5_27x2)))

theorem c_0_0_3_5_49x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 49])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_49x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 49])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_5_49 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 49]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 5, 49] 5
    (any_drop_split _ _ 0 4 c_0_0_3_5_49x0
      (c_0_0_3_5_49x1))

theorem c_0_0_3_5_53x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 53])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_5_53 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 53]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 5, 53] 5
    (c_0_0_3_5_53x0)

theorem c_0_0_3_5_65x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 65])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_5_65 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 65]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 5, 65] 5
    (c_0_0_3_5_65x0)

theorem c_0_0_3_5_69x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 69])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_69x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 69])).drop 8).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_69x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 69])).drop 16).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_69x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 69])).drop 24).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_69x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 69])).drop 28).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_5_69x5 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 69])).drop 32).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_5_69 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 5, 69]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 5, 69] 5
    (any_drop_split _ _ 0 8 c_0_0_3_5_69x0
      (any_drop_split _ _ 8 8 c_0_0_3_5_69x1
      (any_drop_split _ _ 16 8 c_0_0_3_5_69x2
      (any_drop_split _ _ 24 4 c_0_0_3_5_69x3
      (any_drop_split _ _ 28 4 c_0_0_3_5_69x4
      (c_0_0_3_5_69x5))))))

theorem c_0_0_4_1_16x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 1, 16])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_1_16x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 1, 16])).drop 1).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_1_16x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 1, 16])).drop 5).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_1_16x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 1, 16])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_1_16 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 1, 16]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 1, 16] 5
    (any_drop_split _ _ 0 1 c_0_0_4_1_16x0
      (any_drop_split _ _ 1 4 c_0_0_4_1_16x1
      (any_drop_split _ _ 5 4 c_0_0_4_1_16x2
      (c_0_0_4_1_16x3))))

theorem c_0_0_4_1_21x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 1, 21])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_1_21x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 1, 21])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_1_21 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 1, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 1, 21] 5
    (any_drop_split _ _ 0 2 c_0_0_4_1_21x0
      (c_0_0_4_1_21x1))

theorem c_0_0_0_13x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 13])).drop 0).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_13x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 13])).drop 15).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_13x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 13])).drop 31).take 17).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_13x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 13])).drop 48).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_13x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 13])).drop 55).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_13x7 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 13])).drop 63).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_13 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 13]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 13] 6
    (any_drop_split _ _ 0 15 c_0_0_0_13x0
      (any_drop_split _ _ 15 15 c_0_0_0_13x1
      (any_drop_split _ _ 30 1 (heavy_step (specP 1 4) [0, 0, 0, 13] 30 6 n_0_0_0_13_30)
      (any_drop_split _ _ 31 17 c_0_0_0_13x3
      (any_drop_split _ _ 48 6 c_0_0_0_13x4
      (any_drop_split _ _ 54 1 (heavy_step (specP 1 4) [0, 0, 0, 13] 54 6 n_0_0_0_13_54)
      (any_drop_split _ _ 55 8 c_0_0_0_13x6
      (c_0_0_0_13x7))))))))

theorem c_0_0_0_9x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 0).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 3).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 6).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 9).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 14).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 17).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 23).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 29).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_9x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 9])).drop 38).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_9 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 9]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 9] 6
    (any_drop_split _ _ 0 3 c_0_0_0_9x0
      (any_drop_split _ _ 3 3 c_0_0_0_9x1
      (any_drop_split _ _ 6 3 c_0_0_0_9x2
      (any_drop_split _ _ 9 5 c_0_0_0_9x3
      (any_drop_split _ _ 14 3 c_0_0_0_9x4
      (any_drop_split _ _ 17 6 c_0_0_0_9x5
      (any_drop_split _ _ 23 6 c_0_0_0_9x6
      (any_drop_split _ _ 29 7 c_0_0_0_9x7
      (any_drop_split _ _ 36 1 (heavy_step (specP 1 4) [0, 0, 0, 9] 36 6 n_0_0_0_9_36)
      (any_drop_split _ _ 37 1 (heavy_step (specP 1 4) [0, 0, 0, 9] 37 6 n_0_0_0_9_37)
      (c_0_0_0_9x10)))))))))))

theorem c_0_0_1_0x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 5).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 11).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 13).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 17).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 21).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 29).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 39).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 45).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 47).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 56).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 63).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 68).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 81).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 84).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_0x22 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 0])).drop 88).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 0] 6
    (any_drop_split _ _ 0 4 c_0_0_1_0x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 1, 0] 4 6 n_0_0_1_0_4)
      (any_drop_split _ _ 5 5 c_0_0_1_0x2
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 1, 0] 10 6 n_0_0_1_0_10)
      (any_drop_split _ _ 11 1 c_0_0_1_0x4
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 1, 0] 12 6 n_0_0_1_0_12)
      (any_drop_split _ _ 13 3 c_0_0_1_0x6
      (any_drop_split _ _ 16 1 (heavy_step (specP 1 4) [0, 0, 1, 0] 16 6 n_0_0_1_0_16)
      (any_drop_split _ _ 17 4 c_0_0_1_0x8
      (any_drop_split _ _ 21 8 c_0_0_1_0x9
      (any_drop_split _ _ 29 10 c_0_0_1_0x10
      (any_drop_split _ _ 39 5 c_0_0_1_0x11
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 1, 0] 44 6 n_0_0_1_0_44)
      (any_drop_split _ _ 45 1 c_0_0_1_0x13
      (any_drop_split _ _ 46 1 (heavy_step (specP 1 4) [0, 0, 1, 0] 46 6 n_0_0_1_0_46)
      (any_drop_split _ _ 47 9 c_0_0_1_0x15
      (any_drop_split _ _ 56 7 c_0_0_1_0x16
      (any_drop_split _ _ 63 4 c_0_0_1_0x17
      (any_drop_split _ _ 67 1 (heavy_step (specP 1 4) [0, 0, 1, 0] 67 6 n_0_0_1_0_67)
      (any_drop_split _ _ 68 13 c_0_0_1_0x19
      (any_drop_split _ _ 81 3 c_0_0_1_0x20
      (any_drop_split _ _ 84 4 c_0_0_1_0x21
      (c_0_0_1_0x22)))))))))))))))))))))))

theorem c_0_0_1_15x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 15])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_15x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 15])).drop 2).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_15x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 15])).drop 17).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_15x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 15])).drop 32).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_15x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 15])).drop 37).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_15x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 15])).drop 48).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_15x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 15])).drop 62).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_15x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 15])).drop 66).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_15 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 15] 6
    (any_drop_split _ _ 0 1 c_0_0_1_15x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 1, 15] 1 6 n_0_0_1_15_1)
      (any_drop_split _ _ 2 15 c_0_0_1_15x2
      (any_drop_split _ _ 17 15 c_0_0_1_15x3
      (any_drop_split _ _ 32 5 c_0_0_1_15x4
      (any_drop_split _ _ 37 11 c_0_0_1_15x5
      (any_drop_split _ _ 48 13 c_0_0_1_15x6
      (any_drop_split _ _ 61 1 (heavy_step (specP 1 4) [0, 0, 1, 15] 61 6 n_0_0_1_15_61)
      (any_drop_split _ _ 62 3 c_0_0_1_15x8
      (any_drop_split _ _ 65 1 (heavy_step (specP 1 4) [0, 0, 1, 15] 65 6 n_0_0_1_15_65)
      (c_0_0_1_15x10)))))))))))

theorem c_0_0_2_12x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 1).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 8).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 12).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 21).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 25).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 33).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 43).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 46).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 50).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 57).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 69).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 78).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_12x20 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 12])).drop 82).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_12 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 12] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 2, 12] 0 6 n_0_0_2_12_0)
      (any_drop_split _ _ 1 6 c_0_0_2_12x1
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 2, 12] 7 6 n_0_0_2_12_7)
      (any_drop_split _ _ 8 3 c_0_0_2_12x3
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 2, 12] 11 6 n_0_0_2_12_11)
      (any_drop_split _ _ 12 9 c_0_0_2_12x5
      (any_drop_split _ _ 21 3 c_0_0_2_12x6
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 2, 12] 24 6 n_0_0_2_12_24)
      (any_drop_split _ _ 25 7 c_0_0_2_12x8
      (any_drop_split _ _ 32 1 (heavy_step (specP 1 4) [0, 0, 2, 12] 32 6 n_0_0_2_12_32)
      (any_drop_split _ _ 33 10 c_0_0_2_12x10
      (any_drop_split _ _ 43 2 c_0_0_2_12x11
      (any_drop_split _ _ 45 1 (heavy_step (specP 1 4) [0, 0, 2, 12] 45 6 n_0_0_2_12_45)
      (any_drop_split _ _ 46 3 c_0_0_2_12x13
      (any_drop_split _ _ 49 1 (heavy_step (specP 1 4) [0, 0, 2, 12] 49 6 n_0_0_2_12_49)
      (any_drop_split _ _ 50 6 c_0_0_2_12x15
      (any_drop_split _ _ 56 1 (heavy_step (specP 1 4) [0, 0, 2, 12] 56 6 n_0_0_2_12_56)
      (any_drop_split _ _ 57 12 c_0_0_2_12x17
      (any_drop_split _ _ 69 9 c_0_0_2_12x18
      (any_drop_split _ _ 78 4 c_0_0_2_12x19
      (c_0_0_2_12x20)))))))))))))))))))))

theorem c_0_0_2_7x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 3).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 8).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 13).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 23).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 35).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 40).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 41).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 45).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 55).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 63).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 66).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 77).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 79).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 80).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_7x20 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 7])).drop 86).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_7 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 7] 6
    (any_drop_split _ _ 0 2 c_0_0_2_7x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 2, 7] 2 6 n_0_0_2_7_2)
      (any_drop_split _ _ 3 5 c_0_0_2_7x2
      (any_drop_split _ _ 8 4 c_0_0_2_7x3
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 2, 7] 12 6 n_0_0_2_7_12)
      (any_drop_split _ _ 13 10 c_0_0_2_7x5
      (any_drop_split _ _ 23 12 c_0_0_2_7x6
      (any_drop_split _ _ 35 5 c_0_0_2_7x7
      (any_drop_split _ _ 40 1 c_0_0_2_7x8
      (any_drop_split _ _ 41 3 c_0_0_2_7x9
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 2, 7] 44 6 n_0_0_2_7_44)
      (any_drop_split _ _ 45 9 c_0_0_2_7x11
      (any_drop_split _ _ 54 1 (heavy_step (specP 1 4) [0, 0, 2, 7] 54 6 n_0_0_2_7_54)
      (any_drop_split _ _ 55 8 c_0_0_2_7x13
      (any_drop_split _ _ 63 2 c_0_0_2_7x14
      (any_drop_split _ _ 65 1 (heavy_step (specP 1 4) [0, 0, 2, 7] 65 6 n_0_0_2_7_65)
      (any_drop_split _ _ 66 11 c_0_0_2_7x16
      (any_drop_split _ _ 77 2 c_0_0_2_7x17
      (any_drop_split _ _ 79 1 c_0_0_2_7x18
      (any_drop_split _ _ 80 6 c_0_0_2_7x19
      (c_0_0_2_7x20)))))))))))))))))))))

theorem c_0_0_2_8x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 6).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 8).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 14).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 16).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 27).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 28).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 40).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 49).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_8x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 8])).drop 61).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_8 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 8] 6
    (any_drop_split _ _ 0 6 c_0_0_2_8x0
      (any_drop_split _ _ 6 2 c_0_0_2_8x1
      (any_drop_split _ _ 8 6 c_0_0_2_8x2
      (any_drop_split _ _ 14 1 c_0_0_2_8x3
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 2, 8] 15 6 n_0_0_2_8_15)
      (any_drop_split _ _ 16 11 c_0_0_2_8x5
      (any_drop_split _ _ 27 1 c_0_0_2_8x6
      (any_drop_split _ _ 28 12 c_0_0_2_8x7
      (any_drop_split _ _ 40 9 c_0_0_2_8x8
      (any_drop_split _ _ 49 12 c_0_0_2_8x9
      (c_0_0_2_8x10)))))))))))

theorem c_0_0_3_12x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 12])).drop 0).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_12x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 12])).drop 12).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_12x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 12])).drop 21).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_12x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 12])).drop 22).take 20).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_12x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 12])).drop 42).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_12x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 12])).drop 48).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_12x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 12])).drop 54).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_12x8 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 12])).drop 57).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_12 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 12] 6
    (any_drop_split _ _ 0 12 c_0_0_3_12x0
      (any_drop_split _ _ 12 9 c_0_0_3_12x1
      (any_drop_split _ _ 21 1 c_0_0_3_12x2
      (any_drop_split _ _ 22 20 c_0_0_3_12x3
      (any_drop_split _ _ 42 5 c_0_0_3_12x4
      (any_drop_split _ _ 47 1 (heavy_step (specP 1 4) [0, 0, 3, 12] 47 6 n_0_0_3_12_47)
      (any_drop_split _ _ 48 6 c_0_0_3_12x6
      (any_drop_split _ _ 54 3 c_0_0_3_12x7
      (c_0_0_3_12x8)))))))))

theorem c_0_0_3_14x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 0).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 10).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 16).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 19).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 20).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 21).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 23).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 24).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 30).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 35).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_14x12 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 14])).drop 39).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_14 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 14]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 14] 6
    (any_drop_split _ _ 0 10 c_0_0_3_14x0
      (any_drop_split _ _ 10 5 c_0_0_3_14x1
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 3, 14] 15 6 n_0_0_3_14_15)
      (any_drop_split _ _ 16 2 c_0_0_3_14x3
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 3, 14] 18 6 n_0_0_3_14_18)
      (any_drop_split _ _ 19 1 c_0_0_3_14x5
      (any_drop_split _ _ 20 1 c_0_0_3_14x6
      (any_drop_split _ _ 21 2 c_0_0_3_14x7
      (any_drop_split _ _ 23 1 c_0_0_3_14x8
      (any_drop_split _ _ 24 6 c_0_0_3_14x9
      (any_drop_split _ _ 30 5 c_0_0_3_14x10
      (any_drop_split _ _ 35 4 c_0_0_3_14x11
      (c_0_0_3_14x12)))))))))))))

theorem c_0_0_3_5x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 2).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 10).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 15).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 16).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 17).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 24).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 26).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 28).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 35).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 37).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 41).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 45).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 50).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 54).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 55).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 56).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 58).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x23 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 59).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x24 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 64).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x26 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 66).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x27 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 67).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_5x28 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 68).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_3_5 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 5])).drop 70).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_5 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 5] 6
    (any_drop_split _ _ 0 1 c_0_0_3_5x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 3, 5] 1 6 n_0_0_3_5_1)
      (any_drop_split _ _ 2 8 c_0_0_3_5x2
      (any_drop_split _ _ 10 5 c_0_0_3_5x3
      (any_drop_split _ _ 15 1 c_0_0_3_5x4
      (any_drop_split _ _ 16 1 c_0_0_3_5x5
      (any_drop_split _ _ 17 7 c_0_0_3_5x6
      (any_drop_split _ _ 24 1 c_0_0_3_5x7
      (any_drop_split _ _ 25 1 (heavy_step (specP 1 4) [0, 0, 3, 5] 25 6 n_0_0_3_5_25)
      (any_drop_split _ _ 26 1 c_0_0_3_5x9
      (any_drop_split _ _ 27 1 (heavy_step (specP 1 4) [0, 0, 3, 5] 27 6 n_0_0_3_5_27)
      (any_drop_split _ _ 28 7 c_0_0_3_5x11
      (any_drop_split _ _ 35 2 c_0_0_3_5x12
      (any_drop_split _ _ 37 4 c_0_0_3_5x13
      (any_drop_split _ _ 41 4 c_0_0_3_5x14
      (any_drop_split _ _ 45 4 c_0_0_3_5x15
      (any_drop_split _ _ 49 1 (heavy_step (specP 1 4) [0, 0, 3, 5] 49 6 n_0_0_3_5_49)
      (any_drop_split _ _ 50 3 c_0_0_3_5x17
      (any_drop_split _ _ 53 1 (heavy_step (specP 1 4) [0, 0, 3, 5] 53 6 n_0_0_3_5_53)
      (any_drop_split _ _ 54 1 c_0_0_3_5x19
      (any_drop_split _ _ 55 1 c_0_0_3_5x20
      (any_drop_split _ _ 56 2 c_0_0_3_5x21
      (any_drop_split _ _ 58 1 c_0_0_3_5x22
      (any_drop_split _ _ 59 5 c_0_0_3_5x23
      (any_drop_split _ _ 64 1 c_0_0_3_5x24
      (any_drop_split _ _ 65 1 (heavy_step (specP 1 4) [0, 0, 3, 5] 65 6 n_0_0_3_5_65)
      (any_drop_split _ _ 66 1 c_0_0_3_5x26
      (any_drop_split _ _ 67 1 c_0_0_3_5x27
      (any_drop_split _ _ 68 1 c_0_0_3_5x28
      (any_drop_split _ _ 69 1 (heavy_step (specP 1 4) [0, 0, 3, 5] 69 6 n_0_0_3_5_69)
      (t_0_0_3_5)))))))))))))))))))))))))))))))

theorem c_0_0_4_1x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 6).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 12).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 13).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 17).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 22).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 26).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 31).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 34).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_1x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 1])).drop 38).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_1 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 1] 6
    (any_drop_split _ _ 0 6 c_0_0_4_1x0
      (any_drop_split _ _ 6 6 c_0_0_4_1x1
      (any_drop_split _ _ 12 1 c_0_0_4_1x2
      (any_drop_split _ _ 13 3 c_0_0_4_1x3
      (any_drop_split _ _ 16 1 (heavy_step (specP 1 4) [0, 0, 4, 1] 16 6 n_0_0_4_1_16)
      (any_drop_split _ _ 17 4 c_0_0_4_1x5
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 4, 1] 21 6 n_0_0_4_1_21)
      (any_drop_split _ _ 22 4 c_0_0_4_1x7
      (any_drop_split _ _ 26 5 c_0_0_4_1x8
      (any_drop_split _ _ 31 3 c_0_0_4_1x9
      (any_drop_split _ _ 34 4 c_0_0_4_1x10
      (c_0_0_4_1x11))))))))))))

end Zeros1

end PlaneGram

end Conway99
