module

public import Conway99.PlaneSearch.Zeros1F

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem c_0_0_3_8_13_0x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 8, 13, 0])).drop 0).take 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_8_13_0x1 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 8, 13, 0])).drop 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_8_13_0 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 8, 13, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 8, 13, 0] 4
    (any_drop_split _ _ 0 5 c_0_0_3_8_13_0x0
      (c_0_0_3_8_13_0x1))

theorem c_0_0_0_0_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 0])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 0])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 0] 5
    (any_drop_split _ _ 0 8 c_0_0_0_0_0x0
      (c_0_0_0_0_0x1))

theorem c_0_0_0_0_11x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 11])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_11x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 11])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_11 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 11] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_11x0
      (c_0_0_0_0_11x1))

theorem c_0_0_0_0_15x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 15])).drop 0).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_15x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 15])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_15 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 15] 5
    (any_drop_split _ _ 0 9 c_0_0_0_0_15x0
      (c_0_0_0_0_15x1))

theorem c_0_0_0_0_24x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 24])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_24x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 24])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_24 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 24] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_24x0
      (c_0_0_0_0_24x1))

theorem c_0_0_0_0_3x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 3])).drop 0).take 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_3x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 3])).drop 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_3 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 3] 5
    (any_drop_split _ _ 0 10 c_0_0_0_0_3x0
      (c_0_0_0_0_3x1))

theorem c_0_0_0_0_32x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 32])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_32x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 32])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_32 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 32]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 32] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_32x0
      (c_0_0_0_0_32x1))

theorem c_0_0_0_0_45x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 45])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_45x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 45])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_45 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 45]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 45] 5
    (any_drop_split _ _ 0 5 c_0_0_0_0_45x0
      (c_0_0_0_0_45x1))

theorem c_0_0_0_0_49x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 49])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_49x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 49])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_49 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 49]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 49] 5
    (any_drop_split _ _ 0 5 c_0_0_0_0_49x0
      (c_0_0_0_0_49x1))

theorem c_0_0_0_0_56x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 56])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_56 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 56]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 56] 5
    (c_0_0_0_0_56x0)

theorem c_0_0_0_0_66x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 66])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_66x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 66])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_66 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 66]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 66] 5
    (any_drop_split _ _ 0 8 c_0_0_0_0_66x0
      (c_0_0_0_0_66x1))

theorem c_0_0_0_0_7x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 7])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_7x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 7])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_7 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 7] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_7x0
      (c_0_0_0_0_7x1))

theorem c_0_0_0_0_81x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 81])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_81 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 0, 81]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0, 81] 5
    (c_0_0_0_0_81x0)

theorem c_0_0_0_16_18x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 16, 18])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_16_18x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 16, 18])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_16_18 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 16, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 16, 18] 5
    (any_drop_split _ _ 0 3 c_0_0_0_16_18x0
      (c_0_0_0_16_18x1))

theorem c_0_0_0_16_44x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 16, 44])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_16_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 16, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 16, 44] 5
    (c_0_0_0_16_44x0)

theorem c_0_0_0_16_65x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 16, 65])).drop 0).take 18).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_16_65x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 16, 65])).drop 18).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_16_65 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 16, 65]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 16, 65] 5
    (any_drop_split _ _ 0 18 c_0_0_0_16_65x0
      (c_0_0_0_16_65x1))

theorem c_0_0_0_19_25x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 19, 25])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_19_25x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 19, 25])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_19_25 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 19, 25]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 19, 25] 5
    (any_drop_split _ _ 0 8 c_0_0_0_19_25x0
      (c_0_0_0_19_25x1))

theorem c_0_0_0_19_3x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 19, 3])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_19_3x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 19, 3])).drop 7).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_19_3x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 19, 3])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_19_3 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 19, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 19, 3] 5
    (any_drop_split _ _ 0 7 c_0_0_0_19_3x0
      (any_drop_split _ _ 7 7 c_0_0_0_19_3x1
      (c_0_0_0_19_3x2)))

theorem c_0_0_0_5_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 12])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_12x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 12])).drop 1).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_12x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 12])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_5_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 5, 12] 5
    (any_drop_split _ _ 0 1 c_0_0_0_5_12x0
      (any_drop_split _ _ 1 3 c_0_0_0_5_12x1
      (c_0_0_0_5_12x2)))

theorem c_0_0_0_5_19x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 19])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_19x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 19])).drop 7).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_19x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 19])).drop 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_5_19 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 19]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 5, 19] 5
    (any_drop_split _ _ 0 7 c_0_0_0_5_19x0
      (any_drop_split _ _ 7 8 c_0_0_0_5_19x1
      (c_0_0_0_5_19x2)))

theorem c_0_0_0_5_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 2])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_2x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 2])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_5_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 5, 2] 5
    (any_drop_split _ _ 0 4 c_0_0_0_5_2x0
      (c_0_0_0_5_2x1))

theorem c_0_0_0_5_44x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 44])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_44x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 44])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_5_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 5, 44] 5
    (any_drop_split _ _ 0 2 c_0_0_0_5_44x0
      (c_0_0_0_5_44x1))

theorem c_0_0_0_5_54x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 54])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_54x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 54])).drop 1).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_54x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 54])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_5_54 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 54]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 5, 54] 5
    (any_drop_split _ _ 0 1 c_0_0_0_5_54x0
      (any_drop_split _ _ 1 5 c_0_0_0_5_54x1
      (c_0_0_0_5_54x2)))

theorem c_0_0_0_5_70x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 70])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_70x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 70])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_5_70 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 70]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 5, 70] 5
    (any_drop_split _ _ 0 3 c_0_0_0_5_70x0
      (c_0_0_0_5_70x1))

theorem c_0_0_0_5_8x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 8])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_5_8x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 8])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_5_8 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 5, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 5, 8] 5
    (any_drop_split _ _ 0 3 c_0_0_0_5_8x0
      (c_0_0_0_5_8x1))

theorem c_0_0_1_12_10x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 10])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_12_10x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 10])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_12_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 12, 10] 5
    (any_drop_split _ _ 0 3 c_0_0_1_12_10x0
      (c_0_0_1_12_10x1))

theorem c_0_0_1_12_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 12])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_12_12x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 12])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_12_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 12, 12] 5
    (any_drop_split _ _ 0 4 c_0_0_1_12_12x0
      (c_0_0_1_12_12x1))

theorem c_0_0_1_12_44x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 44])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_12_44x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 44])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_12_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 12, 44] 5
    (any_drop_split _ _ 0 3 c_0_0_1_12_44x0
      (c_0_0_1_12_44x1))

theorem c_0_0_1_12_46x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 46])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_12_46x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 46])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_12_46 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 46]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 12, 46] 5
    (any_drop_split _ _ 0 3 c_0_0_1_12_46x0
      (c_0_0_1_12_46x1))

theorem c_0_0_1_12_58x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 58])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_12_58x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 58])).drop 7).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_12_58x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 58])).drop 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_12_58 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 12, 58]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 12, 58] 5
    (any_drop_split _ _ 0 7 c_0_0_1_12_58x0
      (any_drop_split _ _ 7 8 c_0_0_1_12_58x1
      (c_0_0_1_12_58x2)))

theorem c_0_0_1_13_15x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 13, 15])).drop 0).take 12).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_13_15x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 13, 15])).drop 12).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_13_15 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 13, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 13, 15] 5
    (any_drop_split _ _ 0 12 c_0_0_1_13_15x0
      (c_0_0_1_13_15x1))

theorem c_0_0_1_16_24x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 24])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_24x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 24])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_16_24 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 16, 24] 5
    (any_drop_split _ _ 0 6 c_0_0_1_16_24x0
      (c_0_0_1_16_24x1))

theorem c_0_0_1_16_32x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 32])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_32x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 32])).drop 6).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_32x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 32])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_16_32 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 32]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 16, 32] 5
    (any_drop_split _ _ 0 6 c_0_0_1_16_32x0
      (any_drop_split _ _ 6 8 c_0_0_1_16_32x1
      (c_0_0_1_16_32x2)))

theorem c_0_0_1_16_4x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 4])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_4x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 4])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_16_4 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 16, 4] 5
    (any_drop_split _ _ 0 8 c_0_0_1_16_4x0
      (c_0_0_1_16_4x1))

theorem c_0_0_1_16_41x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 41])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_16_41 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 41]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 16, 41] 5
    (c_0_0_1_16_41x0)

theorem c_0_0_1_16_44x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 44])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_44x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 44])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_16_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 16, 44] 5
    (any_drop_split _ _ 0 4 c_0_0_1_16_44x0
      (c_0_0_1_16_44x1))

theorem c_0_0_1_16_59x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 59])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_16_59 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 59]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 16, 59] 5
    (c_0_0_1_16_59x0)

theorem c_0_0_1_16_63x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 63])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_63x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 63])).drop 4).take 12).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_63x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 63])).drop 16).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_63x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 63])).drop 20).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_63x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 63])).drop 28).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_16_63x5 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 63])).drop 31).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_16_63 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 16, 63]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 16, 63] 5
    (any_drop_split _ _ 0 4 c_0_0_1_16_63x0
      (any_drop_split _ _ 4 12 c_0_0_1_16_63x1
      (any_drop_split _ _ 16 4 c_0_0_1_16_63x2
      (any_drop_split _ _ 20 8 c_0_0_1_16_63x3
      (any_drop_split _ _ 28 3 c_0_0_1_16_63x4
      (c_0_0_1_16_63x5))))))

theorem c_0_0_1_5_25x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 25])).drop 0).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_5_25x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 25])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_5_25 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 25]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 5, 25] 5
    (any_drop_split _ _ 0 9 c_0_0_1_5_25x0
      (c_0_0_1_5_25x1))

theorem c_0_0_1_5_37x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 37])).drop 0).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_5_37x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 37])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_5_37 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 37]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 5, 37] 5
    (any_drop_split _ _ 0 9 c_0_0_1_5_37x0
      (c_0_0_1_5_37x1))

theorem c_0_0_1_5_50x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 50])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_5_50x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 50])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_5_50 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 50]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 5, 50] 5
    (any_drop_split _ _ 0 4 c_0_0_1_5_50x0
      (c_0_0_1_5_50x1))

theorem c_0_0_1_5_6x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 6])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_5_6x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 6])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_5_6 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 5, 6]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 5, 6] 5
    (any_drop_split _ _ 0 5 c_0_0_1_5_6x0
      (c_0_0_1_5_6x1))

theorem c_0_0_3_10_25x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 10, 25])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_10_25x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 10, 25])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_10_25 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 10, 25]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 10, 25] 5
    (any_drop_split _ _ 0 4 c_0_0_3_10_25x0
      (c_0_0_3_10_25x1))

theorem c_0_0_3_10_48x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 10, 48])).drop 0).take 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_10_48x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 10, 48])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_10_48 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 10, 48]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 10, 48] 5
    (any_drop_split _ _ 0 17 c_0_0_3_10_48x0
      (c_0_0_3_10_48x1))

theorem c_0_0_3_8_13x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 13])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_8_13x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 13])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_8_13x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 13])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_8_13x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 13])).drop 5).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_8_13x5 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 13])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_8_13 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 13]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 8, 13] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 3, 8, 13] 0 5 n_0_0_3_8_13_0)
      (any_drop_split _ _ 1 1 c_0_0_3_8_13x1
      (any_drop_split _ _ 2 2 c_0_0_3_8_13x2
      (any_drop_split _ _ 4 1 c_0_0_3_8_13x3
      (any_drop_split _ _ 5 1 c_0_0_3_8_13x4
      (c_0_0_3_8_13x5))))))

theorem c_0_0_3_8_69x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 69])).drop 0).take 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_8_69x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 69])).drop 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_8_69 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 8, 69]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 8, 69] 5
    (any_drop_split _ _ 0 19 c_0_0_3_8_69x0
      (c_0_0_3_8_69x1))

theorem c_0_0_4_7_24x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 24])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_7_24x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 24])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_7_24 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 7, 24] 5
    (any_drop_split _ _ 0 4 c_0_0_4_7_24x0
      (c_0_0_4_7_24x1))

theorem c_0_0_4_7_29x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_7_29x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29])).drop 2).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_7_29x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29])).drop 6).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_7_29x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29])).drop 7).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_7_29x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29])).drop 10).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_7_29x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29])).drop 12).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_7_29x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29])).drop 16).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_7_29x7 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_7_29 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 7, 29]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 7, 29] 5
    (any_drop_split _ _ 0 2 c_0_0_4_7_29x0
      (any_drop_split _ _ 2 4 c_0_0_4_7_29x1
      (any_drop_split _ _ 6 1 c_0_0_4_7_29x2
      (any_drop_split _ _ 7 3 c_0_0_4_7_29x3
      (any_drop_split _ _ 10 2 c_0_0_4_7_29x4
      (any_drop_split _ _ 12 4 c_0_0_4_7_29x5
      (any_drop_split _ _ 16 1 c_0_0_4_7_29x6
      (c_0_0_4_7_29x7))))))))

theorem c_0_0_0_0x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 1).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 4).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 5).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 8).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 12).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 16).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 19).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 21).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 25).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 33).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 39).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 46).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 50).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 55).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x24 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 57).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x26 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 67).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x27 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 78).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x29 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 82).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_0x30 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 0])).drop 84).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_0 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 0 6 n_0_0_0_0_0)
      (any_drop_split _ _ 1 2 c_0_0_0_0x1
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 3 6 n_0_0_0_0_3)
      (any_drop_split _ _ 4 1 c_0_0_0_0x3
      (any_drop_split _ _ 5 2 c_0_0_0_0x4
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 7 6 n_0_0_0_0_7)
      (any_drop_split _ _ 8 3 c_0_0_0_0x6
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 11 6 n_0_0_0_0_11)
      (any_drop_split _ _ 12 3 c_0_0_0_0x8
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 15 6 n_0_0_0_0_15)
      (any_drop_split _ _ 16 3 c_0_0_0_0x10
      (any_drop_split _ _ 19 2 c_0_0_0_0x11
      (any_drop_split _ _ 21 3 c_0_0_0_0x12
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 24 6 n_0_0_0_0_24)
      (any_drop_split _ _ 25 7 c_0_0_0_0x14
      (any_drop_split _ _ 32 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 32 6 n_0_0_0_0_32)
      (any_drop_split _ _ 33 6 c_0_0_0_0x16
      (any_drop_split _ _ 39 6 c_0_0_0_0x17
      (any_drop_split _ _ 45 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 45 6 n_0_0_0_0_45)
      (any_drop_split _ _ 46 3 c_0_0_0_0x19
      (any_drop_split _ _ 49 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 49 6 n_0_0_0_0_49)
      (any_drop_split _ _ 50 5 c_0_0_0_0x21
      (any_drop_split _ _ 55 1 c_0_0_0_0x22
      (any_drop_split _ _ 56 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 56 6 n_0_0_0_0_56)
      (any_drop_split _ _ 57 9 c_0_0_0_0x24
      (any_drop_split _ _ 66 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 66 6 n_0_0_0_0_66)
      (any_drop_split _ _ 67 11 c_0_0_0_0x26
      (any_drop_split _ _ 78 3 c_0_0_0_0x27
      (any_drop_split _ _ 81 1 (heavy_step (specP 1 4) [0, 0, 0, 0] 81 6 n_0_0_0_0_81)
      (any_drop_split _ _ 82 2 c_0_0_0_0x29
      (c_0_0_0_0x30)))))))))))))))))))))))))))))))

theorem c_0_0_0_16x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 16])).drop 0).take 18).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_16x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 16])).drop 19).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_16x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 16])).drop 31).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_16x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 16])).drop 40).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_16x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 16])).drop 45).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_16x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 16])).drop 50).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_16x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 16])).drop 55).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_16x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 16])).drop 66).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_16 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 16]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 16] 6
    (any_drop_split _ _ 0 18 c_0_0_0_16x0
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 0, 16] 18 6 n_0_0_0_16_18)
      (any_drop_split _ _ 19 12 c_0_0_0_16x2
      (any_drop_split _ _ 31 9 c_0_0_0_16x3
      (any_drop_split _ _ 40 4 c_0_0_0_16x4
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 0, 16] 44 6 n_0_0_0_16_44)
      (any_drop_split _ _ 45 5 c_0_0_0_16x6
      (any_drop_split _ _ 50 5 c_0_0_0_16x7
      (any_drop_split _ _ 55 10 c_0_0_0_16x8
      (any_drop_split _ _ 65 1 (heavy_step (specP 1 4) [0, 0, 0, 16] 65 6 n_0_0_0_16_65)
      (c_0_0_0_16x10)))))))))))

theorem c_0_0_0_19x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 19])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_19x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 19])).drop 2).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_19x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 19])).drop 4).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_19x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 19])).drop 9).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_19x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 19])).drop 15).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_19x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 19])).drop 22).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_19x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 19])).drop 26).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_19x9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 19])).drop 30).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_19 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 19]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 19] 6
    (any_drop_split _ _ 0 2 c_0_0_0_19x0
      (any_drop_split _ _ 2 1 c_0_0_0_19x1
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 0, 19] 3 6 n_0_0_0_19_3)
      (any_drop_split _ _ 4 5 c_0_0_0_19x3
      (any_drop_split _ _ 9 6 c_0_0_0_19x4
      (any_drop_split _ _ 15 7 c_0_0_0_19x5
      (any_drop_split _ _ 22 3 c_0_0_0_19x6
      (any_drop_split _ _ 25 1 (heavy_step (specP 1 4) [0, 0, 0, 19] 25 6 n_0_0_0_19_25)
      (any_drop_split _ _ 26 4 c_0_0_0_19x8
      (c_0_0_0_19x9))))))))))

theorem c_0_0_0_5x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 3).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 9).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 13).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 20).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 30).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 42).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 45).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 53).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 55).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 64).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 71).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 84).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 85).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_5x21 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 5])).drop 88).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_5 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 5] 6
    (any_drop_split _ _ 0 2 c_0_0_0_5x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 0, 5] 2 6 n_0_0_0_5_2)
      (any_drop_split _ _ 3 5 c_0_0_0_5x2
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 0, 5] 8 6 n_0_0_0_5_8)
      (any_drop_split _ _ 9 3 c_0_0_0_5x4
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 0, 5] 12 6 n_0_0_0_5_12)
      (any_drop_split _ _ 13 6 c_0_0_0_5x6
      (any_drop_split _ _ 19 1 (heavy_step (specP 1 4) [0, 0, 0, 5] 19 6 n_0_0_0_5_19)
      (any_drop_split _ _ 20 10 c_0_0_0_5x8
      (any_drop_split _ _ 30 12 c_0_0_0_5x9
      (any_drop_split _ _ 42 2 c_0_0_0_5x10
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 0, 5] 44 6 n_0_0_0_5_44)
      (any_drop_split _ _ 45 8 c_0_0_0_5x12
      (any_drop_split _ _ 53 1 c_0_0_0_5x13
      (any_drop_split _ _ 54 1 (heavy_step (specP 1 4) [0, 0, 0, 5] 54 6 n_0_0_0_5_54)
      (any_drop_split _ _ 55 9 c_0_0_0_5x15
      (any_drop_split _ _ 64 6 c_0_0_0_5x16
      (any_drop_split _ _ 70 1 (heavy_step (specP 1 4) [0, 0, 0, 5] 70 6 n_0_0_0_5_70)
      (any_drop_split _ _ 71 13 c_0_0_0_5x18
      (any_drop_split _ _ 84 1 c_0_0_0_5x19
      (any_drop_split _ _ 85 3 c_0_0_0_5x20
      (c_0_0_0_5x21))))))))))))))))))))))

theorem c_0_0_1_12x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 0).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 11).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 13).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 19).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 27).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 36).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 40).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 41).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 45).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 47).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 55).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 59).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 67).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 73).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 74).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 82).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_12x21 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 12])).drop 89).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_12 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 12] 6
    (any_drop_split _ _ 0 10 c_0_0_1_12x0
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 1, 12] 10 6 n_0_0_1_12_10)
      (any_drop_split _ _ 11 1 c_0_0_1_12x2
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 1, 12] 12 6 n_0_0_1_12_12)
      (any_drop_split _ _ 13 6 c_0_0_1_12x4
      (any_drop_split _ _ 19 8 c_0_0_1_12x5
      (any_drop_split _ _ 27 9 c_0_0_1_12x6
      (any_drop_split _ _ 36 4 c_0_0_1_12x7
      (any_drop_split _ _ 40 1 c_0_0_1_12x8
      (any_drop_split _ _ 41 3 c_0_0_1_12x9
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 1, 12] 44 6 n_0_0_1_12_44)
      (any_drop_split _ _ 45 1 c_0_0_1_12x11
      (any_drop_split _ _ 46 1 (heavy_step (specP 1 4) [0, 0, 1, 12] 46 6 n_0_0_1_12_46)
      (any_drop_split _ _ 47 8 c_0_0_1_12x13
      (any_drop_split _ _ 55 3 c_0_0_1_12x14
      (any_drop_split _ _ 58 1 (heavy_step (specP 1 4) [0, 0, 1, 12] 58 6 n_0_0_1_12_58)
      (any_drop_split _ _ 59 8 c_0_0_1_12x16
      (any_drop_split _ _ 67 6 c_0_0_1_12x17
      (any_drop_split _ _ 73 1 c_0_0_1_12x18
      (any_drop_split _ _ 74 8 c_0_0_1_12x19
      (any_drop_split _ _ 82 7 c_0_0_1_12x20
      (c_0_0_1_12x21))))))))))))))))))))))

theorem c_0_0_1_13x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 0).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 9).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 11).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 16).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 30).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 31).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 44).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 51).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_13x9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 13])).drop 62).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_13 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 13]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 13] 6
    (any_drop_split _ _ 0 9 c_0_0_1_13x0
      (any_drop_split _ _ 9 2 c_0_0_1_13x1
      (any_drop_split _ _ 11 4 c_0_0_1_13x2
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 1, 13] 15 6 n_0_0_1_13_15)
      (any_drop_split _ _ 16 14 c_0_0_1_13x4
      (any_drop_split _ _ 30 1 c_0_0_1_13x5
      (any_drop_split _ _ 31 13 c_0_0_1_13x6
      (any_drop_split _ _ 44 7 c_0_0_1_13x7
      (any_drop_split _ _ 51 11 c_0_0_1_13x8
      (c_0_0_1_13x9))))))))))

theorem c_0_0_1_16x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 5).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 7).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 8).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 14).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 18).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 25).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 28).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 33).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 40).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 42).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 45).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 49).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 50).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 53).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 60).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 61).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x24 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 64).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x25 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 66).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_16x26 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 16])).drop 67).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_16 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 16]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 16] 6
    (any_drop_split _ _ 0 4 c_0_0_1_16x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 1, 16] 4 6 n_0_0_1_16_4)
      (any_drop_split _ _ 5 2 c_0_0_1_16x2
      (any_drop_split _ _ 7 1 c_0_0_1_16x3
      (any_drop_split _ _ 8 6 c_0_0_1_16x4
      (any_drop_split _ _ 14 4 c_0_0_1_16x5
      (any_drop_split _ _ 18 6 c_0_0_1_16x6
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 1, 16] 24 6 n_0_0_1_16_24)
      (any_drop_split _ _ 25 3 c_0_0_1_16x8
      (any_drop_split _ _ 28 4 c_0_0_1_16x9
      (any_drop_split _ _ 32 1 (heavy_step (specP 1 4) [0, 0, 1, 16] 32 6 n_0_0_1_16_32)
      (any_drop_split _ _ 33 7 c_0_0_1_16x11
      (any_drop_split _ _ 40 1 c_0_0_1_16x12
      (any_drop_split _ _ 41 1 (heavy_step (specP 1 4) [0, 0, 1, 16] 41 6 n_0_0_1_16_41)
      (any_drop_split _ _ 42 2 c_0_0_1_16x14
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 1, 16] 44 6 n_0_0_1_16_44)
      (any_drop_split _ _ 45 4 c_0_0_1_16x16
      (any_drop_split _ _ 49 1 c_0_0_1_16x17
      (any_drop_split _ _ 50 3 c_0_0_1_16x18
      (any_drop_split _ _ 53 6 c_0_0_1_16x19
      (any_drop_split _ _ 59 1 (heavy_step (specP 1 4) [0, 0, 1, 16] 59 6 n_0_0_1_16_59)
      (any_drop_split _ _ 60 1 c_0_0_1_16x21
      (any_drop_split _ _ 61 2 c_0_0_1_16x22
      (any_drop_split _ _ 63 1 (heavy_step (specP 1 4) [0, 0, 1, 16] 63 6 n_0_0_1_16_63)
      (any_drop_split _ _ 64 2 c_0_0_1_16x24
      (any_drop_split _ _ 66 1 c_0_0_1_16x25
      (c_0_0_1_16x26)))))))))))))))))))))))))))

theorem c_0_0_1_5x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 7).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 21).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 26).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 38).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 40).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 41).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 51).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 65).take 16).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_5x13 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 5])).drop 81).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_5 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 5] 6
    (any_drop_split _ _ 0 6 c_0_0_1_5x0
      (any_drop_split _ _ 6 1 (heavy_step (specP 1 4) [0, 0, 1, 5] 6 6 n_0_0_1_5_6)
      (any_drop_split _ _ 7 14 c_0_0_1_5x2
      (any_drop_split _ _ 21 4 c_0_0_1_5x3
      (any_drop_split _ _ 25 1 (heavy_step (specP 1 4) [0, 0, 1, 5] 25 6 n_0_0_1_5_25)
      (any_drop_split _ _ 26 11 c_0_0_1_5x5
      (any_drop_split _ _ 37 1 (heavy_step (specP 1 4) [0, 0, 1, 5] 37 6 n_0_0_1_5_37)
      (any_drop_split _ _ 38 2 c_0_0_1_5x7
      (any_drop_split _ _ 40 1 c_0_0_1_5x8
      (any_drop_split _ _ 41 9 c_0_0_1_5x9
      (any_drop_split _ _ 50 1 (heavy_step (specP 1 4) [0, 0, 1, 5] 50 6 n_0_0_1_5_50)
      (any_drop_split _ _ 51 14 c_0_0_1_5x11
      (any_drop_split _ _ 65 16 c_0_0_1_5x12
      (c_0_0_1_5x13))))))))))))))

theorem c_0_0_3_10x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_10x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 2).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_10x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 4).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_10x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 18).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_10x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 26).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_10x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 41).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_10x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 47).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_10x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 49).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_10x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 10])).drop 58).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_10 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 10] 6
    (any_drop_split _ _ 0 2 c_0_0_3_10x0
      (any_drop_split _ _ 2 2 c_0_0_3_10x1
      (any_drop_split _ _ 4 14 c_0_0_3_10x2
      (any_drop_split _ _ 18 7 c_0_0_3_10x3
      (any_drop_split _ _ 25 1 (heavy_step (specP 1 4) [0, 0, 3, 10] 25 6 n_0_0_3_10_25)
      (any_drop_split _ _ 26 15 c_0_0_3_10x5
      (any_drop_split _ _ 41 6 c_0_0_3_10x6
      (any_drop_split _ _ 47 1 c_0_0_3_10x7
      (any_drop_split _ _ 48 1 (heavy_step (specP 1 4) [0, 0, 3, 10] 48 6 n_0_0_3_10_48)
      (any_drop_split _ _ 49 9 c_0_0_3_10x9
      (c_0_0_3_10x10)))))))))))

theorem c_0_0_3_8x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 8])).drop 0).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_8x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 8])).drop 14).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_8x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 8])).drop 27).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_8x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 8])).drop 33).take 19).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_8x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 8])).drop 52).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_8x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 8])).drop 67).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_3_8 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 8])).drop 70).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_8 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 8] 6
    (any_drop_split _ _ 0 13 c_0_0_3_8x0
      (any_drop_split _ _ 13 1 (heavy_step (specP 1 4) [0, 0, 3, 8] 13 6 n_0_0_3_8_13)
      (any_drop_split _ _ 14 13 c_0_0_3_8x2
      (any_drop_split _ _ 27 6 c_0_0_3_8x3
      (any_drop_split _ _ 33 19 c_0_0_3_8x4
      (any_drop_split _ _ 52 15 c_0_0_3_8x5
      (any_drop_split _ _ 67 2 c_0_0_3_8x6
      (any_drop_split _ _ 69 1 (heavy_step (specP 1 4) [0, 0, 3, 8] 69 6 n_0_0_3_8_69)
      (t_0_0_3_8)))))))))

theorem c_0_0_4_7x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 6).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 10).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 16).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 20).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 25).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 26).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 30).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 36).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_7x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 7])).drop 41).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_7 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 7] 6
    (any_drop_split _ _ 0 6 c_0_0_4_7x0
      (any_drop_split _ _ 6 4 c_0_0_4_7x1
      (any_drop_split _ _ 10 6 c_0_0_4_7x2
      (any_drop_split _ _ 16 4 c_0_0_4_7x3
      (any_drop_split _ _ 20 4 c_0_0_4_7x4
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 4, 7] 24 6 n_0_0_4_7_24)
      (any_drop_split _ _ 25 1 c_0_0_4_7x6
      (any_drop_split _ _ 26 3 c_0_0_4_7x7
      (any_drop_split _ _ 29 1 (heavy_step (specP 1 4) [0, 0, 4, 7] 29 6 n_0_0_4_7_29)
      (any_drop_split _ _ 30 6 c_0_0_4_7x9
      (any_drop_split _ _ 36 5 c_0_0_4_7x10
      (c_0_0_4_7x11))))))))))))

end Zeros1

end PlaneGram

end Conway99
