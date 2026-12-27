module

public import Conway99.PlaneSearch.Zeros1A

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem c_0_0_0_12_11x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 11])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_11x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 11])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_11 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 12, 11] 5
    (any_drop_split _ _ 0 5 c_0_0_0_12_11x0
      (c_0_0_0_12_11x1))

theorem c_0_0_0_12_2x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 2])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 12, 2] 5
    (c_0_0_0_12_2x0)

theorem c_0_0_0_12_22x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 22])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_22x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 22])).drop 1).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_22x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 22])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_22 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 22]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 12, 22] 5
    (any_drop_split _ _ 0 1 c_0_0_0_12_22x0
      (any_drop_split _ _ 1 5 c_0_0_0_12_22x1
      (c_0_0_0_12_22x2)))

theorem c_0_0_0_12_34x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 34])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_34x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 34])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_34 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 34]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 12, 34] 5
    (any_drop_split _ _ 0 4 c_0_0_0_12_34x0
      (c_0_0_0_12_34x1))

theorem c_0_0_0_12_45x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 45])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_45x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 45])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_45 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 45]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 12, 45] 5
    (any_drop_split _ _ 0 5 c_0_0_0_12_45x0
      (c_0_0_0_12_45x1))

theorem c_0_0_0_12_5x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 5])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_5x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 5])).drop 2).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_5x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 5])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_5 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 12, 5] 5
    (any_drop_split _ _ 0 2 c_0_0_0_12_5x0
      (any_drop_split _ _ 2 3 c_0_0_0_12_5x1
      (c_0_0_0_12_5x2)))

theorem c_0_0_0_12_51x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 51])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_12_51x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 51])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_12_51 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 12, 51]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 12, 51] 5
    (any_drop_split _ _ 0 4 c_0_0_0_12_51x0
      (c_0_0_0_12_51x1))

theorem c_0_0_0_15_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 0])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_15_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 0])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_15_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 15, 0] 5
    (any_drop_split _ _ 0 8 c_0_0_0_15_0x0
      (c_0_0_0_15_0x1))

theorem c_0_0_0_15_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 12])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_15_12x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 12])).drop 7).take 16).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_15_12x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 12])).drop 23).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_15_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 15, 12] 5
    (any_drop_split _ _ 0 7 c_0_0_0_15_12x0
      (any_drop_split _ _ 7 16 c_0_0_0_15_12x1
      (c_0_0_0_15_12x2)))

theorem c_0_0_0_15_22x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 22])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_15_22x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 22])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_15_22 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 15, 22]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 15, 22] 5
    (any_drop_split _ _ 0 8 c_0_0_0_15_22x0
      (c_0_0_0_15_22x1))

theorem c_0_0_1_4_35x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 4, 35])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_4_35x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 4, 35])).drop 1).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_4_35x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 4, 35])).drop 5).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_4_35x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 4, 35])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_4_35 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 4, 35]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 4, 35] 5
    (any_drop_split _ _ 0 1 c_0_0_1_4_35x0
      (any_drop_split _ _ 1 4 c_0_0_1_4_35x1
      (any_drop_split _ _ 5 4 c_0_0_1_4_35x2
      (c_0_0_1_4_35x3))))

theorem c_0_0_1_4_37x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 4, 37])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_4_37x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 4, 37])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_4_37 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 4, 37]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 4, 37] 5
    (any_drop_split _ _ 0 2 c_0_0_1_4_37x0
      (c_0_0_1_4_37x1))

theorem c_0_0_2_0_10x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 10])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_10x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 10])).drop 2).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_10x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 10])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_0_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0, 10] 5
    (any_drop_split _ _ 0 2 c_0_0_2_0_10x0
      (any_drop_split _ _ 2 3 c_0_0_2_0_10x1
      (c_0_0_2_0_10x2)))

theorem c_0_0_2_0_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 6).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 10).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 11).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x7 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 13).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x8 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 17).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x9 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 21).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x10 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 26).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x11 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 30).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x12 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 32).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x13 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 36).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_2x14 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2])).drop 41).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_0_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_2_0_2x0
      (any_drop_split _ _ 1 1 c_0_0_2_0_2x1
      (any_drop_split _ _ 2 2 c_0_0_2_0_2x2
      (any_drop_split _ _ 4 2 c_0_0_2_0_2x3
      (any_drop_split _ _ 6 4 c_0_0_2_0_2x4
      (any_drop_split _ _ 10 1 c_0_0_2_0_2x5
      (any_drop_split _ _ 11 2 c_0_0_2_0_2x6
      (any_drop_split _ _ 13 4 c_0_0_2_0_2x7
      (any_drop_split _ _ 17 4 c_0_0_2_0_2x8
      (any_drop_split _ _ 21 5 c_0_0_2_0_2x9
      (any_drop_split _ _ 26 4 c_0_0_2_0_2x10
      (any_drop_split _ _ 30 2 c_0_0_2_0_2x11
      (any_drop_split _ _ 32 4 c_0_0_2_0_2x12
      (any_drop_split _ _ 36 5 c_0_0_2_0_2x13
      (c_0_0_2_0_2x14)))))))))))))))

theorem c_0_0_2_0_21x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 21])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_21x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 21])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_0_21 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0, 21] 5
    (any_drop_split _ _ 0 2 c_0_0_2_0_21x0
      (c_0_0_2_0_21x1))

theorem c_0_0_2_0_33x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 33])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_33x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 33])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_0_33 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 33]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0, 33] 5
    (any_drop_split _ _ 0 3 c_0_0_2_0_33x0
      (c_0_0_2_0_33x1))

theorem c_0_0_2_0_4x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 4])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_4x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 4])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_0_4 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0, 4] 5
    (any_drop_split _ _ 0 5 c_0_0_2_0_4x0
      (c_0_0_2_0_4x1))

theorem c_0_0_2_0_44x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 44])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_44x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 44])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_44x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 44])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_0_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0, 44] 5
    (any_drop_split _ _ 0 4 c_0_0_2_0_44x0
      (any_drop_split _ _ 4 2 c_0_0_2_0_44x1
      (c_0_0_2_0_44x2)))

theorem c_0_0_2_0_50x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 50])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_50x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 50])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_0_50 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 50]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0, 50] 5
    (any_drop_split _ _ 0 5 c_0_0_2_0_50x0
      (c_0_0_2_0_50x1))

theorem c_0_0_2_0_53x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 53])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_53x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 53])).drop 4).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_53x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 53])).drop 10).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_53x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 53])).drop 14).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_53x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 53])).drop 20).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_53x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 53])).drop 28).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_0_53x6 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 53])).drop 34).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_0_53 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 0, 53]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0, 53] 5
    (any_drop_split _ _ 0 4 c_0_0_2_0_53x0
      (any_drop_split _ _ 4 6 c_0_0_2_0_53x1
      (any_drop_split _ _ 10 4 c_0_0_2_0_53x2
      (any_drop_split _ _ 14 6 c_0_0_2_0_53x3
      (any_drop_split _ _ 20 8 c_0_0_2_0_53x4
      (any_drop_split _ _ 28 6 c_0_0_2_0_53x5
      (c_0_0_2_0_53x6)))))))

theorem c_0_0_2_18_15x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 18, 15])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_18_15 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 18, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 18, 15] 5
    (c_0_0_2_18_15x0)

theorem c_0_0_2_18_4x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 18, 4])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_18_4 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 18, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 18, 4] 5
    (c_0_0_2_18_4x0)

theorem c_0_0_2_20_28x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 28])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_20_28x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 28])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_20_28 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 28]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 20, 28] 5
    (any_drop_split _ _ 0 4 c_0_0_2_20_28x0
      (c_0_0_2_20_28x1))

theorem c_0_0_2_20_29x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_20_29x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29])).drop 4).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_20_29x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29])).drop 7).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_20_29x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29])).drop 8).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_20_29x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29])).drop 10).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_20_29x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29])).drop 11).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_20_29x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29])).drop 14).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_20_29x7 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_20_29 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 20, 29]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 20, 29] 5
    (any_drop_split _ _ 0 4 c_0_0_2_20_29x0
      (any_drop_split _ _ 4 3 c_0_0_2_20_29x1
      (any_drop_split _ _ 7 1 c_0_0_2_20_29x2
      (any_drop_split _ _ 8 2 c_0_0_2_20_29x3
      (any_drop_split _ _ 10 1 c_0_0_2_20_29x4
      (any_drop_split _ _ 11 3 c_0_0_2_20_29x5
      (any_drop_split _ _ 14 3 c_0_0_2_20_29x6
      (c_0_0_2_20_29x7))))))))

theorem c_0_0_2_5_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 0])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_5_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 0])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_5_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 5, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_2_5_0x0
      (c_0_0_2_5_0x1))

theorem c_0_0_2_5_10x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 10])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_5_10x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 10])).drop 1).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_5_10x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 10])).drop 4).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_5_10x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 10])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_5_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 5, 10] 5
    (any_drop_split _ _ 0 1 c_0_0_2_5_10x0
      (any_drop_split _ _ 1 3 c_0_0_2_5_10x1
      (any_drop_split _ _ 4 3 c_0_0_2_5_10x2
      (c_0_0_2_5_10x3))))

theorem c_0_0_2_5_46x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 46])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_5_46x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 46])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_5_46 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 46]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 5, 46] 5
    (any_drop_split _ _ 0 3 c_0_0_2_5_46x0
      (c_0_0_2_5_46x1))

theorem c_0_0_2_5_56x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 56])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_5_56x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 56])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_5_56 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 56]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 5, 56] 5
    (any_drop_split _ _ 0 3 c_0_0_2_5_56x0
      (c_0_0_2_5_56x1))

theorem c_0_0_2_5_63x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 63])).drop 0).take 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_5_63x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 63])).drop 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_5_63 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 63]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 5, 63] 5
    (any_drop_split _ _ 0 10 c_0_0_2_5_63x0
      (c_0_0_2_5_63x1))

theorem c_0_0_2_5_79x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 79])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_5_79 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 5, 79]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 5, 79] 5
    (c_0_0_2_5_79x0)

theorem c_0_0_3_1_18x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 1, 18])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_1_18x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 1, 18])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_1_18 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 1, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 1, 18] 5
    (any_drop_split _ _ 0 3 c_0_0_3_1_18x0
      (c_0_0_3_1_18x1))

theorem c_0_0_3_1_53x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 1, 53])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_1_53 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 1, 53]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 1, 53] 5
    (c_0_0_3_1_53x0)

theorem c_0_0_3_1_68x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 1, 68])).drop 0).take 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_1_68x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 1, 68])).drop 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_1_68 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 1, 68]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 1, 68] 5
    (any_drop_split _ _ 0 19 c_0_0_3_1_68x0
      (c_0_0_3_1_68x1))

theorem c_0_0_3_6_66x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 6, 66])).drop 0).take 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_6_66x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 6, 66])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_6_66 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 6, 66]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 6, 66] 5
    (any_drop_split _ _ 0 17 c_0_0_3_6_66x0
      (c_0_0_3_6_66x1))

theorem c_0_0_4_0_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 0, 1])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_0_1x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 0, 1])).drop 7).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_0_1x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 0, 1])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_0_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 0, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 0, 1] 5
    (any_drop_split _ _ 0 7 c_0_0_4_0_1x0
      (any_drop_split _ _ 7 7 c_0_0_4_0_1x1
      (c_0_0_4_0_1x2)))

theorem c_0_0_4_0_30x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 0, 30])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_0_30x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 0, 30])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_0_30 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 0, 30]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 0, 30] 5
    (any_drop_split _ _ 0 8 c_0_0_4_0_30x0
      (c_0_0_4_0_30x1))

theorem c_0_0_0_12x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 3).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 6).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 12).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 17).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 19).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 23).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 32).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 35).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 40).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 46).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 52).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 55).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 58).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 62).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 68).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x23 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 70).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x24 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 75).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x25 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 81).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x26 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 84).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_12x27 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 12])).drop 89).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_12 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 12] 6
    (any_drop_split _ _ 0 2 c_0_0_0_12x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 0, 12] 2 6 n_0_0_0_12_2)
      (any_drop_split _ _ 3 2 c_0_0_0_12x2
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 0, 12] 5 6 n_0_0_0_12_5)
      (any_drop_split _ _ 6 5 c_0_0_0_12x4
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 0, 12] 11 6 n_0_0_0_12_11)
      (any_drop_split _ _ 12 5 c_0_0_0_12x6
      (any_drop_split _ _ 17 2 c_0_0_0_12x7
      (any_drop_split _ _ 19 3 c_0_0_0_12x8
      (any_drop_split _ _ 22 1 (heavy_step (specP 1 4) [0, 0, 0, 12] 22 6 n_0_0_0_12_22)
      (any_drop_split _ _ 23 9 c_0_0_0_12x10
      (any_drop_split _ _ 32 2 c_0_0_0_12x11
      (any_drop_split _ _ 34 1 (heavy_step (specP 1 4) [0, 0, 0, 12] 34 6 n_0_0_0_12_34)
      (any_drop_split _ _ 35 5 c_0_0_0_12x13
      (any_drop_split _ _ 40 5 c_0_0_0_12x14
      (any_drop_split _ _ 45 1 (heavy_step (specP 1 4) [0, 0, 0, 12] 45 6 n_0_0_0_12_45)
      (any_drop_split _ _ 46 5 c_0_0_0_12x16
      (any_drop_split _ _ 51 1 (heavy_step (specP 1 4) [0, 0, 0, 12] 51 6 n_0_0_0_12_51)
      (any_drop_split _ _ 52 3 c_0_0_0_12x18
      (any_drop_split _ _ 55 3 c_0_0_0_12x19
      (any_drop_split _ _ 58 4 c_0_0_0_12x20
      (any_drop_split _ _ 62 6 c_0_0_0_12x21
      (any_drop_split _ _ 68 2 c_0_0_0_12x22
      (any_drop_split _ _ 70 5 c_0_0_0_12x23
      (any_drop_split _ _ 75 6 c_0_0_0_12x24
      (any_drop_split _ _ 81 3 c_0_0_0_12x25
      (any_drop_split _ _ 84 5 c_0_0_0_12x26
      (c_0_0_0_12x27))))))))))))))))))))))))))))

theorem c_0_0_0_15x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 1).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_15x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 11).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_15x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 13).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_15x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 23).take 16).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_15x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 39).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_15x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 44).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_15x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 47).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_15x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 54).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_15x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 15])).drop 64).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_15 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 15] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 0, 15] 0 6 n_0_0_0_15_0)
      (any_drop_split _ _ 1 10 c_0_0_0_15x1
      (any_drop_split _ _ 11 1 c_0_0_0_15x2
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 0, 15] 12 6 n_0_0_0_15_12)
      (any_drop_split _ _ 13 9 c_0_0_0_15x4
      (any_drop_split _ _ 22 1 (heavy_step (specP 1 4) [0, 0, 0, 15] 22 6 n_0_0_0_15_22)
      (any_drop_split _ _ 23 16 c_0_0_0_15x6
      (any_drop_split _ _ 39 5 c_0_0_0_15x7
      (any_drop_split _ _ 44 3 c_0_0_0_15x8
      (any_drop_split _ _ 47 7 c_0_0_0_15x9
      (any_drop_split _ _ 54 10 c_0_0_0_15x10
      (c_0_0_0_15x11))))))))))))

theorem c_0_0_0_21x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 21])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_21x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 21])).drop 6).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_21x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 21])).drop 14).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_21x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 21])).drop 22).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_21x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 21])).drop 27).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_21x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 21])).drop 31).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_21x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 21])).drop 37).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_21x7 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 21])).drop 42).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_21 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 21] 6
    (any_drop_split _ _ 0 6 c_0_0_0_21x0
      (any_drop_split _ _ 6 8 c_0_0_0_21x1
      (any_drop_split _ _ 14 8 c_0_0_0_21x2
      (any_drop_split _ _ 22 5 c_0_0_0_21x3
      (any_drop_split _ _ 27 4 c_0_0_0_21x4
      (any_drop_split _ _ 31 6 c_0_0_0_21x5
      (any_drop_split _ _ 37 5 c_0_0_0_21x6
      (c_0_0_0_21x7))))))))

theorem c_0_0_1_4x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 2).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 8).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 12).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 14).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 17).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 24).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 27).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 34).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 36).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_4x12 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 4])).drop 38).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_4 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 4] 6
    (any_drop_split _ _ 0 2 c_0_0_1_4x0
      (any_drop_split _ _ 2 6 c_0_0_1_4x1
      (any_drop_split _ _ 8 4 c_0_0_1_4x2
      (any_drop_split _ _ 12 2 c_0_0_1_4x3
      (any_drop_split _ _ 14 3 c_0_0_1_4x4
      (any_drop_split _ _ 17 7 c_0_0_1_4x5
      (any_drop_split _ _ 24 3 c_0_0_1_4x6
      (any_drop_split _ _ 27 7 c_0_0_1_4x7
      (any_drop_split _ _ 34 1 c_0_0_1_4x8
      (any_drop_split _ _ 35 1 (heavy_step (specP 1 4) [0, 0, 1, 4] 35 6 n_0_0_1_4_35)
      (any_drop_split _ _ 36 1 c_0_0_1_4x10
      (any_drop_split _ _ 37 1 (heavy_step (specP 1 4) [0, 0, 1, 4] 37 6 n_0_0_1_4_37)
      (c_0_0_1_4x12)))))))))))))

theorem c_0_0_2_0x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 3).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 5).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 11).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 20).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 22).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 34).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 42).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 45).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 51).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 54).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 63).take 16).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 79).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 82).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_0x22 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 0])).drop 85).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_0 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 0] 6
    (any_drop_split _ _ 0 2 c_0_0_2_0x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 2, 0] 2 6 n_0_0_2_0_2)
      (any_drop_split _ _ 3 1 c_0_0_2_0x2
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 2, 0] 4 6 n_0_0_2_0_4)
      (any_drop_split _ _ 5 5 c_0_0_2_0x4
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 2, 0] 10 6 n_0_0_2_0_10)
      (any_drop_split _ _ 11 9 c_0_0_2_0x6
      (any_drop_split _ _ 20 1 c_0_0_2_0x7
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 2, 0] 21 6 n_0_0_2_0_21)
      (any_drop_split _ _ 22 11 c_0_0_2_0x9
      (any_drop_split _ _ 33 1 (heavy_step (specP 1 4) [0, 0, 2, 0] 33 6 n_0_0_2_0_33)
      (any_drop_split _ _ 34 8 c_0_0_2_0x11
      (any_drop_split _ _ 42 2 c_0_0_2_0x12
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 2, 0] 44 6 n_0_0_2_0_44)
      (any_drop_split _ _ 45 5 c_0_0_2_0x14
      (any_drop_split _ _ 50 1 (heavy_step (specP 1 4) [0, 0, 2, 0] 50 6 n_0_0_2_0_50)
      (any_drop_split _ _ 51 2 c_0_0_2_0x16
      (any_drop_split _ _ 53 1 (heavy_step (specP 1 4) [0, 0, 2, 0] 53 6 n_0_0_2_0_53)
      (any_drop_split _ _ 54 9 c_0_0_2_0x18
      (any_drop_split _ _ 63 16 c_0_0_2_0x19
      (any_drop_split _ _ 79 3 c_0_0_2_0x20
      (any_drop_split _ _ 82 3 c_0_0_2_0x21
      (c_0_0_2_0x22)))))))))))))))))))))))

theorem c_0_0_2_18x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 5).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 8).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 10).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 13).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 16).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 23).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 24).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 28).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 30).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 32).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 33).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_18x14 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 18])).drop 39).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_18 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 18] 6
    (any_drop_split _ _ 0 4 c_0_0_2_18x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 2, 18] 4 6 n_0_0_2_18_4)
      (any_drop_split _ _ 5 3 c_0_0_2_18x2
      (any_drop_split _ _ 8 2 c_0_0_2_18x3
      (any_drop_split _ _ 10 3 c_0_0_2_18x4
      (any_drop_split _ _ 13 2 c_0_0_2_18x5
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 2, 18] 15 6 n_0_0_2_18_15)
      (any_drop_split _ _ 16 7 c_0_0_2_18x7
      (any_drop_split _ _ 23 1 c_0_0_2_18x8
      (any_drop_split _ _ 24 4 c_0_0_2_18x9
      (any_drop_split _ _ 28 2 c_0_0_2_18x10
      (any_drop_split _ _ 30 2 c_0_0_2_18x11
      (any_drop_split _ _ 32 1 c_0_0_2_18x12
      (any_drop_split _ _ 33 6 c_0_0_2_18x13
      (c_0_0_2_18x14)))))))))))))))

theorem c_0_0_2_20x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 0).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_20x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 3).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_20x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 8).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_20x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 16).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_20x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 18).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_20x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 22).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_20x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 27).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_20x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 30).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_20x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 20])).drop 36).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_20 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 20]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 20] 6
    (any_drop_split _ _ 0 3 c_0_0_2_20x0
      (any_drop_split _ _ 3 5 c_0_0_2_20x1
      (any_drop_split _ _ 8 8 c_0_0_2_20x2
      (any_drop_split _ _ 16 2 c_0_0_2_20x3
      (any_drop_split _ _ 18 4 c_0_0_2_20x4
      (any_drop_split _ _ 22 5 c_0_0_2_20x5
      (any_drop_split _ _ 27 1 c_0_0_2_20x6
      (any_drop_split _ _ 28 1 (heavy_step (specP 1 4) [0, 0, 2, 20] 28 6 n_0_0_2_20_28)
      (any_drop_split _ _ 29 1 (heavy_step (specP 1 4) [0, 0, 2, 20] 29 6 n_0_0_2_20_29)
      (any_drop_split _ _ 30 6 c_0_0_2_20x9
      (c_0_0_2_20x10)))))))))))

theorem c_0_0_2_5x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 1).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 7).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 11).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 19).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 29).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 42).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 44).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 47).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 53).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 57).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 64).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 72).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 75).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 80).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 86).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_5x21 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 5])).drop 88).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_5 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 5] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 2, 5] 0 6 n_0_0_2_5_0)
      (any_drop_split _ _ 1 6 c_0_0_2_5x1
      (any_drop_split _ _ 7 3 c_0_0_2_5x2
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 2, 5] 10 6 n_0_0_2_5_10)
      (any_drop_split _ _ 11 8 c_0_0_2_5x4
      (any_drop_split _ _ 19 10 c_0_0_2_5x5
      (any_drop_split _ _ 29 13 c_0_0_2_5x6
      (any_drop_split _ _ 42 2 c_0_0_2_5x7
      (any_drop_split _ _ 44 2 c_0_0_2_5x8
      (any_drop_split _ _ 46 1 (heavy_step (specP 1 4) [0, 0, 2, 5] 46 6 n_0_0_2_5_46)
      (any_drop_split _ _ 47 6 c_0_0_2_5x10
      (any_drop_split _ _ 53 3 c_0_0_2_5x11
      (any_drop_split _ _ 56 1 (heavy_step (specP 1 4) [0, 0, 2, 5] 56 6 n_0_0_2_5_56)
      (any_drop_split _ _ 57 6 c_0_0_2_5x13
      (any_drop_split _ _ 63 1 (heavy_step (specP 1 4) [0, 0, 2, 5] 63 6 n_0_0_2_5_63)
      (any_drop_split _ _ 64 8 c_0_0_2_5x15
      (any_drop_split _ _ 72 3 c_0_0_2_5x16
      (any_drop_split _ _ 75 4 c_0_0_2_5x17
      (any_drop_split _ _ 79 1 (heavy_step (specP 1 4) [0, 0, 2, 5] 79 6 n_0_0_2_5_79)
      (any_drop_split _ _ 80 6 c_0_0_2_5x19
      (any_drop_split _ _ 86 2 c_0_0_2_5x20
      (c_0_0_2_5x21))))))))))))))))))))))

theorem c_0_0_3_1x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 0).take 18).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_1x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 19).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_1x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 26).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_1x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 35).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_1x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 45).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_1x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 52).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_1x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 54).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_1x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 64).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_3_1 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 1])).drop 69).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_1 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 1] 6
    (any_drop_split _ _ 0 18 c_0_0_3_1x0
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 3, 1] 18 6 n_0_0_3_1_18)
      (any_drop_split _ _ 19 7 c_0_0_3_1x2
      (any_drop_split _ _ 26 9 c_0_0_3_1x3
      (any_drop_split _ _ 35 10 c_0_0_3_1x4
      (any_drop_split _ _ 45 7 c_0_0_3_1x5
      (any_drop_split _ _ 52 1 c_0_0_3_1x6
      (any_drop_split _ _ 53 1 (heavy_step (specP 1 4) [0, 0, 3, 1] 53 6 n_0_0_3_1_53)
      (any_drop_split _ _ 54 10 c_0_0_3_1x8
      (any_drop_split _ _ 64 4 c_0_0_3_1x9
      (any_drop_split _ _ 68 1 (heavy_step (specP 1 4) [0, 0, 3, 1] 68 6 n_0_0_3_1_68)
      (t_0_0_3_1))))))))))))

theorem c_0_0_3_6x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 0).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 14).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 23).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 37).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 43).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 47).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 56).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 63).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 64).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_6x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 65).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_3_6 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 6])).drop 67).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_6 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 6]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 6] 6
    (any_drop_split _ _ 0 14 c_0_0_3_6x0
      (any_drop_split _ _ 14 9 c_0_0_3_6x1
      (any_drop_split _ _ 23 14 c_0_0_3_6x2
      (any_drop_split _ _ 37 6 c_0_0_3_6x3
      (any_drop_split _ _ 43 4 c_0_0_3_6x4
      (any_drop_split _ _ 47 9 c_0_0_3_6x5
      (any_drop_split _ _ 56 7 c_0_0_3_6x6
      (any_drop_split _ _ 63 1 c_0_0_3_6x7
      (any_drop_split _ _ 64 1 c_0_0_3_6x8
      (any_drop_split _ _ 65 1 c_0_0_3_6x9
      (any_drop_split _ _ 66 1 (heavy_step (specP 1 4) [0, 0, 3, 6] 66 6 n_0_0_3_6_66)
      (t_0_0_3_6))))))))))))

theorem c_0_0_4_0x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 0])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_0x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 0])).drop 2).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_0x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 0])).drop 7).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_0x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 0])).drop 14).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_0x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 0])).drop 20).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_0x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 0])).drop 25).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_0x8 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 0])).drop 31).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_0 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 0] 6
    (any_drop_split _ _ 0 1 c_0_0_4_0x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 4, 0] 1 6 n_0_0_4_0_1)
      (any_drop_split _ _ 2 5 c_0_0_4_0x2
      (any_drop_split _ _ 7 7 c_0_0_4_0x3
      (any_drop_split _ _ 14 6 c_0_0_4_0x4
      (any_drop_split _ _ 20 5 c_0_0_4_0x5
      (any_drop_split _ _ 25 5 c_0_0_4_0x6
      (any_drop_split _ _ 30 1 (heavy_step (specP 1 4) [0, 0, 4, 0] 30 6 n_0_0_4_0_30)
      (c_0_0_4_0x8)))))))))

theorem c_0_0_4_2x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 2])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_2x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 2])).drop 6).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_2x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 2])).drop 14).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_2x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 2])).drop 20).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_2x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 2])).drop 27).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_2x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 2])).drop 34).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_2x6 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 2])).drop 39).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_2 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 2] 6
    (any_drop_split _ _ 0 6 c_0_0_4_2x0
      (any_drop_split _ _ 6 8 c_0_0_4_2x1
      (any_drop_split _ _ 14 6 c_0_0_4_2x2
      (any_drop_split _ _ 20 7 c_0_0_4_2x3
      (any_drop_split _ _ 27 7 c_0_0_4_2x4
      (any_drop_split _ _ 34 5 c_0_0_4_2x5
      (c_0_0_4_2x6)))))))

end Zeros1

end PlaneGram

end Conway99
