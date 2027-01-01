module

public import Conway99.PlaneSearch.Zeros1C

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem c_0_0_2_3_48_0x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 2, 3, 48, 0])).drop 0).take 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_2_3_48_0x1 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 2, 3, 48, 0])).drop 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_2_3_48_0 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 2, 3, 48, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 3, 48, 0] 4
    (any_drop_split _ _ 0 5 c_0_0_2_3_48_0x0
      (c_0_0_2_3_48_0x1))

theorem c_0_0_3_7_50_1x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 1])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_1x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 1])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_1x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 1])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_1x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 1])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_1x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 1])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_1x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 1])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_1x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 1])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_7_50_1 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 7, 50, 1] 4
    (any_drop_split _ _ 0 1 c_0_0_3_7_50_1x0
      (any_drop_split _ _ 1 1 c_0_0_3_7_50_1x1
      (any_drop_split _ _ 2 1 c_0_0_3_7_50_1x2
      (any_drop_split _ _ 3 1 c_0_0_3_7_50_1x3
      (any_drop_split _ _ 4 1 c_0_0_3_7_50_1x4
      (any_drop_split _ _ 5 1 c_0_0_3_7_50_1x5
      (c_0_0_3_7_50_1x6)))))))

theorem c_0_0_3_7_50_22x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 22])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_22x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 22])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_22x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 22])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_22x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 22])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_22x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 22])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_22x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 22])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_22x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 22])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_7_50_22 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 22]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 7, 50, 22] 4
    (any_drop_split _ _ 0 1 c_0_0_3_7_50_22x0
      (any_drop_split _ _ 1 1 c_0_0_3_7_50_22x1
      (any_drop_split _ _ 2 1 c_0_0_3_7_50_22x2
      (any_drop_split _ _ 3 1 c_0_0_3_7_50_22x3
      (any_drop_split _ _ 4 1 c_0_0_3_7_50_22x4
      (any_drop_split _ _ 5 1 c_0_0_3_7_50_22x5
      (c_0_0_3_7_50_22x6)))))))

theorem c_0_0_3_7_50_27x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 27])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_27x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 27])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_27x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 27])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_27x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 27])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_27x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 27])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_27x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 27])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_27x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 27])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_7_50_27 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 27]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 7, 50, 27] 4
    (any_drop_split _ _ 0 1 c_0_0_3_7_50_27x0
      (any_drop_split _ _ 1 1 c_0_0_3_7_50_27x1
      (any_drop_split _ _ 2 1 c_0_0_3_7_50_27x2
      (any_drop_split _ _ 3 1 c_0_0_3_7_50_27x3
      (any_drop_split _ _ 4 1 c_0_0_3_7_50_27x4
      (any_drop_split _ _ 5 1 c_0_0_3_7_50_27x5
      (c_0_0_3_7_50_27x6)))))))

theorem c_0_0_3_7_50_9x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 9])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_9x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 9])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_9x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 9])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_9x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 9])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_9x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 9])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_9x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 9])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_7_50_9x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 9])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_7_50_9 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 7, 50, 9]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 7, 50, 9] 4
    (any_drop_split _ _ 0 1 c_0_0_3_7_50_9x0
      (any_drop_split _ _ 1 1 c_0_0_3_7_50_9x1
      (any_drop_split _ _ 2 1 c_0_0_3_7_50_9x2
      (any_drop_split _ _ 3 1 c_0_0_3_7_50_9x3
      (any_drop_split _ _ 4 1 c_0_0_3_7_50_9x4
      (any_drop_split _ _ 5 1 c_0_0_3_7_50_9x5
      (c_0_0_3_7_50_9x6)))))))

theorem c_0_0_0_20_24x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 20, 24])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_20_24x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 20, 24])).drop 1).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_20_24x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 20, 24])).drop 5).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_20_24x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 20, 24])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_20_24 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 20, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 20, 24] 5
    (any_drop_split _ _ 0 1 c_0_0_0_20_24x0
      (any_drop_split _ _ 1 4 c_0_0_0_20_24x1
      (any_drop_split _ _ 5 4 c_0_0_0_20_24x2
      (c_0_0_0_20_24x3))))

theorem c_0_0_0_20_25x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 20, 25])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_20_25x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 20, 25])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_20_25 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 20, 25]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 20, 25] 5
    (any_drop_split _ _ 0 2 c_0_0_0_20_25x0
      (c_0_0_0_20_25x1))

theorem c_0_0_0_3_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 0])).drop 0).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 0])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 3, 0] 5
    (any_drop_split _ _ 0 9 c_0_0_0_3_0x0
      (c_0_0_0_3_0x1))

theorem c_0_0_0_3_18x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 18])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_18x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 18])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_18 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 3, 18] 5
    (any_drop_split _ _ 0 8 c_0_0_0_3_18x0
      (c_0_0_0_3_18x1))

theorem c_0_0_0_3_43x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 43])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_43x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 43])).drop 7).take 16).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_43x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 43])).drop 23).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_43 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 3, 43]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 3, 43] 5
    (any_drop_split _ _ 0 7 c_0_0_0_3_43x0
      (any_drop_split _ _ 7 16 c_0_0_0_3_43x1
      (c_0_0_0_3_43x2)))

theorem c_0_0_0_7_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 0])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_7_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 0])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_7_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 7, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_0_7_0x0
      (c_0_0_0_7_0x1))

theorem c_0_0_0_7_10x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 10])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_7_10x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 10])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_7_10x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 10])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_7_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 7, 10] 5
    (any_drop_split _ _ 0 1 c_0_0_0_7_10x0
      (any_drop_split _ _ 1 1 c_0_0_0_7_10x1
      (c_0_0_0_7_10x2)))

theorem c_0_0_0_7_21x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 21])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_7_21x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 21])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_7_21 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 7, 21] 5
    (any_drop_split _ _ 0 8 c_0_0_0_7_21x0
      (c_0_0_0_7_21x1))

theorem c_0_0_0_7_40x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 40])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_7_40 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 40]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 7, 40] 5
    (c_0_0_0_7_40x0)

theorem c_0_0_0_7_46x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 46])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_7_46x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 46])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_7_46 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 46]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 7, 46] 5
    (any_drop_split _ _ 0 3 c_0_0_0_7_46x0
      (c_0_0_0_7_46x1))

theorem c_0_0_0_7_56x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 56])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_7_56x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 56])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_7_56 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 7, 56]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 7, 56] 5
    (any_drop_split _ _ 0 4 c_0_0_0_7_56x0
      (c_0_0_0_7_56x1))

theorem c_0_0_0_8_26x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 8, 26])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_8_26 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 8, 26]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 8, 26] 5
    (c_0_0_0_8_26x0)

theorem c_0_0_0_8_4x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 8, 4])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_8_4x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 8, 4])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_8_4 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 8, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 8, 4] 5
    (any_drop_split _ _ 0 3 c_0_0_0_8_4x0
      (c_0_0_0_8_4x1))

theorem c_0_0_0_8_45x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 8, 45])).drop 0).take 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_8_45x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 8, 45])).drop 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_8_45 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 8, 45]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 8, 45] 5
    (any_drop_split _ _ 0 15 c_0_0_0_8_45x0
      (c_0_0_0_8_45x1))

theorem c_0_0_2_11_10x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 10])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_11_10x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 10])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_11_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 11, 10] 5
    (any_drop_split _ _ 0 6 c_0_0_2_11_10x0
      (c_0_0_2_11_10x1))

theorem c_0_0_2_11_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 2])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_11_2x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 2])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_11_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 11, 2] 5
    (any_drop_split _ _ 0 5 c_0_0_2_11_2x0
      (c_0_0_2_11_2x1))

theorem c_0_0_2_11_46x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 46])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_11_46x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 46])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_11_46 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 46]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 11, 46] 5
    (any_drop_split _ _ 0 4 c_0_0_2_11_46x0
      (c_0_0_2_11_46x1))

theorem c_0_0_2_11_54x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 54])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_11_54x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 54])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_11_54 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 54]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 11, 54] 5
    (any_drop_split _ _ 0 5 c_0_0_2_11_54x0
      (c_0_0_2_11_54x1))

theorem c_0_0_2_11_89x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 89])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_11_89x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 89])).drop 8).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_11_89x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 89])).drop 11).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_11_89 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 11, 89]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 11, 89] 5
    (any_drop_split _ _ 0 8 c_0_0_2_11_89x0
      (any_drop_split _ _ 8 3 c_0_0_2_11_89x1
      (c_0_0_2_11_89x2)))

theorem c_0_0_2_21_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 21, 2])).drop 0).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_21_2x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 21, 2])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_21_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 21, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 21, 2] 5
    (any_drop_split _ _ 0 9 c_0_0_2_21_2x0
      (c_0_0_2_21_2x1))

theorem c_0_0_2_21_30x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 21, 30])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_21_30x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 21, 30])).drop 8).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_21_30x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 21, 30])).drop 13).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_21_30 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 21, 30]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 21, 30] 5
    (any_drop_split _ _ 0 8 c_0_0_2_21_30x0
      (any_drop_split _ _ 8 5 c_0_0_2_21_30x1
      (c_0_0_2_21_30x2)))

theorem c_0_0_2_2_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 1])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_1x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 1])).drop 2).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_1x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 1])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_2_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 2, 1] 5
    (any_drop_split _ _ 0 2 c_0_0_2_2_1x0
      (any_drop_split _ _ 2 3 c_0_0_2_2_1x1
      (c_0_0_2_2_1x2)))

theorem c_0_0_2_2_10x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 10])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_2_10 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 2, 10] 5
    (c_0_0_2_2_10x0)

theorem c_0_0_2_2_22x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 22])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_22x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 22])).drop 1).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_22x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 22])).drop 4).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_22x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 22])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_2_22 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 22]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 2, 22] 5
    (any_drop_split _ _ 0 1 c_0_0_2_2_22x0
      (any_drop_split _ _ 1 3 c_0_0_2_2_22x1
      (any_drop_split _ _ 4 3 c_0_0_2_2_22x2
      (c_0_0_2_2_22x3))))

theorem c_0_0_2_2_34x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 34])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_34x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 34])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_2_34 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 34]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 2, 34] 5
    (any_drop_split _ _ 0 5 c_0_0_2_2_34x0
      (c_0_0_2_2_34x1))

theorem c_0_0_2_2_49x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 49])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_49x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 49])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_2_49 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 49]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 2, 49] 5
    (any_drop_split _ _ 0 6 c_0_0_2_2_49x0
      (c_0_0_2_2_49x1))

theorem c_0_0_2_2_55x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 55])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_55x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 55])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_2_55 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 55]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 2, 55] 5
    (any_drop_split _ _ 0 5 c_0_0_2_2_55x0
      (c_0_0_2_2_55x1))

theorem c_0_0_2_2_7x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 7])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_2_7x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 7])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_2_7 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 2, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 2, 7] 5
    (any_drop_split _ _ 0 4 c_0_0_2_2_7x0
      (c_0_0_2_2_7x1))

theorem c_0_0_2_3_30x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 30])).drop 0).take 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_3_30x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 30])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_3_30 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 30]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 3, 30] 5
    (any_drop_split _ _ 0 14 c_0_0_2_3_30x0
      (c_0_0_2_3_30x1))

theorem c_0_0_2_3_48x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 48])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_3_48x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 48])).drop 2).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_3_48x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 48])).drop 3).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_3_48x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 48])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_3_48x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 48])).drop 5).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_3_48x6 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 48])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_3_48 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 3, 48]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 3, 48] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 2, 3, 48] 0 5 n_0_0_2_3_48_0)
      (any_drop_split _ _ 1 1 c_0_0_2_3_48x1
      (any_drop_split _ _ 2 1 c_0_0_2_3_48x2
      (any_drop_split _ _ 3 1 c_0_0_2_3_48x3
      (any_drop_split _ _ 4 1 c_0_0_2_3_48x4
      (any_drop_split _ _ 5 2 c_0_0_2_3_48x5
      (c_0_0_2_3_48x6)))))))

theorem c_0_0_3_3_12x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 3, 12])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_3_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 3, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 3, 12] 5
    (c_0_0_3_3_12x0)

theorem c_0_0_3_4_4x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 4, 4])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_4_4x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 4, 4])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_4_4 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 4, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 4, 4] 5
    (any_drop_split _ _ 0 3 c_0_0_3_4_4x0
      (c_0_0_3_4_4x1))

theorem c_0_0_3_4_65x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 4, 65])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_4_65 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 4, 65]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 4, 65] 5
    (c_0_0_3_4_65x0)

theorem c_0_0_3_4_68x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 4, 68])).drop 0).take 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_4_68x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 4, 68])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_4_68 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 4, 68]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 4, 68] 5
    (any_drop_split _ _ 0 17 c_0_0_3_4_68x0
      (c_0_0_3_4_68x1))

theorem c_0_0_3_7_50x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 7, 50])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_7_50x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 7, 50])).drop 2).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_7_50x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 7, 50])).drop 8).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_7_50x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 7, 50])).drop 10).take 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_7_50x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 7, 50])).drop 20).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_7_50x8 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 7, 50])).drop 23).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_7_50x10 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 7, 50])).drop 28).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_7_50 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 7, 50]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 7, 50] 5
    (any_drop_split _ _ 0 1 c_0_0_3_7_50x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 3, 7, 50] 1 5 n_0_0_3_7_50_1)
      (any_drop_split _ _ 2 6 c_0_0_3_7_50x2
      (any_drop_split _ _ 8 1 c_0_0_3_7_50x3
      (any_drop_split _ _ 9 1 (heavy_step (specP 1 4) [0, 0, 3, 7, 50] 9 5 n_0_0_3_7_50_9)
      (any_drop_split _ _ 10 10 c_0_0_3_7_50x5
      (any_drop_split _ _ 20 2 c_0_0_3_7_50x6
      (any_drop_split _ _ 22 1 (heavy_step (specP 1 4) [0, 0, 3, 7, 50] 22 5 n_0_0_3_7_50_22)
      (any_drop_split _ _ 23 4 c_0_0_3_7_50x8
      (any_drop_split _ _ 27 1 (heavy_step (specP 1 4) [0, 0, 3, 7, 50] 27 5 n_0_0_3_7_50_27)
      (c_0_0_3_7_50x10)))))))))))

theorem c_0_0_0_20x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_20x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 6).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_20x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 12).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_20x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 15).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_20x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 20).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_20x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 26).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_20x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 29).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_20x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 31).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_20x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 20])).drop 36).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_20 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 20]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 20] 6
    (any_drop_split _ _ 0 6 c_0_0_0_20x0
      (any_drop_split _ _ 6 6 c_0_0_0_20x1
      (any_drop_split _ _ 12 3 c_0_0_0_20x2
      (any_drop_split _ _ 15 5 c_0_0_0_20x3
      (any_drop_split _ _ 20 4 c_0_0_0_20x4
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 0, 20] 24 6 n_0_0_0_20_24)
      (any_drop_split _ _ 25 1 (heavy_step (specP 1 4) [0, 0, 0, 20] 25 6 n_0_0_0_20_25)
      (any_drop_split _ _ 26 3 c_0_0_0_20x7
      (any_drop_split _ _ 29 2 c_0_0_0_20x8
      (any_drop_split _ _ 31 5 c_0_0_0_20x9
      (c_0_0_0_20x10)))))))))))

theorem c_0_0_0_3x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 1).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 11).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 15).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 19).take 19).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 38).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 41).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 44).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 55).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_3x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 3])).drop 60).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_3 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 3] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 0, 3] 0 6 n_0_0_0_3_0)
      (any_drop_split _ _ 1 10 c_0_0_0_3x1
      (any_drop_split _ _ 11 4 c_0_0_0_3x2
      (any_drop_split _ _ 15 3 c_0_0_0_3x3
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 0, 3] 18 6 n_0_0_0_3_18)
      (any_drop_split _ _ 19 19 c_0_0_0_3x5
      (any_drop_split _ _ 38 3 c_0_0_0_3x6
      (any_drop_split _ _ 41 2 c_0_0_0_3x7
      (any_drop_split _ _ 43 1 (heavy_step (specP 1 4) [0, 0, 0, 3] 43 6 n_0_0_0_3_43)
      (any_drop_split _ _ 44 11 c_0_0_0_3x9
      (any_drop_split _ _ 55 5 c_0_0_0_3x10
      (c_0_0_0_3x11))))))))))))

theorem c_0_0_0_7x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 1).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 7).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 11).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 18).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 22).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 35).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 41).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 47).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 50).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 53).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 54).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 57).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 67).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 78).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_7x20 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 7])).drop 87).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_7 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 7] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 0, 7] 0 6 n_0_0_0_7_0)
      (any_drop_split _ _ 1 6 c_0_0_0_7x1
      (any_drop_split _ _ 7 3 c_0_0_0_7x2
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 0, 7] 10 6 n_0_0_0_7_10)
      (any_drop_split _ _ 11 7 c_0_0_0_7x4
      (any_drop_split _ _ 18 3 c_0_0_0_7x5
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 0, 7] 21 6 n_0_0_0_7_21)
      (any_drop_split _ _ 22 13 c_0_0_0_7x7
      (any_drop_split _ _ 35 5 c_0_0_0_7x8
      (any_drop_split _ _ 40 1 (heavy_step (specP 1 4) [0, 0, 0, 7] 40 6 n_0_0_0_7_40)
      (any_drop_split _ _ 41 5 c_0_0_0_7x10
      (any_drop_split _ _ 46 1 (heavy_step (specP 1 4) [0, 0, 0, 7] 46 6 n_0_0_0_7_46)
      (any_drop_split _ _ 47 3 c_0_0_0_7x12
      (any_drop_split _ _ 50 3 c_0_0_0_7x13
      (any_drop_split _ _ 53 1 c_0_0_0_7x14
      (any_drop_split _ _ 54 2 c_0_0_0_7x15
      (any_drop_split _ _ 56 1 (heavy_step (specP 1 4) [0, 0, 0, 7] 56 6 n_0_0_0_7_56)
      (any_drop_split _ _ 57 10 c_0_0_0_7x17
      (any_drop_split _ _ 67 11 c_0_0_0_7x18
      (any_drop_split _ _ 78 9 c_0_0_0_7x19
      (c_0_0_0_7x20)))))))))))))))))))))

theorem c_0_0_0_8x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 8])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_8x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 8])).drop 5).take 21).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_8x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 8])).drop 27).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_8x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 8])).drop 39).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_8x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 8])).drop 46).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_8x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 8])).drop 55).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_8x9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 8])).drop 61).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_8 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 8] 6
    (any_drop_split _ _ 0 4 c_0_0_0_8x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 0, 8] 4 6 n_0_0_0_8_4)
      (any_drop_split _ _ 5 21 c_0_0_0_8x2
      (any_drop_split _ _ 26 1 (heavy_step (specP 1 4) [0, 0, 0, 8] 26 6 n_0_0_0_8_26)
      (any_drop_split _ _ 27 12 c_0_0_0_8x4
      (any_drop_split _ _ 39 6 c_0_0_0_8x5
      (any_drop_split _ _ 45 1 (heavy_step (specP 1 4) [0, 0, 0, 8] 45 6 n_0_0_0_8_45)
      (any_drop_split _ _ 46 9 c_0_0_0_8x7
      (any_drop_split _ _ 55 6 c_0_0_0_8x8
      (c_0_0_0_8x9))))))))))

theorem c_0_0_2_11x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 3).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 11).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 19).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 25).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 32).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 41).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 47).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 55).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 65).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 73).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 74).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 79).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 80).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_11x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 86).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_2_11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 11])).drop 90).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_11 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 11] 6
    (any_drop_split _ _ 0 2 c_0_0_2_11x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 2, 11] 2 6 n_0_0_2_11_2)
      (any_drop_split _ _ 3 7 c_0_0_2_11x2
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 2, 11] 10 6 n_0_0_2_11_10)
      (any_drop_split _ _ 11 8 c_0_0_2_11x4
      (any_drop_split _ _ 19 6 c_0_0_2_11x5
      (any_drop_split _ _ 25 7 c_0_0_2_11x6
      (any_drop_split _ _ 32 9 c_0_0_2_11x7
      (any_drop_split _ _ 41 5 c_0_0_2_11x8
      (any_drop_split _ _ 46 1 (heavy_step (specP 1 4) [0, 0, 2, 11] 46 6 n_0_0_2_11_46)
      (any_drop_split _ _ 47 7 c_0_0_2_11x10
      (any_drop_split _ _ 54 1 (heavy_step (specP 1 4) [0, 0, 2, 11] 54 6 n_0_0_2_11_54)
      (any_drop_split _ _ 55 10 c_0_0_2_11x12
      (any_drop_split _ _ 65 8 c_0_0_2_11x13
      (any_drop_split _ _ 73 1 c_0_0_2_11x14
      (any_drop_split _ _ 74 5 c_0_0_2_11x15
      (any_drop_split _ _ 79 1 c_0_0_2_11x16
      (any_drop_split _ _ 80 6 c_0_0_2_11x17
      (any_drop_split _ _ 86 3 c_0_0_2_11x18
      (any_drop_split _ _ 89 1 (heavy_step (specP 1 4) [0, 0, 2, 11] 89 6 n_0_0_2_11_89)
      (t_0_0_2_11)))))))))))))))))))))

theorem c_0_0_2_2x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 2).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 8).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 11).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 13).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 14).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 20).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 23).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 32).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 35).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 40).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 45).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 46).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 50).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 56).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 61).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x23 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 63).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x24 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 65).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x25 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 69).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x26 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 74).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x27 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 77).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x28 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 79).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x29 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 81).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x30 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 87).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_2x31 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 2])).drop 90).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_2 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_2_2x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 2, 2] 1 6 n_0_0_2_2_1)
      (any_drop_split _ _ 2 5 c_0_0_2_2x2
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 2, 2] 7 6 n_0_0_2_2_7)
      (any_drop_split _ _ 8 2 c_0_0_2_2x4
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 2, 2] 10 6 n_0_0_2_2_10)
      (any_drop_split _ _ 11 2 c_0_0_2_2x6
      (any_drop_split _ _ 13 1 c_0_0_2_2x7
      (any_drop_split _ _ 14 6 c_0_0_2_2x8
      (any_drop_split _ _ 20 2 c_0_0_2_2x9
      (any_drop_split _ _ 22 1 (heavy_step (specP 1 4) [0, 0, 2, 2] 22 6 n_0_0_2_2_22)
      (any_drop_split _ _ 23 9 c_0_0_2_2x11
      (any_drop_split _ _ 32 2 c_0_0_2_2x12
      (any_drop_split _ _ 34 1 (heavy_step (specP 1 4) [0, 0, 2, 2] 34 6 n_0_0_2_2_34)
      (any_drop_split _ _ 35 5 c_0_0_2_2x14
      (any_drop_split _ _ 40 5 c_0_0_2_2x15
      (any_drop_split _ _ 45 1 c_0_0_2_2x16
      (any_drop_split _ _ 46 3 c_0_0_2_2x17
      (any_drop_split _ _ 49 1 (heavy_step (specP 1 4) [0, 0, 2, 2] 49 6 n_0_0_2_2_49)
      (any_drop_split _ _ 50 5 c_0_0_2_2x19
      (any_drop_split _ _ 55 1 (heavy_step (specP 1 4) [0, 0, 2, 2] 55 6 n_0_0_2_2_55)
      (any_drop_split _ _ 56 5 c_0_0_2_2x21
      (any_drop_split _ _ 61 2 c_0_0_2_2x22
      (any_drop_split _ _ 63 2 c_0_0_2_2x23
      (any_drop_split _ _ 65 4 c_0_0_2_2x24
      (any_drop_split _ _ 69 5 c_0_0_2_2x25
      (any_drop_split _ _ 74 3 c_0_0_2_2x26
      (any_drop_split _ _ 77 2 c_0_0_2_2x27
      (any_drop_split _ _ 79 2 c_0_0_2_2x28
      (any_drop_split _ _ 81 6 c_0_0_2_2x29
      (any_drop_split _ _ 87 3 c_0_0_2_2x30
      (c_0_0_2_2x31))))))))))))))))))))))))))))))))

theorem c_0_0_2_21x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 21])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 21])).drop 3).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 21])).drop 6).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 21])).drop 13).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 21])).drop 19).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 21])).drop 26).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 21])).drop 28).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_21x9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 21])).drop 31).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_21 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 21] 6
    (any_drop_split _ _ 0 2 c_0_0_2_21x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 2, 21] 2 6 n_0_0_2_21_2)
      (any_drop_split _ _ 3 3 c_0_0_2_21x2
      (any_drop_split _ _ 6 7 c_0_0_2_21x3
      (any_drop_split _ _ 13 6 c_0_0_2_21x4
      (any_drop_split _ _ 19 7 c_0_0_2_21x5
      (any_drop_split _ _ 26 2 c_0_0_2_21x6
      (any_drop_split _ _ 28 2 c_0_0_2_21x7
      (any_drop_split _ _ 30 1 (heavy_step (specP 1 4) [0, 0, 2, 21] 30 6 n_0_0_2_21_30)
      (c_0_0_2_21x9))))))))))

theorem c_0_0_2_3x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 3])).drop 0).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_3x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 3])).drop 15).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_3x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 3])).drop 31).take 17).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_3x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 3])).drop 49).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_3x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 3])).drop 58).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_3x7 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 3])).drop 63).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_3 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 3] 6
    (any_drop_split _ _ 0 15 c_0_0_2_3x0
      (any_drop_split _ _ 15 15 c_0_0_2_3x1
      (any_drop_split _ _ 30 1 (heavy_step (specP 1 4) [0, 0, 2, 3] 30 6 n_0_0_2_3_30)
      (any_drop_split _ _ 31 17 c_0_0_2_3x3
      (any_drop_split _ _ 48 1 (heavy_step (specP 1 4) [0, 0, 2, 3] 48 6 n_0_0_2_3_48)
      (any_drop_split _ _ 49 9 c_0_0_2_3x5
      (any_drop_split _ _ 58 5 c_0_0_2_3x6
      (c_0_0_2_3x7))))))))

theorem c_0_0_3_3x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 3])).drop 0).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_3x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 3])).drop 11).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_3x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 3])).drop 13).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_3x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 3])).drop 21).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_3x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 3])).drop 22).take 19).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_3x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 3])).drop 41).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_3x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 3])).drop 45).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_3x8 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 3])).drop 56).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_3 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 3] 6
    (any_drop_split _ _ 0 11 c_0_0_3_3x0
      (any_drop_split _ _ 11 1 c_0_0_3_3x1
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 3, 3] 12 6 n_0_0_3_3_12)
      (any_drop_split _ _ 13 8 c_0_0_3_3x3
      (any_drop_split _ _ 21 1 c_0_0_3_3x4
      (any_drop_split _ _ 22 19 c_0_0_3_3x5
      (any_drop_split _ _ 41 4 c_0_0_3_3x6
      (any_drop_split _ _ 45 11 c_0_0_3_3x7
      (c_0_0_3_3x8)))))))))

theorem c_0_0_3_4x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 4])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_4x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 4])).drop 5).take 16).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_4x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 4])).drop 21).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_4x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 4])).drop 31).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_4x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 4])).drop 37).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_4x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 4])).drop 51).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_4x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 4])).drop 66).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_3_4 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 4])).drop 69).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_4 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 4] 6
    (any_drop_split _ _ 0 4 c_0_0_3_4x0
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 3, 4] 4 6 n_0_0_3_4_4)
      (any_drop_split _ _ 5 16 c_0_0_3_4x2
      (any_drop_split _ _ 21 10 c_0_0_3_4x3
      (any_drop_split _ _ 31 6 c_0_0_3_4x4
      (any_drop_split _ _ 37 14 c_0_0_3_4x5
      (any_drop_split _ _ 51 14 c_0_0_3_4x6
      (any_drop_split _ _ 65 1 (heavy_step (specP 1 4) [0, 0, 3, 4] 65 6 n_0_0_3_4_65)
      (any_drop_split _ _ 66 2 c_0_0_3_4x8
      (any_drop_split _ _ 68 1 (heavy_step (specP 1 4) [0, 0, 3, 4] 68 6 n_0_0_3_4_68)
      (t_0_0_3_4)))))))))))

theorem c_0_0_3_7x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 7])).drop 0).take 20).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_7x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 7])).drop 20).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_7x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 7])).drop 22).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_7x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 7])).drop 28).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_7x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 7])).drop 41).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_7x6 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 7])).drop 51).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_7 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 7] 6
    (any_drop_split _ _ 0 20 c_0_0_3_7x0
      (any_drop_split _ _ 20 2 c_0_0_3_7x1
      (any_drop_split _ _ 22 6 c_0_0_3_7x2
      (any_drop_split _ _ 28 13 c_0_0_3_7x3
      (any_drop_split _ _ 41 9 c_0_0_3_7x4
      (any_drop_split _ _ 50 1 (heavy_step (specP 1 4) [0, 0, 3, 7] 50 6 n_0_0_3_7_50)
      (c_0_0_3_7x6)))))))

end Zeros1

end PlaneGram

end Conway99
