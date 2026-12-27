module

public import Conway99.PlaneSearch.Zeros1D

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem c_0_0_0_17_50_0x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 0, 17, 50, 0])).drop 0).take 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_17_50_0x1 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 0, 17, 50, 0])).drop 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_17_50_0 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 0, 17, 50, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 17, 50, 0] 4
    (any_drop_split _ _ 0 5 c_0_0_0_17_50_0x0
      (c_0_0_0_17_50_0x1))

theorem c_0_0_3_13_31_1x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 1])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_1x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 1])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_1x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 1])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_1x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 1])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_1x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 1])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_1x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 1])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_1x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 1])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_13_31_1 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 13, 31, 1] 4
    (any_drop_split _ _ 0 1 c_0_0_3_13_31_1x0
      (any_drop_split _ _ 1 1 c_0_0_3_13_31_1x1
      (any_drop_split _ _ 2 1 c_0_0_3_13_31_1x2
      (any_drop_split _ _ 3 1 c_0_0_3_13_31_1x3
      (any_drop_split _ _ 4 1 c_0_0_3_13_31_1x4
      (any_drop_split _ _ 5 1 c_0_0_3_13_31_1x5
      (c_0_0_3_13_31_1x6)))))))

theorem c_0_0_3_13_31_24x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 24])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_24x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 24])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_24x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 24])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_24x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 24])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_24x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 24])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_24x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 24])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_24x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 24])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_13_31_24 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 13, 31, 24] 4
    (any_drop_split _ _ 0 1 c_0_0_3_13_31_24x0
      (any_drop_split _ _ 1 1 c_0_0_3_13_31_24x1
      (any_drop_split _ _ 2 1 c_0_0_3_13_31_24x2
      (any_drop_split _ _ 3 1 c_0_0_3_13_31_24x3
      (any_drop_split _ _ 4 1 c_0_0_3_13_31_24x4
      (any_drop_split _ _ 5 1 c_0_0_3_13_31_24x5
      (c_0_0_3_13_31_24x6)))))))

theorem c_0_0_3_13_31_27x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 27])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_27x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 27])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_27x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 27])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_27x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 27])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_27x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 27])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_27x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 27])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_27x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 27])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_13_31_27 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 27]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 13, 31, 27] 4
    (any_drop_split _ _ 0 1 c_0_0_3_13_31_27x0
      (any_drop_split _ _ 1 1 c_0_0_3_13_31_27x1
      (any_drop_split _ _ 2 1 c_0_0_3_13_31_27x2
      (any_drop_split _ _ 3 1 c_0_0_3_13_31_27x3
      (any_drop_split _ _ 4 1 c_0_0_3_13_31_27x4
      (any_drop_split _ _ 5 1 c_0_0_3_13_31_27x5
      (c_0_0_3_13_31_27x6)))))))

theorem c_0_0_3_13_31_7x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 7])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_7x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 7])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_7x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 7])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_7x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 7])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_7x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 7])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_7x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 7])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_13_31_7x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 7])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_13_31_7 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 13, 31, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 13, 31, 7] 4
    (any_drop_split _ _ 0 1 c_0_0_3_13_31_7x0
      (any_drop_split _ _ 1 1 c_0_0_3_13_31_7x1
      (any_drop_split _ _ 2 1 c_0_0_3_13_31_7x2
      (any_drop_split _ _ 3 1 c_0_0_3_13_31_7x3
      (any_drop_split _ _ 4 1 c_0_0_3_13_31_7x4
      (any_drop_split _ _ 5 1 c_0_0_3_13_31_7x5
      (c_0_0_3_13_31_7x6)))))))

theorem c_0_0_0_11_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 0])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_11_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 0])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_11_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 11, 0] 5
    (any_drop_split _ _ 0 5 c_0_0_0_11_0x0
      (c_0_0_0_11_0x1))

theorem c_0_0_0_11_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 12])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_11_12x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 12])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_11_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 11, 12] 5
    (any_drop_split _ _ 0 4 c_0_0_0_11_12x0
      (c_0_0_0_11_12x1))

theorem c_0_0_0_11_44x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 44])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_11_44x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 44])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_11_44x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 44])).drop 5).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_11_44x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 44])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_11_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 11, 44] 5
    (any_drop_split _ _ 0 4 c_0_0_0_11_44x0
      (any_drop_split _ _ 4 1 c_0_0_0_11_44x1
      (any_drop_split _ _ 5 2 c_0_0_0_11_44x2
      (c_0_0_0_11_44x3))))

theorem c_0_0_0_11_56x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 56])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_11_56x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 56])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_11_56 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 56]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 11, 56] 5
    (any_drop_split _ _ 0 4 c_0_0_0_11_56x0
      (c_0_0_0_11_56x1))

theorem c_0_0_0_11_73x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 73])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_11_73 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 73]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 11, 73] 5
    (c_0_0_0_11_73x0)

theorem c_0_0_0_11_84x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 84])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_11_84x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 84])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_11_84 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 11, 84]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 11, 84] 5
    (any_drop_split _ _ 0 8 c_0_0_0_11_84x0
      (c_0_0_0_11_84x1))

theorem c_0_0_0_17_50x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 50])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_50x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 50])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_50x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 50])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_50x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 50])).drop 5).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_50x5 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 50])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_17_50 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 50]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 17, 50] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 0, 17, 50] 0 5 n_0_0_0_17_50_0)
      (any_drop_split _ _ 1 1 c_0_0_0_17_50x1
      (any_drop_split _ _ 2 2 c_0_0_0_17_50x2
      (any_drop_split _ _ 4 1 c_0_0_0_17_50x3
      (any_drop_split _ _ 5 2 c_0_0_0_17_50x4
      (c_0_0_0_17_50x5))))))

theorem c_0_0_0_17_63x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 63])).drop 0).take 18).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_17_63x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 63])).drop 18).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_17_63 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 17, 63]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 17, 63] 5
    (any_drop_split _ _ 0 18 c_0_0_0_17_63x0
      (c_0_0_0_17_63x1))

theorem c_0_0_1_20_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 12])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_20_12x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 12])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_20_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 20, 12] 5
    (any_drop_split _ _ 0 2 c_0_0_1_20_12x0
      (c_0_0_1_20_12x1))

theorem c_0_0_1_20_26x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 26])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_20_26x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 26])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_20_26 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 26]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 20, 26] 5
    (any_drop_split _ _ 0 2 c_0_0_1_20_26x0
      (c_0_0_1_20_26x1))

theorem c_0_0_1_20_28x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 28])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_20_28x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 28])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_20_28 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 28]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 20, 28] 5
    (any_drop_split _ _ 0 3 c_0_0_1_20_28x0
      (c_0_0_1_20_28x1))

theorem c_0_0_1_20_42x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 42])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_20_42x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 42])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_20_42 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 20, 42]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 20, 42] 5
    (any_drop_split _ _ 0 4 c_0_0_1_20_42x0
      (c_0_0_1_20_42x1))

theorem c_0_0_2_10_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 1])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_1x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 1])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_1x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 1])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_10_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 10, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_2_10_1x0
      (any_drop_split _ _ 4 2 c_0_0_2_10_1x1
      (c_0_0_2_10_1x2)))

theorem c_0_0_2_10_24x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 24])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_24x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 24])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_10_24 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 10, 24] 5
    (any_drop_split _ _ 0 3 c_0_0_2_10_24x0
      (c_0_0_2_10_24x1))

theorem c_0_0_2_10_32x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 32])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_32x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 32])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_10_32 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 32]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 10, 32] 5
    (any_drop_split _ _ 0 4 c_0_0_2_10_32x0
      (c_0_0_2_10_32x1))

theorem c_0_0_2_10_44x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 44])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_10_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 10, 44] 5
    (c_0_0_2_10_44x0)

theorem c_0_0_2_10_5x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 5])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_5x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 5])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_5x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 5])).drop 5).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_5x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 5])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_10_5 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 10, 5] 5
    (any_drop_split _ _ 0 4 c_0_0_2_10_5x0
      (any_drop_split _ _ 4 1 c_0_0_2_10_5x1
      (any_drop_split _ _ 5 2 c_0_0_2_10_5x2
      (c_0_0_2_10_5x3))))

theorem c_0_0_2_10_51x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 51])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_51x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 51])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_10_51 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 51]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 10, 51] 5
    (any_drop_split _ _ 0 4 c_0_0_2_10_51x0
      (c_0_0_2_10_51x1))

theorem c_0_0_2_10_55x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 55])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_10_55x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 55])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_10_55 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 10, 55]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 10, 55] 5
    (any_drop_split _ _ 0 4 c_0_0_2_10_55x0
      (c_0_0_2_10_55x1))

theorem c_0_0_2_14_16x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 14, 16])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_14_16x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 14, 16])).drop 7).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_14_16x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 14, 16])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_14_16 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 14, 16]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 14, 16] 5
    (any_drop_split _ _ 0 7 c_0_0_2_14_16x0
      (any_drop_split _ _ 7 7 c_0_0_2_14_16x1
      (c_0_0_2_14_16x2)))

theorem c_0_0_2_14_8x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 14, 8])).drop 0).take 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_14_8x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 14, 8])).drop 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_14_8 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 14, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 14, 8] 5
    (any_drop_split _ _ 0 10 c_0_0_2_14_8x0
      (c_0_0_2_14_8x1))

theorem c_0_0_2_6_27x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 27])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_6_27x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 27])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_6_27 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 27]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 6, 27] 5
    (any_drop_split _ _ 0 4 c_0_0_2_6_27x0
      (c_0_0_2_6_27x1))

theorem c_0_0_2_6_29x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 29])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_6_29x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 29])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_6_29x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 29])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_6_29x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 29])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_6_29 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 29]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 6, 29] 5
    (any_drop_split _ _ 0 2 c_0_0_2_6_29x0
      (any_drop_split _ _ 2 2 c_0_0_2_6_29x1
      (any_drop_split _ _ 4 2 c_0_0_2_6_29x2
      (c_0_0_2_6_29x3))))

theorem c_0_0_2_6_60x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 60])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_6_60x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 60])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_6_60 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 60]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 6, 60] 5
    (any_drop_split _ _ 0 4 c_0_0_2_6_60x0
      (c_0_0_2_6_60x1))

theorem c_0_0_2_6_75x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 75])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_6_75x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 75])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_6_75 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 6, 75]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 6, 75] 5
    (any_drop_split _ _ 0 4 c_0_0_2_6_75x0
      (c_0_0_2_6_75x1))

theorem c_0_0_3_13_31x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 13, 31])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_13_31x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 13, 31])).drop 2).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_13_31x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 13, 31])).drop 8).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_13_31x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 13, 31])).drop 14).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_13_31x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 13, 31])).drop 21).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_13_31x8 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 13, 31])).drop 25).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_13_31x10 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 13, 31])).drop 28).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_13_31 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 13, 31]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 13, 31] 5
    (any_drop_split _ _ 0 1 c_0_0_3_13_31x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 3, 13, 31] 1 5 n_0_0_3_13_31_1)
      (any_drop_split _ _ 2 5 c_0_0_3_13_31x2
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 3, 13, 31] 7 5 n_0_0_3_13_31_7)
      (any_drop_split _ _ 8 6 c_0_0_3_13_31x4
      (any_drop_split _ _ 14 7 c_0_0_3_13_31x5
      (any_drop_split _ _ 21 3 c_0_0_3_13_31x6
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 3, 13, 31] 24 5 n_0_0_3_13_31_24)
      (any_drop_split _ _ 25 2 c_0_0_3_13_31x8
      (any_drop_split _ _ 27 1 (heavy_step (specP 1 4) [0, 0, 3, 13, 31] 27 5 n_0_0_3_13_31_27)
      (c_0_0_3_13_31x10)))))))))))

theorem c_0_0_3_15_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 1])).drop 0).take 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_1x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 1])).drop 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_15_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 15, 1] 5
    (any_drop_split _ _ 0 19 c_0_0_3_15_1x0
      (c_0_0_3_15_1x1))

theorem c_0_0_3_15_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 2])).drop 0).take 18).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_2x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 2])).drop 18).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_15_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 15, 2] 5
    (any_drop_split _ _ 0 18 c_0_0_3_15_2x0
      (c_0_0_3_15_2x1))

theorem c_0_0_3_15_4x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 4])).drop 0).take 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_4x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 4])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_15_4 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 15, 4] 5
    (any_drop_split _ _ 0 17 c_0_0_3_15_4x0
      (c_0_0_3_15_4x1))

theorem c_0_0_3_15_5x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 5])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_5x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 5])).drop 8).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_5x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 5])).drop 16).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_5x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 5])).drop 24).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_5x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 5])).drop 28).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_5x5 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 5])).drop 32).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_15_5 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 15, 5] 5
    (any_drop_split _ _ 0 8 c_0_0_3_15_5x0
      (any_drop_split _ _ 8 8 c_0_0_3_15_5x1
      (any_drop_split _ _ 16 8 c_0_0_3_15_5x2
      (any_drop_split _ _ 24 4 c_0_0_3_15_5x3
      (any_drop_split _ _ 28 4 c_0_0_3_15_5x4
      (c_0_0_3_15_5x5))))))

theorem c_0_0_3_15_6x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 6])).drop 0).take 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_6x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 6])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_15_6 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 6]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 15, 6] 5
    (any_drop_split _ _ 0 17 c_0_0_3_15_6x0
      (c_0_0_3_15_6x1))

theorem c_0_0_3_15_7x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 7])).drop 0).take 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_7x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 7])).drop 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_15_7 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 15, 7] 5
    (any_drop_split _ _ 0 19 c_0_0_3_15_7x0
      (c_0_0_3_15_7x1))

theorem c_0_0_3_15_8x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 8])).drop 0).take 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_15_8x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 8])).drop 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_15_8 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 15, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 15, 8] 5
    (any_drop_split _ _ 0 19 c_0_0_3_15_8x0
      (c_0_0_3_15_8x1))

theorem c_0_0_3_9_66x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 9, 66])).drop 0).take 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_9_66x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 9, 66])).drop 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_9_66 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 9, 66]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 9, 66] 5
    (any_drop_split _ _ 0 19 c_0_0_3_9_66x0
      (c_0_0_3_9_66x1))

theorem c_0_0_4_3_21x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 3, 21])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_3_21x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 3, 21])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_3_21 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 3, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 3, 21] 5
    (any_drop_split _ _ 0 2 c_0_0_4_3_21x0
      (c_0_0_4_3_21x1))

theorem c_0_0_4_3_7x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 3, 7])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_3_7x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 3, 7])).drop 1).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_3_7x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 3, 7])).drop 5).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_3_7x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 3, 7])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_3_7 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 3, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 3, 7] 5
    (any_drop_split _ _ 0 1 c_0_0_4_3_7x0
      (any_drop_split _ _ 1 4 c_0_0_4_3_7x1
      (any_drop_split _ _ 5 4 c_0_0_4_3_7x2
      (c_0_0_4_3_7x3))))

theorem c_0_0_0_11x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 1).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 6).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 13).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 22).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 32).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 35).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 36).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 39).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 45).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 53).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 57).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 66).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 74).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 83).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 85).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_11x21 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 11])).drop 90).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_11 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 11] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 0, 11] 0 6 n_0_0_0_11_0)
      (any_drop_split _ _ 1 5 c_0_0_0_11x1
      (any_drop_split _ _ 6 6 c_0_0_0_11x2
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 0, 11] 12 6 n_0_0_0_11_12)
      (any_drop_split _ _ 13 9 c_0_0_0_11x4
      (any_drop_split _ _ 22 10 c_0_0_0_11x5
      (any_drop_split _ _ 32 3 c_0_0_0_11x6
      (any_drop_split _ _ 35 1 c_0_0_0_11x7
      (any_drop_split _ _ 36 3 c_0_0_0_11x8
      (any_drop_split _ _ 39 5 c_0_0_0_11x9
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 0, 11] 44 6 n_0_0_0_11_44)
      (any_drop_split _ _ 45 8 c_0_0_0_11x11
      (any_drop_split _ _ 53 3 c_0_0_0_11x12
      (any_drop_split _ _ 56 1 (heavy_step (specP 1 4) [0, 0, 0, 11] 56 6 n_0_0_0_11_56)
      (any_drop_split _ _ 57 9 c_0_0_0_11x14
      (any_drop_split _ _ 66 7 c_0_0_0_11x15
      (any_drop_split _ _ 73 1 (heavy_step (specP 1 4) [0, 0, 0, 11] 73 6 n_0_0_0_11_73)
      (any_drop_split _ _ 74 9 c_0_0_0_11x17
      (any_drop_split _ _ 83 1 c_0_0_0_11x18
      (any_drop_split _ _ 84 1 (heavy_step (specP 1 4) [0, 0, 0, 11] 84 6 n_0_0_0_11_84)
      (any_drop_split _ _ 85 5 c_0_0_0_11x20
      (c_0_0_0_11x21))))))))))))))))))))))

theorem c_0_0_0_17x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 17])).drop 0).take 18).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_17x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 17])).drop 18).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_17x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 17])).drop 32).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_17x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 17])).drop 38).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_17x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 17])).drop 51).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_17x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 17])).drop 59).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_17x8 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 17])).drop 64).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_17 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 17]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 17] 6
    (any_drop_split _ _ 0 18 c_0_0_0_17x0
      (any_drop_split _ _ 18 14 c_0_0_0_17x1
      (any_drop_split _ _ 32 6 c_0_0_0_17x2
      (any_drop_split _ _ 38 12 c_0_0_0_17x3
      (any_drop_split _ _ 50 1 (heavy_step (specP 1 4) [0, 0, 0, 17] 50 6 n_0_0_0_17_50)
      (any_drop_split _ _ 51 8 c_0_0_0_17x5
      (any_drop_split _ _ 59 4 c_0_0_0_17x6
      (any_drop_split _ _ 63 1 (heavy_step (specP 1 4) [0, 0, 0, 17] 63 6 n_0_0_0_17_63)
      (c_0_0_0_17x8)))))))))

theorem c_0_0_1_20x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 20])).drop 0).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_20x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 20])).drop 10).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_20x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 20])).drop 13).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_20x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 20])).drop 21).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_20x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 20])).drop 27).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_20x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 20])).drop 29).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_20x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 20])).drop 39).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_1_20 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 20])).drop 43).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_20 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 20]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 20] 6
    (any_drop_split _ _ 0 10 c_0_0_1_20x0
      (any_drop_split _ _ 10 2 c_0_0_1_20x1
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 1, 20] 12 6 n_0_0_1_20_12)
      (any_drop_split _ _ 13 8 c_0_0_1_20x3
      (any_drop_split _ _ 21 5 c_0_0_1_20x4
      (any_drop_split _ _ 26 1 (heavy_step (specP 1 4) [0, 0, 1, 20] 26 6 n_0_0_1_20_26)
      (any_drop_split _ _ 27 1 c_0_0_1_20x6
      (any_drop_split _ _ 28 1 (heavy_step (specP 1 4) [0, 0, 1, 20] 28 6 n_0_0_1_20_28)
      (any_drop_split _ _ 29 10 c_0_0_1_20x8
      (any_drop_split _ _ 39 3 c_0_0_1_20x9
      (any_drop_split _ _ 42 1 (heavy_step (specP 1 4) [0, 0, 1, 20] 42 6 n_0_0_1_20_42)
      (t_0_0_1_20))))))))))))

theorem c_0_0_2_10x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 2).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 6).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 12).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 16).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 22).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 25).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 33).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 42).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 45).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 47).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 48).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 52).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 56).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 59).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 62).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x23 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 63).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x24 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 67).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x25 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 73).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x26 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 76).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x27 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 79).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x28 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 81).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x29 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 87).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_10x30 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 10])).drop 90).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_10 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 10]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 10] 6
    (any_drop_split _ _ 0 1 c_0_0_2_10x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 2, 10] 1 6 n_0_0_2_10_1)
      (any_drop_split _ _ 2 3 c_0_0_2_10x2
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 2, 10] 5 6 n_0_0_2_10_5)
      (any_drop_split _ _ 6 6 c_0_0_2_10x4
      (any_drop_split _ _ 12 4 c_0_0_2_10x5
      (any_drop_split _ _ 16 6 c_0_0_2_10x6
      (any_drop_split _ _ 22 2 c_0_0_2_10x7
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 2, 10] 24 6 n_0_0_2_10_24)
      (any_drop_split _ _ 25 7 c_0_0_2_10x9
      (any_drop_split _ _ 32 1 (heavy_step (specP 1 4) [0, 0, 2, 10] 32 6 n_0_0_2_10_32)
      (any_drop_split _ _ 33 9 c_0_0_2_10x11
      (any_drop_split _ _ 42 2 c_0_0_2_10x12
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 2, 10] 44 6 n_0_0_2_10_44)
      (any_drop_split _ _ 45 2 c_0_0_2_10x14
      (any_drop_split _ _ 47 1 c_0_0_2_10x15
      (any_drop_split _ _ 48 3 c_0_0_2_10x16
      (any_drop_split _ _ 51 1 (heavy_step (specP 1 4) [0, 0, 2, 10] 51 6 n_0_0_2_10_51)
      (any_drop_split _ _ 52 3 c_0_0_2_10x18
      (any_drop_split _ _ 55 1 (heavy_step (specP 1 4) [0, 0, 2, 10] 55 6 n_0_0_2_10_55)
      (any_drop_split _ _ 56 3 c_0_0_2_10x20
      (any_drop_split _ _ 59 3 c_0_0_2_10x21
      (any_drop_split _ _ 62 1 c_0_0_2_10x22
      (any_drop_split _ _ 63 4 c_0_0_2_10x23
      (any_drop_split _ _ 67 6 c_0_0_2_10x24
      (any_drop_split _ _ 73 3 c_0_0_2_10x25
      (any_drop_split _ _ 76 3 c_0_0_2_10x26
      (any_drop_split _ _ 79 2 c_0_0_2_10x27
      (any_drop_split _ _ 81 6 c_0_0_2_10x28
      (any_drop_split _ _ 87 3 c_0_0_2_10x29
      (c_0_0_2_10x30)))))))))))))))))))))))))))))))

theorem c_0_0_2_14x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 14])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_14x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 14])).drop 2).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_14x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 14])).drop 6).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_14x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 14])).drop 9).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_14x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 14])).drop 15).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_14x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 14])).drop 17).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_14x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 14])).drop 20).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_14x9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 14])).drop 25).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_14 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 14]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 14] 6
    (any_drop_split _ _ 0 2 c_0_0_2_14x0
      (any_drop_split _ _ 2 4 c_0_0_2_14x1
      (any_drop_split _ _ 6 2 c_0_0_2_14x2
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 2, 14] 8 6 n_0_0_2_14_8)
      (any_drop_split _ _ 9 6 c_0_0_2_14x4
      (any_drop_split _ _ 15 1 c_0_0_2_14x5
      (any_drop_split _ _ 16 1 (heavy_step (specP 1 4) [0, 0, 2, 14] 16 6 n_0_0_2_14_16)
      (any_drop_split _ _ 17 3 c_0_0_2_14x7
      (any_drop_split _ _ 20 5 c_0_0_2_14x8
      (c_0_0_2_14x9))))))))))

theorem c_0_0_2_4x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 4])).drop 0).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 4])).drop 5).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 4])).drop 9).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 4])).drop 17).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 4])).drop 22).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 4])).drop 29).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 4])).drop 37).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_4x7 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 4])).drop 42).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_4 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 4] 6
    (any_drop_split _ _ 0 5 c_0_0_2_4x0
      (any_drop_split _ _ 5 4 c_0_0_2_4x1
      (any_drop_split _ _ 9 8 c_0_0_2_4x2
      (any_drop_split _ _ 17 5 c_0_0_2_4x3
      (any_drop_split _ _ 22 7 c_0_0_2_4x4
      (any_drop_split _ _ 29 8 c_0_0_2_4x5
      (any_drop_split _ _ 37 5 c_0_0_2_4x6
      (c_0_0_2_4x7))))))))

theorem c_0_0_2_6x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 0).take 16).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_6x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 16).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_6x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 28).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_6x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 30).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_6x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 42).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_6x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 52).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_6x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 61).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_6x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 76).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_6x12 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 6])).drop 86).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_6 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 6]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 6] 6
    (any_drop_split _ _ 0 16 c_0_0_2_6x0
      (any_drop_split _ _ 16 11 c_0_0_2_6x1
      (any_drop_split _ _ 27 1 (heavy_step (specP 1 4) [0, 0, 2, 6] 27 6 n_0_0_2_6_27)
      (any_drop_split _ _ 28 1 c_0_0_2_6x3
      (any_drop_split _ _ 29 1 (heavy_step (specP 1 4) [0, 0, 2, 6] 29 6 n_0_0_2_6_29)
      (any_drop_split _ _ 30 12 c_0_0_2_6x5
      (any_drop_split _ _ 42 10 c_0_0_2_6x6
      (any_drop_split _ _ 52 8 c_0_0_2_6x7
      (any_drop_split _ _ 60 1 (heavy_step (specP 1 4) [0, 0, 2, 6] 60 6 n_0_0_2_6_60)
      (any_drop_split _ _ 61 14 c_0_0_2_6x9
      (any_drop_split _ _ 75 1 (heavy_step (specP 1 4) [0, 0, 2, 6] 75 6 n_0_0_2_6_75)
      (any_drop_split _ _ 76 10 c_0_0_2_6x11
      (c_0_0_2_6x12)))))))))))))

theorem c_0_0_3_13x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 13])).drop 0).take 21).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_13x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 13])).drop 21).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_13x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 13])).drop 23).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_13x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 13])).drop 30).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_13x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 13])).drop 32).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_13x6 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 13])).drop 47).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_13 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 13]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 13] 6
    (any_drop_split _ _ 0 21 c_0_0_3_13x0
      (any_drop_split _ _ 21 2 c_0_0_3_13x1
      (any_drop_split _ _ 23 7 c_0_0_3_13x2
      (any_drop_split _ _ 30 1 c_0_0_3_13x3
      (any_drop_split _ _ 31 1 (heavy_step (specP 1 4) [0, 0, 3, 13] 31 6 n_0_0_3_13_31)
      (any_drop_split _ _ 32 15 c_0_0_3_13x5
      (c_0_0_3_13x6)))))))

theorem c_0_0_3_15x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 15])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_15x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 15])).drop 3).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_15x9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 15])).drop 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_15 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 15] 6
    (any_drop_split _ _ 0 1 c_0_0_3_15x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 3, 15] 1 6 n_0_0_3_15_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 3, 15] 2 6 n_0_0_3_15_2)
      (any_drop_split _ _ 3 1 c_0_0_3_15x3
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 3, 15] 4 6 n_0_0_3_15_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 3, 15] 5 6 n_0_0_3_15_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 1 4) [0, 0, 3, 15] 6 6 n_0_0_3_15_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 3, 15] 7 6 n_0_0_3_15_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 3, 15] 8 6 n_0_0_3_15_8)
      (c_0_0_3_15x9))))))))))

theorem c_0_0_3_9x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 0).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_9x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 9).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_9x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 21).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_9x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 28).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_9x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 30).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_9x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 41).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_9x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 52).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_9x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 53).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_9x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 54).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_3_9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 9])).drop 67).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_9 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 9]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 9] 6
    (any_drop_split _ _ 0 9 c_0_0_3_9x0
      (any_drop_split _ _ 9 12 c_0_0_3_9x1
      (any_drop_split _ _ 21 7 c_0_0_3_9x2
      (any_drop_split _ _ 28 2 c_0_0_3_9x3
      (any_drop_split _ _ 30 11 c_0_0_3_9x4
      (any_drop_split _ _ 41 11 c_0_0_3_9x5
      (any_drop_split _ _ 52 1 c_0_0_3_9x6
      (any_drop_split _ _ 53 1 c_0_0_3_9x7
      (any_drop_split _ _ 54 12 c_0_0_3_9x8
      (any_drop_split _ _ 66 1 (heavy_step (specP 1 4) [0, 0, 3, 9] 66 6 n_0_0_3_9_66)
      (t_0_0_3_9)))))))))))

theorem c_0_0_4_3x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 0).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 3).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 4).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 8).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 13).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 20).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 22).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 26).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 33).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_3x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 3])).drop 37).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_3 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 3] 6
    (any_drop_split _ _ 0 3 c_0_0_4_3x0
      (any_drop_split _ _ 3 1 c_0_0_4_3x1
      (any_drop_split _ _ 4 3 c_0_0_4_3x2
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 4, 3] 7 6 n_0_0_4_3_7)
      (any_drop_split _ _ 8 5 c_0_0_4_3x4
      (any_drop_split _ _ 13 7 c_0_0_4_3x5
      (any_drop_split _ _ 20 1 c_0_0_4_3x6
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 4, 3] 21 6 n_0_0_4_3_21)
      (any_drop_split _ _ 22 4 c_0_0_4_3x8
      (any_drop_split _ _ 26 7 c_0_0_4_3x9
      (any_drop_split _ _ 33 4 c_0_0_4_3x10
      (c_0_0_4_3x11))))))))))))

theorem c_0_0_4_6x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 6])).drop 0).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_6x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 6])).drop 4).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_6x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 6])).drop 10).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_6x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 6])).drop 17).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_6x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 6])).drop 24).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_6x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 6])).drop 30).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_6x6 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 6])).drop 39).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_6 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 6]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 6] 6
    (any_drop_split _ _ 0 4 c_0_0_4_6x0
      (any_drop_split _ _ 4 6 c_0_0_4_6x1
      (any_drop_split _ _ 10 7 c_0_0_4_6x2
      (any_drop_split _ _ 17 7 c_0_0_4_6x3
      (any_drop_split _ _ 24 6 c_0_0_4_6x4
      (any_drop_split _ _ 30 9 c_0_0_4_6x5
      (c_0_0_4_6x6)))))))

end Zeros1

end PlaneGram

end Conway99
