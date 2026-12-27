module

public import Conway99.PlaneSearch.Zeros2A

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros2

open GramSearch

theorem c_0_0_0_2_0_2_0x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2, 0])).drop 0).take 19).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_2_0_2_0x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2, 0])).drop 19).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_2_0_2_0 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 0, 2, 0] 3
    (any_drop_split _ _ 0 19 c_0_0_0_2_0_2_0x0
      (c_0_0_0_2_0_2_0x1))

theorem c_0_0_0_2_0_2_17x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2, 17])).drop 0).take 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_2_0_2_17x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2, 17])).drop 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_2_0_2_17 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2, 17]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 0, 2, 17] 3
    (any_drop_split _ _ 0 18 c_0_0_0_2_0_2_17x0
      (c_0_0_0_2_0_2_17x1))

theorem c_0_0_0_2_0_53_0x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53, 0])).drop 0).take 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_2_0_53_0x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53, 0])).drop 18).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_2_0_53_0 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 0, 53, 0] 3
    (any_drop_split _ _ 0 18 c_0_0_0_2_0_53_0x0
      (c_0_0_0_2_0_53_0x1))

theorem c_0_0_0_2_0_53_17x0 :
    (((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53, 17])).drop 0).take 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_2_0_53_17x1 :
    ((expand (specP 2 5) 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53, 17])).drop 21).any (dfsOpt (specP 2 5) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_2_0_53_17 :
    dfsOpt (specP 2 5) 4 7 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53, 17]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 0, 53, 17] 3
    (any_drop_split _ _ 0 21 c_0_0_0_2_0_53_17x0
      (c_0_0_0_2_0_53_17x1))

theorem c_0_0_0_2_0_2x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2])).drop 1).take 13).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_0_2x2 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2])).drop 14).take 3).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_0_2x4 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_0_2 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 2]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 0, 2] 4
    (any_drop_split _ _ 0 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 0, 2] 0 4 n_0_0_0_2_0_2_0)
      (any_drop_split _ _ 1 13 c_0_0_0_2_0_2x1
      (any_drop_split _ _ 14 3 c_0_0_0_2_0_2x2
      (any_drop_split _ _ 17 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 0, 2] 17 4 n_0_0_0_2_0_2_17)
      (c_0_0_0_2_0_2x4)))))

theorem c_0_0_0_2_0_53x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53])).drop 1).take 14).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_0_53x2 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53])).drop 15).take 2).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_0_53x4 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_0_53 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 0, 53]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 0, 53] 4
    (any_drop_split _ _ 0 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 0, 53] 0 4 n_0_0_0_2_0_53_0)
      (any_drop_split _ _ 1 14 c_0_0_0_2_0_53x1
      (any_drop_split _ _ 15 2 c_0_0_0_2_0_53x2
      (any_drop_split _ _ 17 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 0, 53] 17 4 n_0_0_0_2_0_53_17)
      (c_0_0_0_2_0_53x4)))))

theorem c_0_0_0_2_15_63x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 15, 63])).drop 0).take 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_15_63x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 15, 63])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_15_63 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 15, 63]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 15, 63] 4
    (any_drop_split _ _ 0 18 c_0_0_0_2_15_63x0
      (c_0_0_0_2_15_63x1))

theorem c_0_0_0_2_17_49x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 17, 49])).drop 0).take 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_17_49x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 17, 49])).drop 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_17_49 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 17, 49]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 17, 49] 4
    (any_drop_split _ _ 0 24 c_0_0_0_2_17_49x0
      (c_0_0_0_2_17_49x1))

theorem c_0_0_0_3_5_69x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 5, 69])).drop 0).take 24).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_5_69x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 5, 69])).drop 24).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_5_69x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 5, 69])).drop 41).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_5_69 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 5, 69]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 5, 69] 4
    (any_drop_split _ _ 0 24 c_0_0_0_3_5_69x0
      (any_drop_split _ _ 24 17 c_0_0_0_3_5_69x1
      (c_0_0_0_3_5_69x2)))

theorem c_0_0_0_3_9_66x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 9, 66])).drop 0).take 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_9_66x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 9, 66])).drop 18).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_9_66 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 9, 66]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 9, 66] 4
    (any_drop_split _ _ 0 18 c_0_0_0_3_9_66x0
      (c_0_0_0_3_9_66x1))

theorem c_0_0_0_4_0_30x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 0, 30])).drop 0).take 20).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_4_0_30x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 0, 30])).drop 20).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_4_0_30 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 0, 30]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 0, 30] 4
    (any_drop_split _ _ 0 20 c_0_0_0_4_0_30x0
      (c_0_0_0_4_0_30x1))

theorem c_0_0_0_4_7_29x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 7, 29])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_4_7_29x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 7, 29])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_4_7_29 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 7, 29]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 7, 29] 4
    (any_drop_split _ _ 0 12 c_0_0_0_4_7_29x0
      (c_0_0_0_4_7_29x1))

theorem c_0_0_0_1_11x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 0).take 11).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 11).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 20).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 27).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 36).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 41).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 50).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 58).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 64).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 72).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 81).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_11x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11])).drop 87).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_11 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 11]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 11] 5
    (any_drop_split _ _ 0 11 c_0_0_0_1_11x0
      (any_drop_split _ _ 11 9 c_0_0_0_1_11x1
      (any_drop_split _ _ 20 7 c_0_0_0_1_11x2
      (any_drop_split _ _ 27 9 c_0_0_0_1_11x3
      (any_drop_split _ _ 36 5 c_0_0_0_1_11x4
      (any_drop_split _ _ 41 9 c_0_0_0_1_11x5
      (any_drop_split _ _ 50 8 c_0_0_0_1_11x6
      (any_drop_split _ _ 58 6 c_0_0_0_1_11x7
      (any_drop_split _ _ 64 8 c_0_0_0_1_11x8
      (any_drop_split _ _ 72 9 c_0_0_0_1_11x9
      (any_drop_split _ _ 81 6 c_0_0_0_1_11x10
      (c_0_0_0_1_11x11))))))))))))

theorem c_0_0_0_2_0x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 3).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 8).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 10).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 13).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 18).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 21).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 25).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 31).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 35).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 40).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 42).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 44).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 47).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 50).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 52).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 54).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 62).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 63).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 70).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x22 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 79).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x23 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 82).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x24 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 84).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x25 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 85).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_0x26 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0])).drop 86).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_0 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 0] 5
    (any_drop_split _ _ 0 2 c_0_0_0_2_0x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 0] 2 5 n_0_0_0_2_0_2)
      (any_drop_split _ _ 3 5 c_0_0_0_2_0x2
      (any_drop_split _ _ 8 2 c_0_0_0_2_0x3
      (any_drop_split _ _ 10 3 c_0_0_0_2_0x4
      (any_drop_split _ _ 13 5 c_0_0_0_2_0x5
      (any_drop_split _ _ 18 3 c_0_0_0_2_0x6
      (any_drop_split _ _ 21 4 c_0_0_0_2_0x7
      (any_drop_split _ _ 25 6 c_0_0_0_2_0x8
      (any_drop_split _ _ 31 4 c_0_0_0_2_0x9
      (any_drop_split _ _ 35 5 c_0_0_0_2_0x10
      (any_drop_split _ _ 40 2 c_0_0_0_2_0x11
      (any_drop_split _ _ 42 2 c_0_0_0_2_0x12
      (any_drop_split _ _ 44 3 c_0_0_0_2_0x13
      (any_drop_split _ _ 47 3 c_0_0_0_2_0x14
      (any_drop_split _ _ 50 2 c_0_0_0_2_0x15
      (any_drop_split _ _ 52 1 c_0_0_0_2_0x16
      (any_drop_split _ _ 53 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 0] 53 5 n_0_0_0_2_0_53)
      (any_drop_split _ _ 54 8 c_0_0_0_2_0x18
      (any_drop_split _ _ 62 1 c_0_0_0_2_0x19
      (any_drop_split _ _ 63 7 c_0_0_0_2_0x20
      (any_drop_split _ _ 70 9 c_0_0_0_2_0x21
      (any_drop_split _ _ 79 3 c_0_0_0_2_0x22
      (any_drop_split _ _ 82 2 c_0_0_0_2_0x23
      (any_drop_split _ _ 84 1 c_0_0_0_2_0x24
      (any_drop_split _ _ 85 1 c_0_0_0_2_0x25
      (c_0_0_0_2_0x26)))))))))))))))))))))))))))

theorem c_0_0_0_2_15x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 8).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 14).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 18).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 23).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 29).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 33).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 40).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 48).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 55).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 64).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_15x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15])).drop 69).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_15 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 15]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 15] 5
    (any_drop_split _ _ 0 8 c_0_0_0_2_15x0
      (any_drop_split _ _ 8 6 c_0_0_0_2_15x1
      (any_drop_split _ _ 14 4 c_0_0_0_2_15x2
      (any_drop_split _ _ 18 5 c_0_0_0_2_15x3
      (any_drop_split _ _ 23 6 c_0_0_0_2_15x4
      (any_drop_split _ _ 29 4 c_0_0_0_2_15x5
      (any_drop_split _ _ 33 7 c_0_0_0_2_15x6
      (any_drop_split _ _ 40 8 c_0_0_0_2_15x7
      (any_drop_split _ _ 48 7 c_0_0_0_2_15x8
      (any_drop_split _ _ 55 8 c_0_0_0_2_15x9
      (any_drop_split _ _ 63 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 15] 63 5 n_0_0_0_2_15_63)
      (any_drop_split _ _ 64 5 c_0_0_0_2_15x11
      (c_0_0_0_2_15x12)))))))))))))

theorem c_0_0_0_2_17x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 8).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 12).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 20).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 27).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 33).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 39).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 48).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 50).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_17x10 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17])).drop 58).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_17 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 17]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 17] 5
    (any_drop_split _ _ 0 8 c_0_0_0_2_17x0
      (any_drop_split _ _ 8 4 c_0_0_0_2_17x1
      (any_drop_split _ _ 12 8 c_0_0_0_2_17x2
      (any_drop_split _ _ 20 7 c_0_0_0_2_17x3
      (any_drop_split _ _ 27 6 c_0_0_0_2_17x4
      (any_drop_split _ _ 33 6 c_0_0_0_2_17x5
      (any_drop_split _ _ 39 9 c_0_0_0_2_17x6
      (any_drop_split _ _ 48 1 c_0_0_0_2_17x7
      (any_drop_split _ _ 49 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 17] 49 5 n_0_0_0_2_17_49)
      (any_drop_split _ _ 50 8 c_0_0_0_2_17x9
      (c_0_0_0_2_17x10)))))))))))

theorem c_0_0_0_2_4x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 4).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 8).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 14).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 19).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 25).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 28).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 36).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_4x8 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4])).drop 42).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_4 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 4]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 4] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_4x0
      (any_drop_split _ _ 4 4 c_0_0_0_2_4x1
      (any_drop_split _ _ 8 6 c_0_0_0_2_4x2
      (any_drop_split _ _ 14 5 c_0_0_0_2_4x3
      (any_drop_split _ _ 19 6 c_0_0_0_2_4x4
      (any_drop_split _ _ 25 3 c_0_0_0_2_4x5
      (any_drop_split _ _ 28 8 c_0_0_0_2_4x6
      (any_drop_split _ _ 36 6 c_0_0_0_2_4x7
      (c_0_0_0_2_4x8)))))))))

theorem c_0_0_0_2_7x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 4).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 8).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 10).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 14).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 21).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 30).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 36).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 40).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 43).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 46).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 49).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 54).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 58).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 62).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 65).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 67).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 71).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 77).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 81).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x20 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 84).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 87).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_7x22 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7])).drop 89).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_7 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 7]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 7] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_7x0
      (any_drop_split _ _ 4 4 c_0_0_0_2_7x1
      (any_drop_split _ _ 8 2 c_0_0_0_2_7x2
      (any_drop_split _ _ 10 4 c_0_0_0_2_7x3
      (any_drop_split _ _ 14 7 c_0_0_0_2_7x4
      (any_drop_split _ _ 21 9 c_0_0_0_2_7x5
      (any_drop_split _ _ 30 6 c_0_0_0_2_7x6
      (any_drop_split _ _ 36 4 c_0_0_0_2_7x7
      (any_drop_split _ _ 40 3 c_0_0_0_2_7x8
      (any_drop_split _ _ 43 3 c_0_0_0_2_7x9
      (any_drop_split _ _ 46 3 c_0_0_0_2_7x10
      (any_drop_split _ _ 49 5 c_0_0_0_2_7x11
      (any_drop_split _ _ 54 4 c_0_0_0_2_7x12
      (any_drop_split _ _ 58 4 c_0_0_0_2_7x13
      (any_drop_split _ _ 62 3 c_0_0_0_2_7x14
      (any_drop_split _ _ 65 2 c_0_0_0_2_7x15
      (any_drop_split _ _ 67 4 c_0_0_0_2_7x16
      (any_drop_split _ _ 71 6 c_0_0_0_2_7x17
      (any_drop_split _ _ 77 4 c_0_0_0_2_7x18
      (any_drop_split _ _ 81 3 c_0_0_0_2_7x19
      (any_drop_split _ _ 84 3 c_0_0_0_2_7x20
      (any_drop_split _ _ 87 2 c_0_0_0_2_7x21
      (c_0_0_0_2_7x22)))))))))))))))))))))))

theorem c_0_0_0_3_12x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12])).drop 0).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_12x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12])).drop 7).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_12x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12])).drop 16).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_12x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12])).drop 22).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_12x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12])).drop 29).take 10).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_12x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12])).drop 39).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_12x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12])).drop 47).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_12x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12])).drop 56).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_12 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 12]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 12] 5
    (any_drop_split _ _ 0 7 c_0_0_0_3_12x0
      (any_drop_split _ _ 7 9 c_0_0_0_3_12x1
      (any_drop_split _ _ 16 6 c_0_0_0_3_12x2
      (any_drop_split _ _ 22 7 c_0_0_0_3_12x3
      (any_drop_split _ _ 29 10 c_0_0_0_3_12x4
      (any_drop_split _ _ 39 8 c_0_0_0_3_12x5
      (any_drop_split _ _ 47 9 c_0_0_0_3_12x6
      (c_0_0_0_3_12x7))))))))

theorem c_0_0_0_3_5x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 0).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 5).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 9).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 13).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 17).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 22).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 26).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 30).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 35).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 36).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 41).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 45).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 49).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 53).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 56).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 62).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 63).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_5x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 67).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_3_5 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5])).drop 70).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_5 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 5]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 5] 5
    (any_drop_split _ _ 0 5 c_0_0_0_3_5x0
      (any_drop_split _ _ 5 4 c_0_0_0_3_5x1
      (any_drop_split _ _ 9 4 c_0_0_0_3_5x2
      (any_drop_split _ _ 13 4 c_0_0_0_3_5x3
      (any_drop_split _ _ 17 5 c_0_0_0_3_5x4
      (any_drop_split _ _ 22 4 c_0_0_0_3_5x5
      (any_drop_split _ _ 26 4 c_0_0_0_3_5x6
      (any_drop_split _ _ 30 5 c_0_0_0_3_5x7
      (any_drop_split _ _ 35 1 c_0_0_0_3_5x8
      (any_drop_split _ _ 36 5 c_0_0_0_3_5x9
      (any_drop_split _ _ 41 4 c_0_0_0_3_5x10
      (any_drop_split _ _ 45 4 c_0_0_0_3_5x11
      (any_drop_split _ _ 49 4 c_0_0_0_3_5x12
      (any_drop_split _ _ 53 3 c_0_0_0_3_5x13
      (any_drop_split _ _ 56 6 c_0_0_0_3_5x14
      (any_drop_split _ _ 62 1 c_0_0_0_3_5x15
      (any_drop_split _ _ 63 4 c_0_0_0_3_5x16
      (any_drop_split _ _ 67 2 c_0_0_0_3_5x17
      (any_drop_split _ _ 69 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 5] 69 5 n_0_0_0_3_5_69)
      (t_0_0_0_3_5))))))))))))))))))))

theorem c_0_0_0_3_9x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 8).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 12).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 17).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 24).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 28).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 33).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 40).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 47).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 53).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_9x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 60).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_3_9 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9])).drop 67).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_9 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 9]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 9] 5
    (any_drop_split _ _ 0 8 c_0_0_0_3_9x0
      (any_drop_split _ _ 8 4 c_0_0_0_3_9x1
      (any_drop_split _ _ 12 5 c_0_0_0_3_9x2
      (any_drop_split _ _ 17 7 c_0_0_0_3_9x3
      (any_drop_split _ _ 24 4 c_0_0_0_3_9x4
      (any_drop_split _ _ 28 5 c_0_0_0_3_9x5
      (any_drop_split _ _ 33 7 c_0_0_0_3_9x6
      (any_drop_split _ _ 40 7 c_0_0_0_3_9x7
      (any_drop_split _ _ 47 6 c_0_0_0_3_9x8
      (any_drop_split _ _ 53 7 c_0_0_0_3_9x9
      (any_drop_split _ _ 60 6 c_0_0_0_3_9x10
      (any_drop_split _ _ 66 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 9] 66 5 n_0_0_0_3_9_66)
      (t_0_0_0_3_9)))))))))))))

theorem c_0_0_0_4_0x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 0).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 1).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 2).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 5).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 9).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 12).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 16).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 18).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 21).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 25).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 27).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_0x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0])).drop 31).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_0 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_4_0x0
      (any_drop_split _ _ 1 1 c_0_0_0_4_0x1
      (any_drop_split _ _ 2 3 c_0_0_0_4_0x2
      (any_drop_split _ _ 5 4 c_0_0_0_4_0x3
      (any_drop_split _ _ 9 3 c_0_0_0_4_0x4
      (any_drop_split _ _ 12 4 c_0_0_0_4_0x5
      (any_drop_split _ _ 16 2 c_0_0_0_4_0x6
      (any_drop_split _ _ 18 3 c_0_0_0_4_0x7
      (any_drop_split _ _ 21 4 c_0_0_0_4_0x8
      (any_drop_split _ _ 25 2 c_0_0_0_4_0x9
      (any_drop_split _ _ 27 3 c_0_0_0_4_0x10
      (any_drop_split _ _ 30 1 (heavy_step (specP 2 5) [0, 0, 0, 4, 0] 30 5 n_0_0_0_4_0_30)
      (c_0_0_0_4_0x12)))))))))))))

theorem c_0_0_0_4_7x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 2).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 6).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 10).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 15).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 18).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 24).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 27).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 30).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 34).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 38).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_7x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7])).drop 41).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_7 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 7]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 7] 5
    (any_drop_split _ _ 0 2 c_0_0_0_4_7x0
      (any_drop_split _ _ 2 4 c_0_0_0_4_7x1
      (any_drop_split _ _ 6 4 c_0_0_0_4_7x2
      (any_drop_split _ _ 10 5 c_0_0_0_4_7x3
      (any_drop_split _ _ 15 3 c_0_0_0_4_7x4
      (any_drop_split _ _ 18 6 c_0_0_0_4_7x5
      (any_drop_split _ _ 24 3 c_0_0_0_4_7x6
      (any_drop_split _ _ 27 2 c_0_0_0_4_7x7
      (any_drop_split _ _ 29 1 (heavy_step (specP 2 5) [0, 0, 0, 4, 7] 29 5 n_0_0_0_4_7_29)
      (any_drop_split _ _ 30 4 c_0_0_0_4_7x9
      (any_drop_split _ _ 34 4 c_0_0_0_4_7x10
      (any_drop_split _ _ 38 3 c_0_0_0_4_7x11
      (c_0_0_0_4_7x12)))))))))))))

end Zeros2

end PlaneGram

end Conway99
