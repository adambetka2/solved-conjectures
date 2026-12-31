module

public import Conway99.PlaneSearch.Zeros1B

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem c_0_0_1_18_52_22x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 22])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_22x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 22])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_22x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 22])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_22x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 22])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_22x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 22])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_22x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 22])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_22x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 22])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_1_18_52_22 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 22]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 18, 52, 22] 4
    (any_drop_split _ _ 0 1 c_0_0_1_18_52_22x0
      (any_drop_split _ _ 1 1 c_0_0_1_18_52_22x1
      (any_drop_split _ _ 2 1 c_0_0_1_18_52_22x2
      (any_drop_split _ _ 3 1 c_0_0_1_18_52_22x3
      (any_drop_split _ _ 4 1 c_0_0_1_18_52_22x4
      (any_drop_split _ _ 5 1 c_0_0_1_18_52_22x5
      (c_0_0_1_18_52_22x6)))))))

theorem c_0_0_1_18_52_24x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 24])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_24x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 24])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_24x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 24])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_24x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 24])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_24x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 24])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_24x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 24])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_24x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 24])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_1_18_52_24 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 18, 52, 24] 4
    (any_drop_split _ _ 0 1 c_0_0_1_18_52_24x0
      (any_drop_split _ _ 1 1 c_0_0_1_18_52_24x1
      (any_drop_split _ _ 2 1 c_0_0_1_18_52_24x2
      (any_drop_split _ _ 3 1 c_0_0_1_18_52_24x3
      (any_drop_split _ _ 4 1 c_0_0_1_18_52_24x4
      (any_drop_split _ _ 5 1 c_0_0_1_18_52_24x5
      (c_0_0_1_18_52_24x6)))))))

theorem c_0_0_1_18_52_7x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 7])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_7x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 7])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_7x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 7])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_7x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 7])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_7x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 7])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_7x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 7])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_7x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 7])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_1_18_52_7 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 18, 52, 7] 4
    (any_drop_split _ _ 0 1 c_0_0_1_18_52_7x0
      (any_drop_split _ _ 1 1 c_0_0_1_18_52_7x1
      (any_drop_split _ _ 2 1 c_0_0_1_18_52_7x2
      (any_drop_split _ _ 3 1 c_0_0_1_18_52_7x3
      (any_drop_split _ _ 4 1 c_0_0_1_18_52_7x4
      (any_drop_split _ _ 5 1 c_0_0_1_18_52_7x5
      (c_0_0_1_18_52_7x6)))))))

theorem c_0_0_1_18_52_9x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 9])).drop 0).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_9x1 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 9])).drop 1).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_9x2 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 9])).drop 2).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_9x3 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 9])).drop 3).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_9x4 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 9])).drop 4).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_9x5 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 9])).drop 5).take 1).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_1_18_52_9x6 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 9])).drop 6).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_1_18_52_9 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 1, 18, 52, 9]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 18, 52, 9] 4
    (any_drop_split _ _ 0 1 c_0_0_1_18_52_9x0
      (any_drop_split _ _ 1 1 c_0_0_1_18_52_9x1
      (any_drop_split _ _ 2 1 c_0_0_1_18_52_9x2
      (any_drop_split _ _ 3 1 c_0_0_1_18_52_9x3
      (any_drop_split _ _ 4 1 c_0_0_1_18_52_9x4
      (any_drop_split _ _ 5 1 c_0_0_1_18_52_9x5
      (c_0_0_1_18_52_9x6)))))))

theorem c_0_0_3_2_41_0x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 2, 41, 0])).drop 0).take 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_3_2_41_0x1 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 3, 2, 41, 0])).drop 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_3_2_41_0 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 3, 2, 41, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 2, 41, 0] 4
    (any_drop_split _ _ 0 5 c_0_0_3_2_41_0x0
      (c_0_0_3_2_41_0x1))

theorem c_0_0_0_4_16x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 4, 16])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_16x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 4, 16])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_16 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 4, 16]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 4, 16] 5
    (any_drop_split _ _ 0 8 c_0_0_0_4_16x0
      (c_0_0_0_4_16x1))

theorem c_0_0_0_4_8x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 4, 8])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 4, 8])).drop 7).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 4, 8])).drop 15).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_8 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 4, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 4, 8] 5
    (any_drop_split _ _ 0 7 c_0_0_0_4_8x0
      (any_drop_split _ _ 7 8 c_0_0_0_4_8x1
      (c_0_0_0_4_8x2)))

theorem c_0_0_1_14_39x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 39])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_14_39x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 39])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_14_39 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 39]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 14, 39] 5
    (any_drop_split _ _ 0 4 c_0_0_1_14_39x0
      (c_0_0_1_14_39x1))

theorem c_0_0_1_14_41x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_14_41x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_14_41x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41])).drop 6).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_14_41x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41])).drop 8).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_14_41x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41])).drop 10).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_14_41x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41])).drop 12).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_14_41x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41])).drop 14).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_14_41x7 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41])).drop 16).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_14_41 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 14, 41]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 14, 41] 5
    (any_drop_split _ _ 0 4 c_0_0_1_14_41x0
      (any_drop_split _ _ 4 2 c_0_0_1_14_41x1
      (any_drop_split _ _ 6 2 c_0_0_1_14_41x2
      (any_drop_split _ _ 8 2 c_0_0_1_14_41x3
      (any_drop_split _ _ 10 2 c_0_0_1_14_41x4
      (any_drop_split _ _ 12 2 c_0_0_1_14_41x5
      (any_drop_split _ _ 14 2 c_0_0_1_14_41x6
      (c_0_0_1_14_41x7))))))))

theorem c_0_0_1_18_52x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 18, 52])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_18_52x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 18, 52])).drop 8).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_18_52x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 18, 52])).drop 10).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_18_52x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 18, 52])).drop 18).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_18_52x7 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 18, 52])).drop 23).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_18_52x9 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 18, 52])).drop 25).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_18_52 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 18, 52]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 18, 52] 5
    (any_drop_split _ _ 0 7 c_0_0_1_18_52x0
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 1, 18, 52] 7 5 n_0_0_1_18_52_7)
      (any_drop_split _ _ 8 1 c_0_0_1_18_52x2
      (any_drop_split _ _ 9 1 (heavy_step (specP 1 4) [0, 0, 1, 18, 52] 9 5 n_0_0_1_18_52_9)
      (any_drop_split _ _ 10 8 c_0_0_1_18_52x4
      (any_drop_split _ _ 18 4 c_0_0_1_18_52x5
      (any_drop_split _ _ 22 1 (heavy_step (specP 1 4) [0, 0, 1, 18, 52] 22 5 n_0_0_1_18_52_22)
      (any_drop_split _ _ 23 1 c_0_0_1_18_52x7
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 1, 18, 52] 24 5 n_0_0_1_18_52_24)
      (c_0_0_1_18_52x9))))))))))

theorem c_0_0_1_1_23x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 23])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_1_23x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 23])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_1_23 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 23]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 1, 23] 5
    (any_drop_split _ _ 0 5 c_0_0_1_1_23x0
      (c_0_0_1_1_23x1))

theorem c_0_0_1_1_33x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 33])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_1_33x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 33])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_1_33 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 33]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 1, 33] 5
    (any_drop_split _ _ 0 3 c_0_0_1_1_33x0
      (c_0_0_1_1_33x1))

theorem c_0_0_1_1_70x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 70])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_1_70x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 70])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_1_70 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 70]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 1, 70] 5
    (any_drop_split _ _ 0 8 c_0_0_1_1_70x0
      (c_0_0_1_1_70x1))

theorem c_0_0_1_1_8x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 8])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_1_8x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 8])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_1_8 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 1, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 1, 8] 5
    (any_drop_split _ _ 0 7 c_0_0_1_1_8x0
      (c_0_0_1_1_8x1))

theorem c_0_0_1_2_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 0])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_2_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 0])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_2_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 2, 0] 5
    (any_drop_split _ _ 0 4 c_0_0_1_2_0x0
      (c_0_0_1_2_0x1))

theorem c_0_0_1_2_14x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 14])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_2_14x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 14])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_2_14 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 14]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 2, 14] 5
    (any_drop_split _ _ 0 8 c_0_0_1_2_14x0
      (c_0_0_1_2_14x1))

theorem c_0_0_1_2_2x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 2])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_2_2x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 2])).drop 1).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_2_2x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 2])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_2_2 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 2, 2] 5
    (any_drop_split _ _ 0 1 c_0_0_1_2_2x0
      (any_drop_split _ _ 1 2 c_0_0_1_2_2x1
      (c_0_0_1_2_2x2)))

theorem c_0_0_1_2_40x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 40])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_2_40 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 40]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 2, 40] 5
    (c_0_0_1_2_40x0)

theorem c_0_0_1_2_54x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 54])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_2_54x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 54])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_2_54 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 54]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 2, 54] 5
    (any_drop_split _ _ 0 3 c_0_0_1_2_54x0
      (c_0_0_1_2_54x1))

theorem c_0_0_1_2_56x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 56])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_2_56x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 56])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_2_56 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 2, 56]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 2, 56] 5
    (any_drop_split _ _ 0 4 c_0_0_1_2_56x0
      (c_0_0_1_2_56x1))

theorem c_0_0_1_8_11x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 11])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_8_11 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 11]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 8, 11] 5
    (c_0_0_1_8_11x0)

theorem c_0_0_1_8_14x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 14])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_8_14 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 14]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 8, 14] 5
    (c_0_0_1_8_14x0)

theorem c_0_0_1_8_15x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 15])).drop 0).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_15x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 15])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_8_15 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 8, 15] 5
    (any_drop_split _ _ 0 9 c_0_0_1_8_15x0
      (c_0_0_1_8_15x1))

theorem c_0_0_1_8_20x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 20])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_20x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 20])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_8_20 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 20]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 8, 20] 5
    (any_drop_split _ _ 0 7 c_0_0_1_8_20x0
      (c_0_0_1_8_20x1))

theorem c_0_0_1_8_25x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 25])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_25x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 25])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_8_25 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 25]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 8, 25] 5
    (any_drop_split _ _ 0 5 c_0_0_1_8_25x0
      (c_0_0_1_8_25x1))

theorem c_0_0_1_8_30x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 30])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_30x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 30])).drop 4).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_30x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 30])).drop 7).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_30x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 30])).drop 11).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_30x4 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 30])).drop 20).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_8_30 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 30]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 8, 30] 5
    (any_drop_split _ _ 0 4 c_0_0_1_8_30x0
      (any_drop_split _ _ 4 3 c_0_0_1_8_30x1
      (any_drop_split _ _ 7 4 c_0_0_1_8_30x2
      (any_drop_split _ _ 11 9 c_0_0_1_8_30x3
      (c_0_0_1_8_30x4)))))

theorem c_0_0_1_8_51x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 51])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_51x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 51])).drop 6).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_8_51x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 51])).drop 14).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_8_51 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 8, 51]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 8, 51] 5
    (any_drop_split _ _ 0 6 c_0_0_1_8_51x0
      (any_drop_split _ _ 6 8 c_0_0_1_8_51x1
      (c_0_0_1_8_51x2)))

theorem c_0_0_2_13_20x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 13, 20])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_13_20x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 13, 20])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_13_20 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 13, 20]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 13, 20] 5
    (any_drop_split _ _ 0 4 c_0_0_2_13_20x0
      (c_0_0_2_13_20x1))

theorem c_0_0_2_13_52x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 13, 52])).drop 0).take 16).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_13_52x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 13, 52])).drop 16).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_13_52 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 13, 52]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 13, 52] 5
    (any_drop_split _ _ 0 16 c_0_0_2_13_52x0
      (c_0_0_2_13_52x1))

theorem c_0_0_2_17_24x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 17, 24])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_17_24x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 17, 24])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_17_24 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 17, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 17, 24] 5
    (any_drop_split _ _ 0 4 c_0_0_2_17_24x0
      (c_0_0_2_17_24x1))

theorem c_0_0_2_17_49x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 17, 49])).drop 0).take 16).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_17_49x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 17, 49])).drop 16).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_17_49 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 17, 49]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 17, 49] 5
    (any_drop_split _ _ 0 16 c_0_0_2_17_49x0
      (c_0_0_2_17_49x1))

theorem c_0_0_3_2_41x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 41])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_2_41x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 41])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_2_41x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 41])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_2_41x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 41])).drop 5).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_2_41x5 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 41])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_2_41 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 41]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 2, 41] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 3, 2, 41] 0 5 n_0_0_3_2_41_0)
      (any_drop_split _ _ 1 1 c_0_0_3_2_41x1
      (any_drop_split _ _ 2 2 c_0_0_3_2_41x2
      (any_drop_split _ _ 4 1 c_0_0_3_2_41x3
      (any_drop_split _ _ 5 1 c_0_0_3_2_41x4
      (c_0_0_3_2_41x5))))))

theorem c_0_0_3_2_69x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 69])).drop 0).take 18).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_3_2_69x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 69])).drop 18).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_3_2_69 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 3, 2, 69]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 2, 69] 5
    (any_drop_split _ _ 0 18 c_0_0_3_2_69x0
      (c_0_0_3_2_69x1))

theorem c_0_0_4_4_18x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 18])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_4_18x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 18])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_4_18 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 4, 18] 5
    (any_drop_split _ _ 0 2 c_0_0_4_4_18x0
      (c_0_0_4_4_18x1))

theorem c_0_0_4_4_28x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 28])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_4_28x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 28])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_4_28 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 28]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 4, 28] 5
    (any_drop_split _ _ 0 3 c_0_0_4_4_28x0
      (c_0_0_4_4_28x1))

theorem c_0_0_4_4_38x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 38])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_4_38x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 38])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_4_38 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 38]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 4, 38] 5
    (any_drop_split _ _ 0 4 c_0_0_4_4_38x0
      (c_0_0_4_4_38x1))

theorem c_0_0_4_4_8x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 8])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_4_8x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 8])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_4_8 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 4, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 4, 8] 5
    (any_drop_split _ _ 0 2 c_0_0_4_4_8x0
      (c_0_0_4_4_8x1))

theorem c_0_0_4_5_24x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 24])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_5_24x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 24])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_5_24 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 24]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 5, 24] 5
    (any_drop_split _ _ 0 3 c_0_0_4_5_24x0
      (c_0_0_4_5_24x1))

theorem c_0_0_4_5_38x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_5_38x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38])).drop 2).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_5_38x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38])).drop 6).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_5_38x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38])).drop 7).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_5_38x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38])).drop 11).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_5_38x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38])).drop 12).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_5_38x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38])).drop 16).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_5_38x7 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38])).drop 17).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_5_38 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 5, 38]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 5, 38] 5
    (any_drop_split _ _ 0 2 c_0_0_4_5_38x0
      (any_drop_split _ _ 2 4 c_0_0_4_5_38x1
      (any_drop_split _ _ 6 1 c_0_0_4_5_38x2
      (any_drop_split _ _ 7 4 c_0_0_4_5_38x3
      (any_drop_split _ _ 11 1 c_0_0_4_5_38x4
      (any_drop_split _ _ 12 4 c_0_0_4_5_38x5
      (any_drop_split _ _ 16 1 c_0_0_4_5_38x6
      (c_0_0_4_5_38x7))))))))

theorem c_0_0_0_4x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 4])).drop 0).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_4x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 4])).drop 2).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_4x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 4])).drop 6).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_4x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 4])).drop 9).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_4x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 4])).drop 15).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_4x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 4])).drop 17).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_4x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 4])).drop 22).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_4x9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 4])).drop 26).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_4 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 4] 6
    (any_drop_split _ _ 0 2 c_0_0_0_4x0
      (any_drop_split _ _ 2 4 c_0_0_0_4x1
      (any_drop_split _ _ 6 2 c_0_0_0_4x2
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 0, 4] 8 6 n_0_0_0_4_8)
      (any_drop_split _ _ 9 6 c_0_0_0_4x4
      (any_drop_split _ _ 15 1 c_0_0_0_4x5
      (any_drop_split _ _ 16 1 (heavy_step (specP 1 4) [0, 0, 0, 4] 16 6 n_0_0_0_4_16)
      (any_drop_split _ _ 17 5 c_0_0_0_4x7
      (any_drop_split _ _ 22 4 c_0_0_0_4x8
      (c_0_0_0_4x9))))))))))

theorem c_0_0_1_1x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 0).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 9).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 24).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 34).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 43).take 17).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 60).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 71).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 73).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 74).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_1x13 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 1])).drop 88).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_1 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 1] 6
    (any_drop_split _ _ 0 8 c_0_0_1_1x0
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 1, 1] 8 6 n_0_0_1_1_8)
      (any_drop_split _ _ 9 14 c_0_0_1_1x2
      (any_drop_split _ _ 23 1 (heavy_step (specP 1 4) [0, 0, 1, 1] 23 6 n_0_0_1_1_23)
      (any_drop_split _ _ 24 9 c_0_0_1_1x4
      (any_drop_split _ _ 33 1 (heavy_step (specP 1 4) [0, 0, 1, 1] 33 6 n_0_0_1_1_33)
      (any_drop_split _ _ 34 9 c_0_0_1_1x6
      (any_drop_split _ _ 43 17 c_0_0_1_1x7
      (any_drop_split _ _ 60 10 c_0_0_1_1x8
      (any_drop_split _ _ 70 1 (heavy_step (specP 1 4) [0, 0, 1, 1] 70 6 n_0_0_1_1_70)
      (any_drop_split _ _ 71 2 c_0_0_1_1x10
      (any_drop_split _ _ 73 1 c_0_0_1_1x11
      (any_drop_split _ _ 74 14 c_0_0_1_1x12
      (c_0_0_1_1x13))))))))))))))

theorem c_0_0_1_14x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 6).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 7).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 10).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 13).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 18).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 24).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 32).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 36).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_14x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 40).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_1_14 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 14])).drop 42).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_14 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 14]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 14] 6
    (any_drop_split _ _ 0 6 c_0_0_1_14x0
      (any_drop_split _ _ 6 1 c_0_0_1_14x1
      (any_drop_split _ _ 7 3 c_0_0_1_14x2
      (any_drop_split _ _ 10 3 c_0_0_1_14x3
      (any_drop_split _ _ 13 5 c_0_0_1_14x4
      (any_drop_split _ _ 18 6 c_0_0_1_14x5
      (any_drop_split _ _ 24 8 c_0_0_1_14x6
      (any_drop_split _ _ 32 4 c_0_0_1_14x7
      (any_drop_split _ _ 36 3 c_0_0_1_14x8
      (any_drop_split _ _ 39 1 (heavy_step (specP 1 4) [0, 0, 1, 14] 39 6 n_0_0_1_14_39)
      (any_drop_split _ _ 40 1 c_0_0_1_14x10
      (any_drop_split _ _ 41 1 (heavy_step (specP 1 4) [0, 0, 1, 14] 41 6 n_0_0_1_14_41)
      (t_0_0_1_14)))))))))))))

theorem c_0_0_1_18x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 18])).drop 0).take 20).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_18x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 18])).drop 20).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_18x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 18])).drop 22).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_18x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 18])).drop 29).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_18x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 18])).drop 44).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_1_18 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 18])).drop 53).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_18 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 18] 6
    (any_drop_split _ _ 0 20 c_0_0_1_18x0
      (any_drop_split _ _ 20 2 c_0_0_1_18x1
      (any_drop_split _ _ 22 7 c_0_0_1_18x2
      (any_drop_split _ _ 29 15 c_0_0_1_18x3
      (any_drop_split _ _ 44 8 c_0_0_1_18x4
      (any_drop_split _ _ 52 1 (heavy_step (specP 1 4) [0, 0, 1, 18] 52 6 n_0_0_1_18_52)
      (t_0_0_1_18)))))))

theorem c_0_0_1_2x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 1).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 3).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 10).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 13).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 15).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 21).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 29).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 37).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 41).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 46).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 55).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 57).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 60).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 62).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 64).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 68).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 76).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_2x23 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 2])).drop 87).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_2 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 1, 2] 0 6 n_0_0_1_2_0)
      (any_drop_split _ _ 1 1 c_0_0_1_2x1
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 1, 2] 2 6 n_0_0_1_2_2)
      (any_drop_split _ _ 3 7 c_0_0_1_2x3
      (any_drop_split _ _ 10 3 c_0_0_1_2x4
      (any_drop_split _ _ 13 1 c_0_0_1_2x5
      (any_drop_split _ _ 14 1 (heavy_step (specP 1 4) [0, 0, 1, 2] 14 6 n_0_0_1_2_14)
      (any_drop_split _ _ 15 6 c_0_0_1_2x7
      (any_drop_split _ _ 21 8 c_0_0_1_2x8
      (any_drop_split _ _ 29 8 c_0_0_1_2x9
      (any_drop_split _ _ 37 3 c_0_0_1_2x10
      (any_drop_split _ _ 40 1 (heavy_step (specP 1 4) [0, 0, 1, 2] 40 6 n_0_0_1_2_40)
      (any_drop_split _ _ 41 5 c_0_0_1_2x12
      (any_drop_split _ _ 46 8 c_0_0_1_2x13
      (any_drop_split _ _ 54 1 (heavy_step (specP 1 4) [0, 0, 1, 2] 54 6 n_0_0_1_2_54)
      (any_drop_split _ _ 55 1 c_0_0_1_2x15
      (any_drop_split _ _ 56 1 (heavy_step (specP 1 4) [0, 0, 1, 2] 56 6 n_0_0_1_2_56)
      (any_drop_split _ _ 57 3 c_0_0_1_2x17
      (any_drop_split _ _ 60 2 c_0_0_1_2x18
      (any_drop_split _ _ 62 2 c_0_0_1_2x19
      (any_drop_split _ _ 64 4 c_0_0_1_2x20
      (any_drop_split _ _ 68 8 c_0_0_1_2x21
      (any_drop_split _ _ 76 11 c_0_0_1_2x22
      (c_0_0_1_2x23))))))))))))))))))))))))

theorem c_0_0_1_8x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 0).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 9).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 12).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 16).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 18).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 19).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 21).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 26).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 27).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 28).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 31).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 41).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 42).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 43).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 45).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 46).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x22 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 48).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x24 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 52).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x25 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 54).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x26 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 57).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_8x27 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 8])).drop 62).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_8 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 8] 6
    (any_drop_split _ _ 0 9 c_0_0_1_8x0
      (any_drop_split _ _ 9 2 c_0_0_1_8x1
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 1, 8] 11 6 n_0_0_1_8_11)
      (any_drop_split _ _ 12 2 c_0_0_1_8x3
      (any_drop_split _ _ 14 1 (heavy_step (specP 1 4) [0, 0, 1, 8] 14 6 n_0_0_1_8_14)
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 1, 8] 15 6 n_0_0_1_8_15)
      (any_drop_split _ _ 16 2 c_0_0_1_8x6
      (any_drop_split _ _ 18 1 c_0_0_1_8x7
      (any_drop_split _ _ 19 1 c_0_0_1_8x8
      (any_drop_split _ _ 20 1 (heavy_step (specP 1 4) [0, 0, 1, 8] 20 6 n_0_0_1_8_20)
      (any_drop_split _ _ 21 4 c_0_0_1_8x10
      (any_drop_split _ _ 25 1 (heavy_step (specP 1 4) [0, 0, 1, 8] 25 6 n_0_0_1_8_25)
      (any_drop_split _ _ 26 1 c_0_0_1_8x12
      (any_drop_split _ _ 27 1 c_0_0_1_8x13
      (any_drop_split _ _ 28 2 c_0_0_1_8x14
      (any_drop_split _ _ 30 1 (heavy_step (specP 1 4) [0, 0, 1, 8] 30 6 n_0_0_1_8_30)
      (any_drop_split _ _ 31 10 c_0_0_1_8x16
      (any_drop_split _ _ 41 1 c_0_0_1_8x17
      (any_drop_split _ _ 42 1 c_0_0_1_8x18
      (any_drop_split _ _ 43 2 c_0_0_1_8x19
      (any_drop_split _ _ 45 1 c_0_0_1_8x20
      (any_drop_split _ _ 46 2 c_0_0_1_8x21
      (any_drop_split _ _ 48 3 c_0_0_1_8x22
      (any_drop_split _ _ 51 1 (heavy_step (specP 1 4) [0, 0, 1, 8] 51 6 n_0_0_1_8_51)
      (any_drop_split _ _ 52 2 c_0_0_1_8x24
      (any_drop_split _ _ 54 3 c_0_0_1_8x25
      (any_drop_split _ _ 57 5 c_0_0_1_8x26
      (c_0_0_1_8x27))))))))))))))))))))))))))))

theorem c_0_0_2_13x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 0).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_13x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 10).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_13x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 15).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_13x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 21).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_13x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 30).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_13x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 33).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_13x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 41).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_13x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 49).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_13x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 13])).drop 53).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_13 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 13]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 13] 6
    (any_drop_split _ _ 0 10 c_0_0_2_13x0
      (any_drop_split _ _ 10 5 c_0_0_2_13x1
      (any_drop_split _ _ 15 5 c_0_0_2_13x2
      (any_drop_split _ _ 20 1 (heavy_step (specP 1 4) [0, 0, 2, 13] 20 6 n_0_0_2_13_20)
      (any_drop_split _ _ 21 9 c_0_0_2_13x4
      (any_drop_split _ _ 30 3 c_0_0_2_13x5
      (any_drop_split _ _ 33 8 c_0_0_2_13x6
      (any_drop_split _ _ 41 8 c_0_0_2_13x7
      (any_drop_split _ _ 49 3 c_0_0_2_13x8
      (any_drop_split _ _ 52 1 (heavy_step (specP 1 4) [0, 0, 2, 13] 52 6 n_0_0_2_13_52)
      (c_0_0_2_13x10)))))))))))

theorem c_0_0_2_17x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 0).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_17x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 8).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_17x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 11).take 12).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_17x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 23).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_17x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 25).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_17x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 38).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_17x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 42).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_17x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 50).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_17x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 17])).drop 59).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_17 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 17]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 17] 6
    (any_drop_split _ _ 0 8 c_0_0_2_17x0
      (any_drop_split _ _ 8 3 c_0_0_2_17x1
      (any_drop_split _ _ 11 12 c_0_0_2_17x2
      (any_drop_split _ _ 23 1 c_0_0_2_17x3
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 2, 17] 24 6 n_0_0_2_17_24)
      (any_drop_split _ _ 25 13 c_0_0_2_17x5
      (any_drop_split _ _ 38 4 c_0_0_2_17x6
      (any_drop_split _ _ 42 7 c_0_0_2_17x7
      (any_drop_split _ _ 49 1 (heavy_step (specP 1 4) [0, 0, 2, 17] 49 6 n_0_0_2_17_49)
      (any_drop_split _ _ 50 9 c_0_0_2_17x9
      (c_0_0_2_17x10)))))))))))

theorem c_0_0_3_2x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 2])).drop 0).take 18).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_2x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 2])).drop 18).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_2x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 2])).drop 27).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_2x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 2])).drop 33).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_2x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 2])).drop 42).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_2x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 2])).drop 56).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_3_2x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 2])).drop 67).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_3_2 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 3, 2])).drop 70).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_3_2 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 3, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3, 2] 6
    (any_drop_split _ _ 0 18 c_0_0_3_2x0
      (any_drop_split _ _ 18 9 c_0_0_3_2x1
      (any_drop_split _ _ 27 6 c_0_0_3_2x2
      (any_drop_split _ _ 33 8 c_0_0_3_2x3
      (any_drop_split _ _ 41 1 (heavy_step (specP 1 4) [0, 0, 3, 2] 41 6 n_0_0_3_2_41)
      (any_drop_split _ _ 42 14 c_0_0_3_2x5
      (any_drop_split _ _ 56 11 c_0_0_3_2x6
      (any_drop_split _ _ 67 2 c_0_0_3_2x7
      (any_drop_split _ _ 69 1 (heavy_step (specP 1 4) [0, 0, 3, 2] 69 6 n_0_0_3_2_69)
      (t_0_0_3_2))))))))))

theorem c_0_0_4_4x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 4])).drop 0).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_4x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 4])).drop 9).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_4x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 4])).drop 19).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_4x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 4])).drop 23).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_4x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 4])).drop 29).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_4x9 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 4])).drop 39).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_4 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 4] 6
    (any_drop_split _ _ 0 8 c_0_0_4_4x0
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 4, 4] 8 6 n_0_0_4_4_8)
      (any_drop_split _ _ 9 9 c_0_0_4_4x2
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 4, 4] 18 6 n_0_0_4_4_18)
      (any_drop_split _ _ 19 4 c_0_0_4_4x4
      (any_drop_split _ _ 23 5 c_0_0_4_4x5
      (any_drop_split _ _ 28 1 (heavy_step (specP 1 4) [0, 0, 4, 4] 28 6 n_0_0_4_4_28)
      (any_drop_split _ _ 29 9 c_0_0_4_4x7
      (any_drop_split _ _ 38 1 (heavy_step (specP 1 4) [0, 0, 4, 4] 38 6 n_0_0_4_4_38)
      (c_0_0_4_4x9))))))))))

theorem c_0_0_4_5x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 6).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 10).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 16).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 20).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 25).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 29).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 34).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 35).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_5x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 5])).drop 39).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_5 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 5] 6
    (any_drop_split _ _ 0 6 c_0_0_4_5x0
      (any_drop_split _ _ 6 4 c_0_0_4_5x1
      (any_drop_split _ _ 10 6 c_0_0_4_5x2
      (any_drop_split _ _ 16 4 c_0_0_4_5x3
      (any_drop_split _ _ 20 4 c_0_0_4_5x4
      (any_drop_split _ _ 24 1 (heavy_step (specP 1 4) [0, 0, 4, 5] 24 6 n_0_0_4_5_24)
      (any_drop_split _ _ 25 4 c_0_0_4_5x6
      (any_drop_split _ _ 29 5 c_0_0_4_5x7
      (any_drop_split _ _ 34 1 c_0_0_4_5x8
      (any_drop_split _ _ 35 3 c_0_0_4_5x9
      (any_drop_split _ _ 38 1 (heavy_step (specP 1 4) [0, 0, 4, 5] 38 6 n_0_0_4_5_38)
      (c_0_0_4_5x11))))))))))))

end Zeros1

end PlaneGram

end Conway99
