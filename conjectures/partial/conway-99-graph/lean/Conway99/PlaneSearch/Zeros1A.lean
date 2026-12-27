module

public import Conway99.PlaneSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem c_0_0_2_15_14_0x0 :
    (((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 2, 15, 14, 0])).drop 0).take 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem c_0_0_2_15_14_0x1 :
    ((expand (specP 1 4) 6 (nodeAt (specP 1 4) [0, 0, 2, 15, 14, 0])).drop 5).any (dfsOpt (specP 1 4) 4 7) = false := by
  decide +kernel

theorem n_0_0_2_15_14_0 :
    dfsOpt (specP 1 4) 5 6 (nodeAt (specP 1 4) [0, 0, 2, 15, 14, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 15, 14, 0] 4
    (any_drop_split _ _ 0 5 c_0_0_2_15_14_0x0
      (c_0_0_2_15_14_0x1))

theorem c_0_0_0_18_3x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 18, 3])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_18_3 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 18, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 18, 3] 5
    (c_0_0_0_18_3x0)

theorem c_0_0_0_2_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 1])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 1])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_1x0
      (c_0_0_0_2_1x1))

theorem c_0_0_0_2_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 12])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 12])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 12])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 12])).drop 6).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 12])).drop 11).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 12])).drop 20).take 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_12x6 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 12])).drop 30).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2, 12] 5
    (any_drop_split _ _ 0 2 c_0_0_0_2_12x0
      (any_drop_split _ _ 2 2 c_0_0_0_2_12x1
      (any_drop_split _ _ 4 2 c_0_0_0_2_12x2
      (any_drop_split _ _ 6 5 c_0_0_0_2_12x3
      (any_drop_split _ _ 11 9 c_0_0_0_2_12x4
      (any_drop_split _ _ 20 10 c_0_0_0_2_12x5
      (c_0_0_0_2_12x6)))))))

theorem c_0_0_0_2_21x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 21])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 21])).drop 1).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_21x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 21])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_21 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 21]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2, 21] 5
    (any_drop_split _ _ 0 1 c_0_0_0_2_21x0
      (any_drop_split _ _ 1 3 c_0_0_0_2_21x1
      (c_0_0_0_2_21x2)))

theorem c_0_0_0_2_29x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 29])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_29x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 29])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_29x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 29])).drop 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_29 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 29]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2, 29] 5
    (any_drop_split _ _ 0 1 c_0_0_0_2_29x0
      (any_drop_split _ _ 1 1 c_0_0_0_2_29x1
      (c_0_0_0_2_29x2)))

theorem c_0_0_0_2_41x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 1).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 3).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 6).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 8).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 11).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x7 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 13).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x8 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 16).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x9 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 19).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x10 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 24).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x11 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 30).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x12 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 31).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x13 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 34).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x14 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 37).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_41x15 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41])).drop 45).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_41 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 41]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2, 41] 5
    (any_drop_split _ _ 0 1 c_0_0_0_2_41x0
      (any_drop_split _ _ 1 2 c_0_0_0_2_41x1
      (any_drop_split _ _ 3 1 c_0_0_0_2_41x2
      (any_drop_split _ _ 4 2 c_0_0_0_2_41x3
      (any_drop_split _ _ 6 2 c_0_0_0_2_41x4
      (any_drop_split _ _ 8 3 c_0_0_0_2_41x5
      (any_drop_split _ _ 11 2 c_0_0_0_2_41x6
      (any_drop_split _ _ 13 3 c_0_0_0_2_41x7
      (any_drop_split _ _ 16 3 c_0_0_0_2_41x8
      (any_drop_split _ _ 19 5 c_0_0_0_2_41x9
      (any_drop_split _ _ 24 6 c_0_0_0_2_41x10
      (any_drop_split _ _ 30 1 c_0_0_0_2_41x11
      (any_drop_split _ _ 31 3 c_0_0_0_2_41x12
      (any_drop_split _ _ 34 3 c_0_0_0_2_41x13
      (any_drop_split _ _ 37 8 c_0_0_0_2_41x14
      (c_0_0_0_2_41x15))))))))))))))))

theorem c_0_0_0_2_48x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 48])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_48x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 48])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_48 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 48]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2, 48] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_48x0
      (c_0_0_0_2_48x1))

theorem c_0_0_0_2_5x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 5])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_5x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 5])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_5 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 5]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2, 5] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_5x0
      (c_0_0_0_2_5x1))

theorem c_0_0_0_2_52x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 52])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_52x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 52])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_52 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 2, 52]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2, 52] 5
    (any_drop_split _ _ 0 5 c_0_0_0_2_52x0
      (c_0_0_0_2_52x1))

theorem c_0_0_0_6_16x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 16])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_16x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 16])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_16 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 16]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 6, 16] 5
    (any_drop_split _ _ 0 8 c_0_0_0_6_16x0
      (c_0_0_0_6_16x1))

theorem c_0_0_0_6_27x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 27])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_27x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 27])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_27 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 27]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 6, 27] 5
    (any_drop_split _ _ 0 5 c_0_0_0_6_27x0
      (c_0_0_0_6_27x1))

theorem c_0_0_0_6_29x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 29])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_29x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 29])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_29 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 29]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 6, 29] 5
    (any_drop_split _ _ 0 3 c_0_0_0_6_29x0
      (c_0_0_0_6_29x1))

theorem c_0_0_0_6_67x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 67])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_6_67x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 67])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_6_67 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 0, 6, 67]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 6, 67] 5
    (any_drop_split _ _ 0 8 c_0_0_0_6_67x0
      (c_0_0_0_6_67x1))

theorem c_0_0_1_17_58x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 17, 58])).drop 0).take 13).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_17_58x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 17, 58])).drop 13).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_17_58 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 17, 58]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 17, 58] 5
    (any_drop_split _ _ 0 13 c_0_0_1_17_58x0
      (c_0_0_1_17_58x1))

theorem c_0_0_1_3_1x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 3, 1])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_3_1x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 3, 1])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_3_1 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 3, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 3, 1] 5
    (any_drop_split _ _ 0 3 c_0_0_1_3_1x0
      (c_0_0_1_3_1x1))

theorem c_0_0_1_3_29x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 3, 29])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_3_29 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 3, 29]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 3, 29] 5
    (c_0_0_1_3_29x0)

theorem c_0_0_1_3_45x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 3, 45])).drop 0).take 12).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_3_45x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 3, 45])).drop 12).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_3_45 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 3, 45]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 3, 45] 5
    (any_drop_split _ _ 0 12 c_0_0_1_3_45x0
      (c_0_0_1_3_45x1))

theorem c_0_0_1_6_28x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 28])).drop 0).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_6_28x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 28])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_6_28x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 28])).drop 2).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_6_28x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 28])).drop 3).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_6_28x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 28])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_6_28x5 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 28])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_6_28 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 28]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 6, 28] 5
    (any_drop_split _ _ 0 1 c_0_0_1_6_28x0
      (any_drop_split _ _ 1 1 c_0_0_1_6_28x1
      (any_drop_split _ _ 2 1 c_0_0_1_6_28x2
      (any_drop_split _ _ 3 1 c_0_0_1_6_28x3
      (any_drop_split _ _ 4 1 c_0_0_1_6_28x4
      (c_0_0_1_6_28x5))))))

theorem c_0_0_1_6_30x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 30])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_6_30x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 30])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_6_30 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 30]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 6, 30] 5
    (any_drop_split _ _ 0 6 c_0_0_1_6_30x0
      (c_0_0_1_6_30x1))

theorem c_0_0_1_6_38x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 38])).drop 0).take 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_6_38x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 38])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_6_38 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 38]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 6, 38] 5
    (any_drop_split _ _ 0 7 c_0_0_1_6_38x0
      (c_0_0_1_6_38x1))

theorem c_0_0_1_6_71x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 71])).drop 0).take 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_6_71x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 71])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_6_71 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 6, 71]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 6, 71] 5
    (any_drop_split _ _ 0 6 c_0_0_1_6_71x0
      (c_0_0_1_6_71x1))

theorem c_0_0_1_7_35x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 35])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_7_35x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 35])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_7_35 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 35]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 7, 35] 5
    (any_drop_split _ _ 0 5 c_0_0_1_7_35x0
      (c_0_0_1_7_35x1))

theorem c_0_0_1_7_39x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 39])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_7_39x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 39])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_7_39 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 39]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 7, 39] 5
    (any_drop_split _ _ 0 5 c_0_0_1_7_39x0
      (c_0_0_1_7_39x1))

theorem c_0_0_1_7_50x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 50])).drop 0).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_7_50x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 50])).drop 2).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_7_50x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 50])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_7_50x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 50])).drop 6).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_7_50 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 50]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 7, 50] 5
    (any_drop_split _ _ 0 2 c_0_0_1_7_50x0
      (any_drop_split _ _ 2 2 c_0_0_1_7_50x1
      (any_drop_split _ _ 4 2 c_0_0_1_7_50x2
      (c_0_0_1_7_50x3))))

theorem c_0_0_1_7_6x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 6])).drop 0).take 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_1_7_6x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 6])).drop 3).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_1_7_6 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 1, 7, 6]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 7, 6] 5
    (any_drop_split _ _ 0 3 c_0_0_1_7_6x0
      (c_0_0_1_7_6x1))

theorem c_0_0_2_15_14x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 14])).drop 1).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_15_14x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 14])).drop 2).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_15_14x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 14])).drop 3).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_15_14x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 14])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_15_14x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 14])).drop 5).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_15_14x6 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 14])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_15_14 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 14]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 15, 14] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 2, 15, 14] 0 5 n_0_0_2_15_14_0)
      (any_drop_split _ _ 1 1 c_0_0_2_15_14x1
      (any_drop_split _ _ 2 1 c_0_0_2_15_14x2
      (any_drop_split _ _ 3 1 c_0_0_2_15_14x3
      (any_drop_split _ _ 4 1 c_0_0_2_15_14x4
      (any_drop_split _ _ 5 2 c_0_0_2_15_14x5
      (c_0_0_2_15_14x6)))))))

theorem c_0_0_2_15_63x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 63])).drop 0).take 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_15_63x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 63])).drop 19).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_15_63 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 15, 63]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 15, 63] 5
    (any_drop_split _ _ 0 19 c_0_0_2_15_63x0
      (c_0_0_2_15_63x1))

theorem c_0_0_2_1_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 0])).drop 0).take 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_1_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 0])).drop 5).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_1_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 1, 0] 5
    (any_drop_split _ _ 0 5 c_0_0_2_1_0x0
      (c_0_0_2_1_0x1))

theorem c_0_0_2_1_12x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 12])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_1_12x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 12])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_1_12 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 12]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 1, 12] 5
    (any_drop_split _ _ 0 4 c_0_0_2_1_12x0
      (c_0_0_2_1_12x1))

theorem c_0_0_2_1_44x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 44])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_1_44x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 44])).drop 4).take 1).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_1_44x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 44])).drop 5).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_1_44x3 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 44])).drop 7).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_1_44 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 44]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 1, 44] 5
    (any_drop_split _ _ 0 4 c_0_0_2_1_44x0
      (any_drop_split _ _ 4 1 c_0_0_2_1_44x1
      (any_drop_split _ _ 5 2 c_0_0_2_1_44x2
      (c_0_0_2_1_44x3))))

theorem c_0_0_2_1_56x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 56])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_1_56x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 56])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_1_56 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 56]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 1, 56] 5
    (any_drop_split _ _ 0 4 c_0_0_2_1_56x0
      (c_0_0_2_1_56x1))

theorem c_0_0_2_1_79x0 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 79])).drop 0).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_1_79 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 79]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 1, 79] 5
    (c_0_0_2_1_79x0)

theorem c_0_0_2_1_88x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 88])).drop 0).take 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_1_88x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 88])).drop 9).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_1_88 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 1, 88]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 1, 88] 5
    (any_drop_split _ _ 0 9 c_0_0_2_1_88x0
      (c_0_0_2_1_88x1))

theorem c_0_0_2_9_39x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 39])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_9_39x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 39])).drop 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_9_39 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 39]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 9, 39] 5
    (any_drop_split _ _ 0 4 c_0_0_2_9_39x0
      (c_0_0_2_9_39x1))

theorem c_0_0_2_9_40x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40])).drop 0).take 4).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_9_40x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40])).drop 4).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_9_40x2 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40])).drop 6).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_9_40x3 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40])).drop 8).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_9_40x4 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40])).drop 10).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_9_40x5 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40])).drop 12).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_9_40x6 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40])).drop 14).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_2_9_40x7 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40])).drop 16).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_2_9_40 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 2, 9, 40]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 9, 40] 5
    (any_drop_split _ _ 0 4 c_0_0_2_9_40x0
      (any_drop_split _ _ 4 2 c_0_0_2_9_40x1
      (any_drop_split _ _ 6 2 c_0_0_2_9_40x2
      (any_drop_split _ _ 8 2 c_0_0_2_9_40x3
      (any_drop_split _ _ 10 2 c_0_0_2_9_40x4
      (any_drop_split _ _ 12 2 c_0_0_2_9_40x5
      (any_drop_split _ _ 14 2 c_0_0_2_9_40x6
      (c_0_0_2_9_40x7))))))))

theorem c_0_0_4_8_0x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 8, 0])).drop 0).take 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_8_0x1 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 8, 0])).drop 8).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_8_0 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 8, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 8, 0] 5
    (any_drop_split _ _ 0 8 c_0_0_4_8_0x0
      (c_0_0_4_8_0x1))

theorem c_0_0_4_8_33x0 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 8, 33])).drop 0).take 10).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_8_33x1 :
    (((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 8, 33])).drop 10).take 2).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem c_0_0_4_8_33x2 :
    ((expand (specP 1 4) 5 (nodeAt (specP 1 4) [0, 0, 4, 8, 33])).drop 12).any (dfsOpt (specP 1 4) 5 6) = false := by
  decide +kernel

theorem n_0_0_4_8_33 :
    dfsOpt (specP 1 4) 6 5 (nodeAt (specP 1 4) [0, 0, 4, 8, 33]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 8, 33] 5
    (any_drop_split _ _ 0 10 c_0_0_4_8_33x0
      (any_drop_split _ _ 10 2 c_0_0_4_8_33x1
      (c_0_0_4_8_33x2)))

theorem c_0_0_0_18x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 18])).drop 0).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_18x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 18])).drop 4).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_18x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 18])).drop 15).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_18x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 18])).drop 21).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_18x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 18])).drop 22).take 16).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_18x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 18])).drop 38).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_18x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 18])).drop 42).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_18x8 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 18])).drop 49).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_18 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 18]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 18] 6
    (any_drop_split _ _ 0 3 c_0_0_0_18x0
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 0, 18] 3 6 n_0_0_0_18_3)
      (any_drop_split _ _ 4 11 c_0_0_0_18x2
      (any_drop_split _ _ 15 6 c_0_0_0_18x3
      (any_drop_split _ _ 21 1 c_0_0_0_18x4
      (any_drop_split _ _ 22 16 c_0_0_0_18x5
      (any_drop_split _ _ 38 4 c_0_0_0_18x6
      (any_drop_split _ _ 42 7 c_0_0_0_18x7
      (c_0_0_0_18x8)))))))))

theorem c_0_0_0_2x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 2).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 6).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 13).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 18).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 22).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 30).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 38).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 42).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x16 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 49).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 53).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 62).take 17).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 79).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_2x21 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 2])).drop 83).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_2 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 2] 6
    (any_drop_split _ _ 0 1 c_0_0_0_2x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 0, 2] 1 6 n_0_0_0_2_1)
      (any_drop_split _ _ 2 3 c_0_0_0_2x2
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 0, 2] 5 6 n_0_0_0_2_5)
      (any_drop_split _ _ 6 6 c_0_0_0_2x4
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 0, 2] 12 6 n_0_0_0_2_12)
      (any_drop_split _ _ 13 5 c_0_0_0_2x6
      (any_drop_split _ _ 18 3 c_0_0_0_2x7
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 0, 2] 21 6 n_0_0_0_2_21)
      (any_drop_split _ _ 22 7 c_0_0_0_2x9
      (any_drop_split _ _ 29 1 (heavy_step (specP 1 4) [0, 0, 0, 2] 29 6 n_0_0_0_2_29)
      (any_drop_split _ _ 30 8 c_0_0_0_2x11
      (any_drop_split _ _ 38 3 c_0_0_0_2x12
      (any_drop_split _ _ 41 1 (heavy_step (specP 1 4) [0, 0, 0, 2] 41 6 n_0_0_0_2_41)
      (any_drop_split _ _ 42 6 c_0_0_0_2x14
      (any_drop_split _ _ 48 1 (heavy_step (specP 1 4) [0, 0, 0, 2] 48 6 n_0_0_0_2_48)
      (any_drop_split _ _ 49 3 c_0_0_0_2x16
      (any_drop_split _ _ 52 1 (heavy_step (specP 1 4) [0, 0, 0, 2] 52 6 n_0_0_0_2_52)
      (any_drop_split _ _ 53 9 c_0_0_0_2x18
      (any_drop_split _ _ 62 17 c_0_0_0_2x19
      (any_drop_split _ _ 79 4 c_0_0_0_2x20
      (c_0_0_0_2x21))))))))))))))))))))))

theorem c_0_0_0_6x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 0).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 14).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 17).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 28).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 30).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 41).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 52).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 65).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 68).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 79).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 80).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_0_6x15 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 0, 6])).drop 88).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_0_6 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 0, 6]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0, 6] 6
    (any_drop_split _ _ 0 14 c_0_0_0_6x0
      (any_drop_split _ _ 14 2 c_0_0_0_6x1
      (any_drop_split _ _ 16 1 (heavy_step (specP 1 4) [0, 0, 0, 6] 16 6 n_0_0_0_6_16)
      (any_drop_split _ _ 17 10 c_0_0_0_6x3
      (any_drop_split _ _ 27 1 (heavy_step (specP 1 4) [0, 0, 0, 6] 27 6 n_0_0_0_6_27)
      (any_drop_split _ _ 28 1 c_0_0_0_6x5
      (any_drop_split _ _ 29 1 (heavy_step (specP 1 4) [0, 0, 0, 6] 29 6 n_0_0_0_6_29)
      (any_drop_split _ _ 30 11 c_0_0_0_6x7
      (any_drop_split _ _ 41 11 c_0_0_0_6x8
      (any_drop_split _ _ 52 13 c_0_0_0_6x9
      (any_drop_split _ _ 65 2 c_0_0_0_6x10
      (any_drop_split _ _ 67 1 (heavy_step (specP 1 4) [0, 0, 0, 6] 67 6 n_0_0_0_6_67)
      (any_drop_split _ _ 68 11 c_0_0_0_6x12
      (any_drop_split _ _ 79 1 c_0_0_0_6x13
      (any_drop_split _ _ 80 8 c_0_0_0_6x14
      (c_0_0_0_6x15))))))))))))))))

theorem c_0_0_1_17x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 0).take 16).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 16).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 31).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 34).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 39).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 41).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 54).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 57).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 59).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 61).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_17x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 17])).drop 62).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_17 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 17]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 17] 6
    (any_drop_split _ _ 0 16 c_0_0_1_17x0
      (any_drop_split _ _ 16 15 c_0_0_1_17x1
      (any_drop_split _ _ 31 3 c_0_0_1_17x2
      (any_drop_split _ _ 34 5 c_0_0_1_17x3
      (any_drop_split _ _ 39 2 c_0_0_1_17x4
      (any_drop_split _ _ 41 13 c_0_0_1_17x5
      (any_drop_split _ _ 54 3 c_0_0_1_17x6
      (any_drop_split _ _ 57 1 c_0_0_1_17x7
      (any_drop_split _ _ 58 1 (heavy_step (specP 1 4) [0, 0, 1, 17] 58 6 n_0_0_1_17_58)
      (any_drop_split _ _ 59 2 c_0_0_1_17x9
      (any_drop_split _ _ 61 1 c_0_0_1_17x10
      (c_0_0_1_17x11))))))))))))

theorem c_0_0_1_3x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 3])).drop 0).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_3x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 3])).drop 2).take 21).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_3x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 3])).drop 23).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_3x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 3])).drop 30).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_3x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 3])).drop 43).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_3x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 3])).drop 46).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_3x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 3])).drop 52).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_3x10 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 3])).drop 61).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_3 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 3] 6
    (any_drop_split _ _ 0 1 c_0_0_1_3x0
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 1, 3] 1 6 n_0_0_1_3_1)
      (any_drop_split _ _ 2 21 c_0_0_1_3x2
      (any_drop_split _ _ 23 6 c_0_0_1_3x3
      (any_drop_split _ _ 29 1 (heavy_step (specP 1 4) [0, 0, 1, 3] 29 6 n_0_0_1_3_29)
      (any_drop_split _ _ 30 13 c_0_0_1_3x5
      (any_drop_split _ _ 43 2 c_0_0_1_3x6
      (any_drop_split _ _ 45 1 (heavy_step (specP 1 4) [0, 0, 1, 3] 45 6 n_0_0_1_3_45)
      (any_drop_split _ _ 46 6 c_0_0_1_3x8
      (any_drop_split _ _ 52 9 c_0_0_1_3x9
      (c_0_0_1_3x10)))))))))))

theorem c_0_0_1_6x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 0).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 7).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 14).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 19).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 21).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 29).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 31).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 39).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 42).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 48).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 54).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 61).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 65).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 72).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 78).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x19 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 81).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x20 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 84).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x21 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 88).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_6x22 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 6])).drop 90).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_6 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 6]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 6] 6
    (any_drop_split _ _ 0 7 c_0_0_1_6x0
      (any_drop_split _ _ 7 7 c_0_0_1_6x1
      (any_drop_split _ _ 14 5 c_0_0_1_6x2
      (any_drop_split _ _ 19 2 c_0_0_1_6x3
      (any_drop_split _ _ 21 7 c_0_0_1_6x4
      (any_drop_split _ _ 28 1 (heavy_step (specP 1 4) [0, 0, 1, 6] 28 6 n_0_0_1_6_28)
      (any_drop_split _ _ 29 1 c_0_0_1_6x6
      (any_drop_split _ _ 30 1 (heavy_step (specP 1 4) [0, 0, 1, 6] 30 6 n_0_0_1_6_30)
      (any_drop_split _ _ 31 7 c_0_0_1_6x8
      (any_drop_split _ _ 38 1 (heavy_step (specP 1 4) [0, 0, 1, 6] 38 6 n_0_0_1_6_38)
      (any_drop_split _ _ 39 3 c_0_0_1_6x10
      (any_drop_split _ _ 42 6 c_0_0_1_6x11
      (any_drop_split _ _ 48 6 c_0_0_1_6x12
      (any_drop_split _ _ 54 7 c_0_0_1_6x13
      (any_drop_split _ _ 61 4 c_0_0_1_6x14
      (any_drop_split _ _ 65 6 c_0_0_1_6x15
      (any_drop_split _ _ 71 1 (heavy_step (specP 1 4) [0, 0, 1, 6] 71 6 n_0_0_1_6_71)
      (any_drop_split _ _ 72 6 c_0_0_1_6x17
      (any_drop_split _ _ 78 3 c_0_0_1_6x18
      (any_drop_split _ _ 81 3 c_0_0_1_6x19
      (any_drop_split _ _ 84 4 c_0_0_1_6x20
      (any_drop_split _ _ 88 2 c_0_0_1_6x21
      (c_0_0_1_6x22)))))))))))))))))))))))

theorem c_0_0_1_7x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 0).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 7).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 20).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 29).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 36).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 40).take 10).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x10 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 51).take 13).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 64).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x12 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 73).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_1_7x13 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 1, 7])).drop 88).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_1_7 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 1, 7]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1, 7] 6
    (any_drop_split _ _ 0 6 c_0_0_1_7x0
      (any_drop_split _ _ 6 1 (heavy_step (specP 1 4) [0, 0, 1, 7] 6 6 n_0_0_1_7_6)
      (any_drop_split _ _ 7 13 c_0_0_1_7x2
      (any_drop_split _ _ 20 9 c_0_0_1_7x3
      (any_drop_split _ _ 29 6 c_0_0_1_7x4
      (any_drop_split _ _ 35 1 (heavy_step (specP 1 4) [0, 0, 1, 7] 35 6 n_0_0_1_7_35)
      (any_drop_split _ _ 36 3 c_0_0_1_7x6
      (any_drop_split _ _ 39 1 (heavy_step (specP 1 4) [0, 0, 1, 7] 39 6 n_0_0_1_7_39)
      (any_drop_split _ _ 40 10 c_0_0_1_7x8
      (any_drop_split _ _ 50 1 (heavy_step (specP 1 4) [0, 0, 1, 7] 50 6 n_0_0_1_7_50)
      (any_drop_split _ _ 51 13 c_0_0_1_7x10
      (any_drop_split _ _ 64 9 c_0_0_1_7x11
      (any_drop_split _ _ 73 15 c_0_0_1_7x12
      (c_0_0_1_7x13))))))))))))))

theorem c_0_0_2_1x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 1).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 10).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 13).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 22).take 8).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 30).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 36).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 39).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x9 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 41).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x11 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 45).take 11).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x13 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 57).take 7).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x14 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 64).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x15 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 78).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x17 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 80).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x18 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 86).take 2).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_1x20 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 1])).drop 89).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_1 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 2, 1] 0 6 n_0_0_2_1_0)
      (any_drop_split _ _ 1 9 c_0_0_2_1x1
      (any_drop_split _ _ 10 2 c_0_0_2_1x2
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 2, 1] 12 6 n_0_0_2_1_12)
      (any_drop_split _ _ 13 9 c_0_0_2_1x4
      (any_drop_split _ _ 22 8 c_0_0_2_1x5
      (any_drop_split _ _ 30 6 c_0_0_2_1x6
      (any_drop_split _ _ 36 3 c_0_0_2_1x7
      (any_drop_split _ _ 39 2 c_0_0_2_1x8
      (any_drop_split _ _ 41 3 c_0_0_2_1x9
      (any_drop_split _ _ 44 1 (heavy_step (specP 1 4) [0, 0, 2, 1] 44 6 n_0_0_2_1_44)
      (any_drop_split _ _ 45 11 c_0_0_2_1x11
      (any_drop_split _ _ 56 1 (heavy_step (specP 1 4) [0, 0, 2, 1] 56 6 n_0_0_2_1_56)
      (any_drop_split _ _ 57 7 c_0_0_2_1x13
      (any_drop_split _ _ 64 14 c_0_0_2_1x14
      (any_drop_split _ _ 78 1 c_0_0_2_1x15
      (any_drop_split _ _ 79 1 (heavy_step (specP 1 4) [0, 0, 2, 1] 79 6 n_0_0_2_1_79)
      (any_drop_split _ _ 80 6 c_0_0_2_1x17
      (any_drop_split _ _ 86 2 c_0_0_2_1x18
      (any_drop_split _ _ 88 1 (heavy_step (specP 1 4) [0, 0, 2, 1] 88 6 n_0_0_2_1_88)
      (c_0_0_2_1x20)))))))))))))))))))))

theorem c_0_0_2_15x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 15])).drop 0).take 14).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_15x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 15])).drop 15).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_15x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 15])).drop 30).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_15x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 15])).drop 39).take 15).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_15x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 15])).drop 54).take 9).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_15x7 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 15])).drop 64).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_15 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 15]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 15] 6
    (any_drop_split _ _ 0 14 c_0_0_2_15x0
      (any_drop_split _ _ 14 1 (heavy_step (specP 1 4) [0, 0, 2, 15] 14 6 n_0_0_2_15_14)
      (any_drop_split _ _ 15 15 c_0_0_2_15x2
      (any_drop_split _ _ 30 9 c_0_0_2_15x3
      (any_drop_split _ _ 39 15 c_0_0_2_15x4
      (any_drop_split _ _ 54 9 c_0_0_2_15x5
      (any_drop_split _ _ 63 1 (heavy_step (specP 1 4) [0, 0, 2, 15] 63 6 n_0_0_2_15_63)
      (c_0_0_2_15x7))))))))

theorem c_0_0_2_9x0 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 0).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 3).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 6).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 11).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 16).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 21).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 26).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 32).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 36).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_2_9x11 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 2, 9])).drop 41).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_2_9 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 2, 9]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2, 9] 6
    (any_drop_split _ _ 0 3 c_0_0_2_9x0
      (any_drop_split _ _ 3 3 c_0_0_2_9x1
      (any_drop_split _ _ 6 5 c_0_0_2_9x2
      (any_drop_split _ _ 11 5 c_0_0_2_9x3
      (any_drop_split _ _ 16 5 c_0_0_2_9x4
      (any_drop_split _ _ 21 5 c_0_0_2_9x5
      (any_drop_split _ _ 26 6 c_0_0_2_9x6
      (any_drop_split _ _ 32 4 c_0_0_2_9x7
      (any_drop_split _ _ 36 3 c_0_0_2_9x8
      (any_drop_split _ _ 39 1 (heavy_step (specP 1 4) [0, 0, 2, 9] 39 6 n_0_0_2_9_39)
      (any_drop_split _ _ 40 1 (heavy_step (specP 1 4) [0, 0, 2, 9] 40 6 n_0_0_2_9_40)
      (c_0_0_2_9x11))))))))))))

theorem c_0_0_4_8x1 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 1).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_8x2 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 4).take 5).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_8x3 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 9).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_8x4 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 13).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_8x5 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 19).take 6).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_8x6 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 25).take 4).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_8x7 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 29).take 3).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem c_0_0_4_8x8 :
    (((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 32).take 1).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem t_0_0_4_8 :
    ((expand (specP 1 4) 4 (nodeAt (specP 1 4) [0, 0, 4, 8])).drop 34).any (dfsOpt (specP 1 4) 6 5) = false := by
  decide +kernel

theorem n_0_0_4_8 :
    dfsOpt (specP 1 4) 7 4 (nodeAt (specP 1 4) [0, 0, 4, 8]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4, 8] 6
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 4, 8] 0 6 n_0_0_4_8_0)
      (any_drop_split _ _ 1 3 c_0_0_4_8x1
      (any_drop_split _ _ 4 5 c_0_0_4_8x2
      (any_drop_split _ _ 9 4 c_0_0_4_8x3
      (any_drop_split _ _ 13 6 c_0_0_4_8x4
      (any_drop_split _ _ 19 6 c_0_0_4_8x5
      (any_drop_split _ _ 25 4 c_0_0_4_8x6
      (any_drop_split _ _ 29 3 c_0_0_4_8x7
      (any_drop_split _ _ 32 1 c_0_0_4_8x8
      (any_drop_split _ _ 33 1 (heavy_step (specP 1 4) [0, 0, 4, 8] 33 6 n_0_0_4_8_33)
      (t_0_0_4_8)))))))))))

end Zeros1

end PlaneGram

end Conway99
