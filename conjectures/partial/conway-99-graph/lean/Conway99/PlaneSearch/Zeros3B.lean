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

theorem c_0_0_0_0_0_15_12x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15, 12])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15_12x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15, 12])).drop 12).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15_12x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15, 12])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15_12x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15, 12])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_15_12 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15, 12]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 15, 12] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_15_12x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_0_15_12x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_0_15_12x2
      (c_0_0_0_0_0_15_12x3))))

theorem c_0_0_0_0_0_16_65x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16, 65])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16_65x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16, 65])).drop 13).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16_65x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16, 65])).drop 24).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16_65x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16, 65])).drop 36).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_16_65 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16, 65]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 16, 65] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_16_65x0
      (any_drop_split _ _ 13 11 c_0_0_0_0_0_16_65x1
      (any_drop_split _ _ 24 12 c_0_0_0_0_0_16_65x2
      (c_0_0_0_0_0_16_65x3))))

theorem c_0_0_0_0_0_17_63x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17, 63])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17_63x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17, 63])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17_63x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17, 63])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17_63x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17, 63])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_17_63 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17, 63]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 17, 63] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_17_63x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_0_17_63x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_0_17_63x2
      (c_0_0_0_0_0_17_63x3))))

theorem c_0_0_0_0_0_7_21x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7, 21])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7_21x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7, 21])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7_21x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7, 21])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_7_21 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7, 21]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 7, 21] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_7_21x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_0_7_21x1
      (c_0_0_0_0_0_7_21x2)))

theorem c_0_0_0_0_1_14_41x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14, 41])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14_41x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14, 41])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_14_41 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14, 41]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 14, 41] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_1_14_41x0
      (c_0_0_0_0_1_14_41x1))

theorem c_0_0_0_0_1_16_63x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16, 63])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16_63x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16, 63])).drop 11).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16_63x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16, 63])).drop 23).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16_63x3 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16, 63])).drop 34).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16_63x4 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16, 63])).drop 45).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_16_63 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16, 63]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 16, 63] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_1_16_63x0
      (any_drop_split _ _ 11 12 c_0_0_0_0_1_16_63x1
      (any_drop_split _ _ 23 11 c_0_0_0_0_1_16_63x2
      (any_drop_split _ _ 34 11 c_0_0_0_0_1_16_63x3
      (c_0_0_0_0_1_16_63x4)))))

theorem c_0_0_0_0_2_0_2x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0, 2])).drop 0).take 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0_2x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0, 2])).drop 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_0_2 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0, 2]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 0, 2] 3
    (any_drop_split _ _ 0 14 c_0_0_0_0_2_0_2x0
      (c_0_0_0_0_2_0_2x1))

theorem c_0_0_0_0_2_0_53x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0, 53])).drop 0).take 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0_53x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0, 53])).drop 14).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_0_53 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0, 53]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 0, 53] 3
    (any_drop_split _ _ 0 14 c_0_0_0_0_2_0_53x0
      (c_0_0_0_0_2_0_53x1))

theorem c_0_0_0_0_3_6_66x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6, 66])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6_66x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6, 66])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6_66x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6, 66])).drop 25).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6_66x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6, 66])).drop 38).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_3_6_66 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6, 66]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 6, 66] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_3_6_66x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_3_6_66x1
      (any_drop_split _ _ 25 13 c_0_0_0_0_3_6_66x2
      (c_0_0_0_0_3_6_66x3))))

theorem c_0_0_0_0_4_7_29x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7, 29])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7_29x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7, 29])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_4_7_29 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7, 29]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 7, 29] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_4_7_29x0
      (c_0_0_0_0_4_7_29x1))

theorem c_0_0_0_0_0_15x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 6).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 13).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 18).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 23).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 28).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 32).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 36).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 41).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 45).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 49).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 54).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 59).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 62).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_15x16 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15])).drop 64).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_15 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 15]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 15] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_15x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_15x1
      (any_drop_split _ _ 6 6 c_0_0_0_0_0_15x2
      (any_drop_split _ _ 12 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 15] 12 4 n_0_0_0_0_0_15_12)
      (any_drop_split _ _ 13 5 c_0_0_0_0_0_15x4
      (any_drop_split _ _ 18 5 c_0_0_0_0_0_15x5
      (any_drop_split _ _ 23 5 c_0_0_0_0_0_15x6
      (any_drop_split _ _ 28 4 c_0_0_0_0_0_15x7
      (any_drop_split _ _ 32 4 c_0_0_0_0_0_15x8
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_15x9
      (any_drop_split _ _ 41 4 c_0_0_0_0_0_15x10
      (any_drop_split _ _ 45 4 c_0_0_0_0_0_15x11
      (any_drop_split _ _ 49 5 c_0_0_0_0_0_15x12
      (any_drop_split _ _ 54 5 c_0_0_0_0_0_15x13
      (any_drop_split _ _ 59 3 c_0_0_0_0_0_15x14
      (any_drop_split _ _ 62 2 c_0_0_0_0_0_15x15
      (c_0_0_0_0_0_15x16)))))))))))))))))

theorem c_0_0_0_0_0_16x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 5).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 10).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 15).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 17).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 20).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 26).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 30).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 33).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 37).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 42).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 48).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 53).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 59).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_16x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16])).drop 66).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_16 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 16]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 16] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_16x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_0_16x1
      (any_drop_split _ _ 10 5 c_0_0_0_0_0_16x2
      (any_drop_split _ _ 15 2 c_0_0_0_0_0_16x3
      (any_drop_split _ _ 17 3 c_0_0_0_0_0_16x4
      (any_drop_split _ _ 20 6 c_0_0_0_0_0_16x5
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_16x6
      (any_drop_split _ _ 30 3 c_0_0_0_0_0_16x7
      (any_drop_split _ _ 33 4 c_0_0_0_0_0_16x8
      (any_drop_split _ _ 37 5 c_0_0_0_0_0_16x9
      (any_drop_split _ _ 42 6 c_0_0_0_0_0_16x10
      (any_drop_split _ _ 48 5 c_0_0_0_0_0_16x11
      (any_drop_split _ _ 53 6 c_0_0_0_0_0_16x12
      (any_drop_split _ _ 59 6 c_0_0_0_0_0_16x13
      (any_drop_split _ _ 65 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 16] 65 4 n_0_0_0_0_0_16_65)
      (c_0_0_0_0_0_16x15))))))))))))))))

theorem c_0_0_0_0_0_17x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 5).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 12).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 16).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 19).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 23).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 28).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 31).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 35).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 39).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 46).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 51).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 56).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 61).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_17x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17])).drop 64).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_17 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 17]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 17] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_17x0
      (any_drop_split _ _ 5 7 c_0_0_0_0_0_17x1
      (any_drop_split _ _ 12 4 c_0_0_0_0_0_17x2
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_17x3
      (any_drop_split _ _ 19 4 c_0_0_0_0_0_17x4
      (any_drop_split _ _ 23 5 c_0_0_0_0_0_17x5
      (any_drop_split _ _ 28 3 c_0_0_0_0_0_17x6
      (any_drop_split _ _ 31 4 c_0_0_0_0_0_17x7
      (any_drop_split _ _ 35 4 c_0_0_0_0_0_17x8
      (any_drop_split _ _ 39 7 c_0_0_0_0_0_17x9
      (any_drop_split _ _ 46 5 c_0_0_0_0_0_17x10
      (any_drop_split _ _ 51 5 c_0_0_0_0_0_17x11
      (any_drop_split _ _ 56 5 c_0_0_0_0_0_17x12
      (any_drop_split _ _ 61 2 c_0_0_0_0_0_17x13
      (any_drop_split _ _ 63 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 17] 63 4 n_0_0_0_0_0_17_63)
      (c_0_0_0_0_0_17x15))))))))))))))))

theorem c_0_0_0_0_0_7x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 3).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 7).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 10).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 14).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 17).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 22).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 28).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 33).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 36).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 40).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 43).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 47).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 49).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 51).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 53).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 56).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 58).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 63).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 68).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 71).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 75).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 79).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 82).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 84).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 87).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_7x27 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_7 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 7]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 7] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_7x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_7x1
      (any_drop_split _ _ 7 3 c_0_0_0_0_0_7x2
      (any_drop_split _ _ 10 4 c_0_0_0_0_0_7x3
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_7x4
      (any_drop_split _ _ 17 4 c_0_0_0_0_0_7x5
      (any_drop_split _ _ 21 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 7] 21 4 n_0_0_0_0_0_7_21)
      (any_drop_split _ _ 22 6 c_0_0_0_0_0_7x7
      (any_drop_split _ _ 28 5 c_0_0_0_0_0_7x8
      (any_drop_split _ _ 33 3 c_0_0_0_0_0_7x9
      (any_drop_split _ _ 36 4 c_0_0_0_0_0_7x10
      (any_drop_split _ _ 40 3 c_0_0_0_0_0_7x11
      (any_drop_split _ _ 43 4 c_0_0_0_0_0_7x12
      (any_drop_split _ _ 47 2 c_0_0_0_0_0_7x13
      (any_drop_split _ _ 49 2 c_0_0_0_0_0_7x14
      (any_drop_split _ _ 51 2 c_0_0_0_0_0_7x15
      (any_drop_split _ _ 53 3 c_0_0_0_0_0_7x16
      (any_drop_split _ _ 56 2 c_0_0_0_0_0_7x17
      (any_drop_split _ _ 58 5 c_0_0_0_0_0_7x18
      (any_drop_split _ _ 63 5 c_0_0_0_0_0_7x19
      (any_drop_split _ _ 68 3 c_0_0_0_0_0_7x20
      (any_drop_split _ _ 71 4 c_0_0_0_0_0_7x21
      (any_drop_split _ _ 75 4 c_0_0_0_0_0_7x22
      (any_drop_split _ _ 79 3 c_0_0_0_0_0_7x23
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_7x24
      (any_drop_split _ _ 84 3 c_0_0_0_0_0_7x25
      (any_drop_split _ _ 87 3 c_0_0_0_0_0_7x26
      (c_0_0_0_0_0_7x27))))))))))))))))))))))))))))

theorem c_0_0_0_0_1_14x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 6).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 7).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 9).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 12).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 14).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 16).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 19).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 20).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 23).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 26).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 28).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 34).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_14x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 37).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_1_14 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14])).drop 42).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_14 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 14]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 14] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_1_14x0
      (any_drop_split _ _ 4 2 c_0_0_0_0_1_14x1
      (any_drop_split _ _ 6 1 c_0_0_0_0_1_14x2
      (any_drop_split _ _ 7 2 c_0_0_0_0_1_14x3
      (any_drop_split _ _ 9 3 c_0_0_0_0_1_14x4
      (any_drop_split _ _ 12 2 c_0_0_0_0_1_14x5
      (any_drop_split _ _ 14 2 c_0_0_0_0_1_14x6
      (any_drop_split _ _ 16 3 c_0_0_0_0_1_14x7
      (any_drop_split _ _ 19 1 c_0_0_0_0_1_14x8
      (any_drop_split _ _ 20 3 c_0_0_0_0_1_14x9
      (any_drop_split _ _ 23 3 c_0_0_0_0_1_14x10
      (any_drop_split _ _ 26 2 c_0_0_0_0_1_14x11
      (any_drop_split _ _ 28 6 c_0_0_0_0_1_14x12
      (any_drop_split _ _ 34 3 c_0_0_0_0_1_14x13
      (any_drop_split _ _ 37 4 c_0_0_0_0_1_14x14
      (any_drop_split _ _ 41 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 14] 41 4 n_0_0_0_0_1_14_41)
      (t_0_0_0_0_1_14)))))))))))))))))

theorem c_0_0_0_0_1_16x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 3).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 7).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 10).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 16).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 20).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 25).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 28).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 38).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 40).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 45).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 48).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 51).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 55).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 59).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 64).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_16x20 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16])).drop 68).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_16 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 16]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 16] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_1_16x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_1_16x1
      (any_drop_split _ _ 7 3 c_0_0_0_0_1_16x2
      (any_drop_split _ _ 10 3 c_0_0_0_0_1_16x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_1_16x4
      (any_drop_split _ _ 16 4 c_0_0_0_0_1_16x5
      (any_drop_split _ _ 20 5 c_0_0_0_0_1_16x6
      (any_drop_split _ _ 25 3 c_0_0_0_0_1_16x7
      (any_drop_split _ _ 28 3 c_0_0_0_0_1_16x8
      (any_drop_split _ _ 31 3 c_0_0_0_0_1_16x9
      (any_drop_split _ _ 34 4 c_0_0_0_0_1_16x10
      (any_drop_split _ _ 38 2 c_0_0_0_0_1_16x11
      (any_drop_split _ _ 40 5 c_0_0_0_0_1_16x12
      (any_drop_split _ _ 45 3 c_0_0_0_0_1_16x13
      (any_drop_split _ _ 48 3 c_0_0_0_0_1_16x14
      (any_drop_split _ _ 51 4 c_0_0_0_0_1_16x15
      (any_drop_split _ _ 55 4 c_0_0_0_0_1_16x16
      (any_drop_split _ _ 59 4 c_0_0_0_0_1_16x17
      (any_drop_split _ _ 63 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 16] 63 4 n_0_0_0_0_1_16_63)
      (any_drop_split _ _ 64 4 c_0_0_0_0_1_16x19
      (c_0_0_0_0_1_16x20)))))))))))))))))))))

theorem c_0_0_0_0_2_0x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 3).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 8).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 10).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 16).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 21).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 25).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 30).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 35).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 39).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 42).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 44).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 47).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 50).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 52).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 54).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 62).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 63).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 66).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 72).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 79).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 80).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 82).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x27 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 84).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x28 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 85).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_0x29 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0])).drop 86).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_0 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 0]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 0] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_2_0x0
      (any_drop_split _ _ 2 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 0] 2 4 n_0_0_0_0_2_0_2)
      (any_drop_split _ _ 3 5 c_0_0_0_0_2_0x2
      (any_drop_split _ _ 8 2 c_0_0_0_0_2_0x3
      (any_drop_split _ _ 10 3 c_0_0_0_0_2_0x4
      (any_drop_split _ _ 13 3 c_0_0_0_0_2_0x5
      (any_drop_split _ _ 16 3 c_0_0_0_0_2_0x6
      (any_drop_split _ _ 19 2 c_0_0_0_0_2_0x7
      (any_drop_split _ _ 21 4 c_0_0_0_0_2_0x8
      (any_drop_split _ _ 25 5 c_0_0_0_0_2_0x9
      (any_drop_split _ _ 30 5 c_0_0_0_0_2_0x10
      (any_drop_split _ _ 35 4 c_0_0_0_0_2_0x11
      (any_drop_split _ _ 39 3 c_0_0_0_0_2_0x12
      (any_drop_split _ _ 42 2 c_0_0_0_0_2_0x13
      (any_drop_split _ _ 44 3 c_0_0_0_0_2_0x14
      (any_drop_split _ _ 47 3 c_0_0_0_0_2_0x15
      (any_drop_split _ _ 50 2 c_0_0_0_0_2_0x16
      (any_drop_split _ _ 52 1 c_0_0_0_0_2_0x17
      (any_drop_split _ _ 53 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 0] 53 4 n_0_0_0_0_2_0_53)
      (any_drop_split _ _ 54 8 c_0_0_0_0_2_0x19
      (any_drop_split _ _ 62 1 c_0_0_0_0_2_0x20
      (any_drop_split _ _ 63 3 c_0_0_0_0_2_0x21
      (any_drop_split _ _ 66 6 c_0_0_0_0_2_0x22
      (any_drop_split _ _ 72 7 c_0_0_0_0_2_0x23
      (any_drop_split _ _ 79 1 c_0_0_0_0_2_0x24
      (any_drop_split _ _ 80 2 c_0_0_0_0_2_0x25
      (any_drop_split _ _ 82 2 c_0_0_0_0_2_0x26
      (any_drop_split _ _ 84 1 c_0_0_0_0_2_0x27
      (any_drop_split _ _ 85 1 c_0_0_0_0_2_0x28
      (c_0_0_0_0_2_0x29))))))))))))))))))))))))))))))

theorem c_0_0_0_0_2_19x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 0).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 1).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 5).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 8).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 13).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 16).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 20).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 25).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 30).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 34).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 37).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_19x11 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_19 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 19]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 19] 4
    (any_drop_split _ _ 0 1 c_0_0_0_0_2_19x0
      (any_drop_split _ _ 1 4 c_0_0_0_0_2_19x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_2_19x2
      (any_drop_split _ _ 8 5 c_0_0_0_0_2_19x3
      (any_drop_split _ _ 13 3 c_0_0_0_0_2_19x4
      (any_drop_split _ _ 16 4 c_0_0_0_0_2_19x5
      (any_drop_split _ _ 20 5 c_0_0_0_0_2_19x6
      (any_drop_split _ _ 25 5 c_0_0_0_0_2_19x7
      (any_drop_split _ _ 30 4 c_0_0_0_0_2_19x8
      (any_drop_split _ _ 34 3 c_0_0_0_0_2_19x9
      (any_drop_split _ _ 37 4 c_0_0_0_0_2_19x10
      (c_0_0_0_0_2_19x11))))))))))))

theorem c_0_0_0_0_3_12x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 3).take 8).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 11).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 17).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 20).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 23).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 27).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 31).take 9).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 40).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 46).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 50).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 51).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_12x12 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12])).drop 57).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_12 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 12]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 12] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_3_12x0
      (any_drop_split _ _ 3 8 c_0_0_0_0_3_12x1
      (any_drop_split _ _ 11 6 c_0_0_0_0_3_12x2
      (any_drop_split _ _ 17 3 c_0_0_0_0_3_12x3
      (any_drop_split _ _ 20 3 c_0_0_0_0_3_12x4
      (any_drop_split _ _ 23 4 c_0_0_0_0_3_12x5
      (any_drop_split _ _ 27 4 c_0_0_0_0_3_12x6
      (any_drop_split _ _ 31 9 c_0_0_0_0_3_12x7
      (any_drop_split _ _ 40 6 c_0_0_0_0_3_12x8
      (any_drop_split _ _ 46 4 c_0_0_0_0_3_12x9
      (any_drop_split _ _ 50 1 c_0_0_0_0_3_12x10
      (any_drop_split _ _ 51 6 c_0_0_0_0_3_12x11
      (c_0_0_0_0_3_12x12)))))))))))))

theorem c_0_0_0_0_3_6x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 0).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 6).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 12).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 17).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 23).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 26).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 29).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 33).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 37).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 42).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 47).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 53).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 58).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_3_6x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 64).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_3_6 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6])).drop 67).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_3_6 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 3, 6]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 3, 6] 4
    (any_drop_split _ _ 0 6 c_0_0_0_0_3_6x0
      (any_drop_split _ _ 6 6 c_0_0_0_0_3_6x1
      (any_drop_split _ _ 12 5 c_0_0_0_0_3_6x2
      (any_drop_split _ _ 17 6 c_0_0_0_0_3_6x3
      (any_drop_split _ _ 23 3 c_0_0_0_0_3_6x4
      (any_drop_split _ _ 26 3 c_0_0_0_0_3_6x5
      (any_drop_split _ _ 29 4 c_0_0_0_0_3_6x6
      (any_drop_split _ _ 33 4 c_0_0_0_0_3_6x7
      (any_drop_split _ _ 37 5 c_0_0_0_0_3_6x8
      (any_drop_split _ _ 42 5 c_0_0_0_0_3_6x9
      (any_drop_split _ _ 47 6 c_0_0_0_0_3_6x10
      (any_drop_split _ _ 53 5 c_0_0_0_0_3_6x11
      (any_drop_split _ _ 58 6 c_0_0_0_0_3_6x12
      (any_drop_split _ _ 64 2 c_0_0_0_0_3_6x13
      (any_drop_split _ _ 66 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 3, 6] 66 4 n_0_0_0_0_3_6_66)
      (t_0_0_0_0_3_6))))))))))))))))

theorem c_0_0_0_0_4_7x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 2).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 6).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 8).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 12).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 17).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 21).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 25).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 27).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 30).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 34).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 36).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_7x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_7 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 7]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 7] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_4_7x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_4_7x1
      (any_drop_split _ _ 4 2 c_0_0_0_0_4_7x2
      (any_drop_split _ _ 6 2 c_0_0_0_0_4_7x3
      (any_drop_split _ _ 8 4 c_0_0_0_0_4_7x4
      (any_drop_split _ _ 12 5 c_0_0_0_0_4_7x5
      (any_drop_split _ _ 17 4 c_0_0_0_0_4_7x6
      (any_drop_split _ _ 21 4 c_0_0_0_0_4_7x7
      (any_drop_split _ _ 25 2 c_0_0_0_0_4_7x8
      (any_drop_split _ _ 27 2 c_0_0_0_0_4_7x9
      (any_drop_split _ _ 29 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 4, 7] 29 4 n_0_0_0_0_4_7_29)
      (any_drop_split _ _ 30 4 c_0_0_0_0_4_7x11
      (any_drop_split _ _ 34 2 c_0_0_0_0_4_7x12
      (any_drop_split _ _ 36 3 c_0_0_0_0_4_7x13
      (any_drop_split _ _ 39 2 c_0_0_0_0_4_7x14
      (c_0_0_0_0_4_7x15))))))))))))))))

end Zeros3

end PlaneGram

end Conway99
