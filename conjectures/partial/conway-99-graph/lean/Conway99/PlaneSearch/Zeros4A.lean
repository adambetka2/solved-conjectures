module

public import Conway99.PlaneSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros4

open GramSearch

theorem c_0_0_0_0_0_0_2_12x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2, 12])).drop 0).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2_12x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2, 12])).drop 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_2_12 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2, 12]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 2, 12] 2
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_0_2_12x0
      (c_0_0_0_0_0_0_2_12x1))

theorem c_0_0_0_0_0_0_2_41x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2, 41])).drop 0).take 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2_41x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2, 41])).drop 14).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_2_41 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2, 41]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 2, 41] 2
    (any_drop_split _ _ 0 14 c_0_0_0_0_0_0_2_41x0
      (c_0_0_0_0_0_0_2_41x1))

theorem c_0_0_0_0_0_0_3_43x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3, 43])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3_43x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3, 43])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3_43x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3, 43])).drop 26).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3_43x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3, 43])).drop 39).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_3_43 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3, 43]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 3, 43] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_3_43x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_0_3_43x1
      (any_drop_split _ _ 26 13 c_0_0_0_0_0_0_3_43x2
      (c_0_0_0_0_0_0_3_43x3))))

theorem c_0_0_0_0_0_0_5_19x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5, 19])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5_19x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5, 19])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_5_19 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5, 19]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 5, 19] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_0_5_19x0
      (c_0_0_0_0_0_0_5_19x1))

theorem c_0_0_0_0_0_1_3_45x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3, 45])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3_45x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3, 45])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3_45x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3, 45])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_3_45 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3, 45]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 3, 45] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_1_3_45x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_1_3_45x1
      (c_0_0_0_0_0_1_3_45x2)))

theorem c_0_0_0_0_0_1_4_35x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4, 35])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4_35x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4, 35])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_4_35 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4, 35]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 4, 35] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_1_4_35x0
      (c_0_0_0_0_0_1_4_35x1))

theorem c_0_0_0_0_0_3_2_69x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2, 69])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2_69x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2, 69])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2_69x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2, 69])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_2_69 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2, 69]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 2, 69] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_2_69x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_2_69x1
      (c_0_0_0_0_0_3_2_69x2)))

theorem c_0_0_0_0_0_4_5_38x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5, 38])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5_38x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5, 38])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_5_38 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5, 38]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 5, 38] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_4_5_38x0
      (c_0_0_0_0_0_4_5_38x1))

theorem c_0_0_0_0_0_0_2x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 4).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 5).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 9).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 13).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 17).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 18).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 21).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 23).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 29).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 33).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 36).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 40).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 42).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 49).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 52).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 55).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 59).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 62).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 66).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 72).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 79).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 80).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x25 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 81).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x26 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 83).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x27 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 84).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_2x28 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2])).drop 85).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_2 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 2]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 2] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_0_2x0
      (any_drop_split _ _ 4 1 c_0_0_0_0_0_0_2x1
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_0_2x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_0_0_2x3
      (any_drop_split _ _ 12 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 2] 12 3 n_0_0_0_0_0_0_2_12)
      (any_drop_split _ _ 13 4 c_0_0_0_0_0_0_2x5
      (any_drop_split _ _ 17 1 c_0_0_0_0_0_0_2x6
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_0_2x7
      (any_drop_split _ _ 21 2 c_0_0_0_0_0_0_2x8
      (any_drop_split _ _ 23 6 c_0_0_0_0_0_0_2x9
      (any_drop_split _ _ 29 4 c_0_0_0_0_0_0_2x10
      (any_drop_split _ _ 33 3 c_0_0_0_0_0_0_2x11
      (any_drop_split _ _ 36 4 c_0_0_0_0_0_0_2x12
      (any_drop_split _ _ 40 1 c_0_0_0_0_0_0_2x13
      (any_drop_split _ _ 41 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 2] 41 3 n_0_0_0_0_0_0_2_41)
      (any_drop_split _ _ 42 7 c_0_0_0_0_0_0_2x15
      (any_drop_split _ _ 49 3 c_0_0_0_0_0_0_2x16
      (any_drop_split _ _ 52 3 c_0_0_0_0_0_0_2x17
      (any_drop_split _ _ 55 4 c_0_0_0_0_0_0_2x18
      (any_drop_split _ _ 59 3 c_0_0_0_0_0_0_2x19
      (any_drop_split _ _ 62 4 c_0_0_0_0_0_0_2x20
      (any_drop_split _ _ 66 6 c_0_0_0_0_0_0_2x21
      (any_drop_split _ _ 72 7 c_0_0_0_0_0_0_2x22
      (any_drop_split _ _ 79 1 c_0_0_0_0_0_0_2x23
      (any_drop_split _ _ 80 1 c_0_0_0_0_0_0_2x24
      (any_drop_split _ _ 81 2 c_0_0_0_0_0_0_2x25
      (any_drop_split _ _ 83 1 c_0_0_0_0_0_0_2x26
      (any_drop_split _ _ 84 1 c_0_0_0_0_0_0_2x27
      (c_0_0_0_0_0_0_2x28)))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_0_3x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 7).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 11).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 15).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 20).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 24).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 30).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 35).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 38).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 41).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 44).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 49).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 53).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 57).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 58).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_3x17 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3])).drop 59).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_3 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 3]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 3] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_3x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_0_3x1
      (any_drop_split _ _ 7 4 c_0_0_0_0_0_0_3x2
      (any_drop_split _ _ 11 4 c_0_0_0_0_0_0_3x3
      (any_drop_split _ _ 15 5 c_0_0_0_0_0_0_3x4
      (any_drop_split _ _ 20 4 c_0_0_0_0_0_0_3x5
      (any_drop_split _ _ 24 6 c_0_0_0_0_0_0_3x6
      (any_drop_split _ _ 30 5 c_0_0_0_0_0_0_3x7
      (any_drop_split _ _ 35 3 c_0_0_0_0_0_0_3x8
      (any_drop_split _ _ 38 3 c_0_0_0_0_0_0_3x9
      (any_drop_split _ _ 41 2 c_0_0_0_0_0_0_3x10
      (any_drop_split _ _ 43 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 3] 43 3 n_0_0_0_0_0_0_3_43)
      (any_drop_split _ _ 44 5 c_0_0_0_0_0_0_3x12
      (any_drop_split _ _ 49 4 c_0_0_0_0_0_0_3x13
      (any_drop_split _ _ 53 4 c_0_0_0_0_0_0_3x14
      (any_drop_split _ _ 57 1 c_0_0_0_0_0_0_3x15
      (any_drop_split _ _ 58 1 c_0_0_0_0_0_0_3x16
      (c_0_0_0_0_0_0_3x17))))))))))))))))))

theorem c_0_0_0_0_0_0_5x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 7).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 9).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 12).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 14).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 17).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 20).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 30).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 40).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 42).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 44).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 48).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 50).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 54).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 57).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 63).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 69).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 73).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 77).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 82).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 84).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x25 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 85).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_5x26 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5])).drop 88).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_5 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 5]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 5] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_5x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_0_5x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_0_5x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_0_0_5x3
      (any_drop_split _ _ 12 2 c_0_0_0_0_0_0_5x4
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_0_5x5
      (any_drop_split _ _ 17 2 c_0_0_0_0_0_0_5x6
      (any_drop_split _ _ 19 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 0, 5] 19 3 n_0_0_0_0_0_0_5_19)
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_0_5x8
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_0_5x9
      (any_drop_split _ _ 30 5 c_0_0_0_0_0_0_5x10
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_0_5x11
      (any_drop_split _ _ 40 2 c_0_0_0_0_0_0_5x12
      (any_drop_split _ _ 42 2 c_0_0_0_0_0_0_5x13
      (any_drop_split _ _ 44 4 c_0_0_0_0_0_0_5x14
      (any_drop_split _ _ 48 2 c_0_0_0_0_0_0_5x15
      (any_drop_split _ _ 50 4 c_0_0_0_0_0_0_5x16
      (any_drop_split _ _ 54 3 c_0_0_0_0_0_0_5x17
      (any_drop_split _ _ 57 6 c_0_0_0_0_0_0_5x18
      (any_drop_split _ _ 63 6 c_0_0_0_0_0_0_5x19
      (any_drop_split _ _ 69 4 c_0_0_0_0_0_0_5x20
      (any_drop_split _ _ 73 4 c_0_0_0_0_0_0_5x21
      (any_drop_split _ _ 77 5 c_0_0_0_0_0_0_5x22
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_0_5x23
      (any_drop_split _ _ 84 1 c_0_0_0_0_0_0_5x24
      (any_drop_split _ _ 85 3 c_0_0_0_0_0_0_5x25
      (c_0_0_0_0_0_0_5x26)))))))))))))))))))))))))))

theorem c_0_0_0_0_0_1_1x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 0).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 8).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 14).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 18).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 25).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 31).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 37).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 41).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 50).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 59).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 65).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 70).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 75).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 81).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 85).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_1x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_1 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 1]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 1] 3
    (any_drop_split _ _ 0 8 c_0_0_0_0_0_1_1x0
      (any_drop_split _ _ 8 6 c_0_0_0_0_0_1_1x1
      (any_drop_split _ _ 14 4 c_0_0_0_0_0_1_1x2
      (any_drop_split _ _ 18 7 c_0_0_0_0_0_1_1x3
      (any_drop_split _ _ 25 6 c_0_0_0_0_0_1_1x4
      (any_drop_split _ _ 31 6 c_0_0_0_0_0_1_1x5
      (any_drop_split _ _ 37 4 c_0_0_0_0_0_1_1x6
      (any_drop_split _ _ 41 9 c_0_0_0_0_0_1_1x7
      (any_drop_split _ _ 50 9 c_0_0_0_0_0_1_1x8
      (any_drop_split _ _ 59 6 c_0_0_0_0_0_1_1x9
      (any_drop_split _ _ 65 5 c_0_0_0_0_0_1_1x10
      (any_drop_split _ _ 70 5 c_0_0_0_0_0_1_1x11
      (any_drop_split _ _ 75 6 c_0_0_0_0_0_1_1x12
      (any_drop_split _ _ 81 4 c_0_0_0_0_0_1_1x13
      (any_drop_split _ _ 85 5 c_0_0_0_0_0_1_1x14
      (c_0_0_0_0_0_1_1x15))))))))))))))))

theorem c_0_0_0_0_0_1_20x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20])).drop 0).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_20x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20])).drop 6).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_20x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20])).drop 10).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_20x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20])).drop 18).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_20x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20])).drop 24).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_20x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20])).drop 29).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_20x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_20x7 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20])).drop 40).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_20 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 20]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 20] 3
    (any_drop_split _ _ 0 6 c_0_0_0_0_0_1_20x0
      (any_drop_split _ _ 6 4 c_0_0_0_0_0_1_20x1
      (any_drop_split _ _ 10 8 c_0_0_0_0_0_1_20x2
      (any_drop_split _ _ 18 6 c_0_0_0_0_0_1_20x3
      (any_drop_split _ _ 24 5 c_0_0_0_0_0_1_20x4
      (any_drop_split _ _ 29 6 c_0_0_0_0_0_1_20x5
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_1_20x6
      (c_0_0_0_0_0_1_20x7))))))))

theorem c_0_0_0_0_0_1_3x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 5).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 9).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 14).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 20).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 25).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 30).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 36).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 43).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 46).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 50).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 53).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 58).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 62).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_3x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3])).drop 66).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_3 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 3]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 3] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_1_3x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_1_3x1
      (any_drop_split _ _ 9 5 c_0_0_0_0_0_1_3x2
      (any_drop_split _ _ 14 6 c_0_0_0_0_0_1_3x3
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_1_3x4
      (any_drop_split _ _ 25 5 c_0_0_0_0_0_1_3x5
      (any_drop_split _ _ 30 6 c_0_0_0_0_0_1_3x6
      (any_drop_split _ _ 36 7 c_0_0_0_0_0_1_3x7
      (any_drop_split _ _ 43 2 c_0_0_0_0_0_1_3x8
      (any_drop_split _ _ 45 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 3] 45 3 n_0_0_0_0_0_1_3_45)
      (any_drop_split _ _ 46 4 c_0_0_0_0_0_1_3x10
      (any_drop_split _ _ 50 3 c_0_0_0_0_0_1_3x11
      (any_drop_split _ _ 53 5 c_0_0_0_0_0_1_3x12
      (any_drop_split _ _ 58 4 c_0_0_0_0_0_1_3x13
      (any_drop_split _ _ 62 4 c_0_0_0_0_0_1_3x14
      (c_0_0_0_0_0_1_3x15))))))))))))))))

theorem c_0_0_0_0_0_1_4x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 2).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 5).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 9).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 12).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 14).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 17).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 20).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 24).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 25).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 27).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 31).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 36).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_4x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_4 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 4]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 4] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_1_4x0
      (any_drop_split _ _ 2 3 c_0_0_0_0_0_1_4x1
      (any_drop_split _ _ 5 4 c_0_0_0_0_0_1_4x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_0_1_4x3
      (any_drop_split _ _ 12 2 c_0_0_0_0_0_1_4x4
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_1_4x5
      (any_drop_split _ _ 17 3 c_0_0_0_0_0_1_4x6
      (any_drop_split _ _ 20 4 c_0_0_0_0_0_1_4x7
      (any_drop_split _ _ 24 1 c_0_0_0_0_0_1_4x8
      (any_drop_split _ _ 25 2 c_0_0_0_0_0_1_4x9
      (any_drop_split _ _ 27 4 c_0_0_0_0_0_1_4x10
      (any_drop_split _ _ 31 4 c_0_0_0_0_0_1_4x11
      (any_drop_split _ _ 35 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 4] 35 3 n_0_0_0_0_0_1_4_35)
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_1_4x13
      (c_0_0_0_0_0_1_4x14)))))))))))))))

theorem c_0_0_0_0_0_1_6x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 4).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 8).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 16).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 19).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 21).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 25).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 32).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 39).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 44).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 48).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 52).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 57).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 60).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 63).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 65).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 68).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 73).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 77).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 81).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 84).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 87).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_6x23 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_6 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 6]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 6] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_1_6x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_0_1_6x1
      (any_drop_split _ _ 8 5 c_0_0_0_0_0_1_6x2
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_1_6x3
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_1_6x4
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_1_6x5
      (any_drop_split _ _ 21 4 c_0_0_0_0_0_1_6x6
      (any_drop_split _ _ 25 7 c_0_0_0_0_0_1_6x7
      (any_drop_split _ _ 32 7 c_0_0_0_0_0_1_6x8
      (any_drop_split _ _ 39 5 c_0_0_0_0_0_1_6x9
      (any_drop_split _ _ 44 4 c_0_0_0_0_0_1_6x10
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_1_6x11
      (any_drop_split _ _ 52 5 c_0_0_0_0_0_1_6x12
      (any_drop_split _ _ 57 3 c_0_0_0_0_0_1_6x13
      (any_drop_split _ _ 60 3 c_0_0_0_0_0_1_6x14
      (any_drop_split _ _ 63 2 c_0_0_0_0_0_1_6x15
      (any_drop_split _ _ 65 3 c_0_0_0_0_0_1_6x16
      (any_drop_split _ _ 68 5 c_0_0_0_0_0_1_6x17
      (any_drop_split _ _ 73 4 c_0_0_0_0_0_1_6x18
      (any_drop_split _ _ 77 4 c_0_0_0_0_0_1_6x19
      (any_drop_split _ _ 81 3 c_0_0_0_0_0_1_6x20
      (any_drop_split _ _ 84 3 c_0_0_0_0_0_1_6x21
      (any_drop_split _ _ 87 3 c_0_0_0_0_0_1_6x22
      (c_0_0_0_0_0_1_6x23))))))))))))))))))))))))

theorem c_0_0_0_0_0_2_6x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 0).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 8).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 14).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 20).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 27).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 40).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 47).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 53).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 61).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 66).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 73).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 80).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 86).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_6x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_6 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 6]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 6] 3
    (any_drop_split _ _ 0 8 c_0_0_0_0_0_2_6x0
      (any_drop_split _ _ 8 6 c_0_0_0_0_0_2_6x1
      (any_drop_split _ _ 14 6 c_0_0_0_0_0_2_6x2
      (any_drop_split _ _ 20 7 c_0_0_0_0_0_2_6x3
      (any_drop_split _ _ 27 8 c_0_0_0_0_0_2_6x4
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_2_6x5
      (any_drop_split _ _ 40 7 c_0_0_0_0_0_2_6x6
      (any_drop_split _ _ 47 6 c_0_0_0_0_0_2_6x7
      (any_drop_split _ _ 53 8 c_0_0_0_0_0_2_6x8
      (any_drop_split _ _ 61 5 c_0_0_0_0_0_2_6x9
      (any_drop_split _ _ 66 7 c_0_0_0_0_0_2_6x10
      (any_drop_split _ _ 73 7 c_0_0_0_0_0_2_6x11
      (any_drop_split _ _ 80 6 c_0_0_0_0_0_2_6x12
      (any_drop_split _ _ 86 4 c_0_0_0_0_0_2_6x13
      (c_0_0_0_0_0_2_6x14)))))))))))))))

theorem c_0_0_0_0_0_3_11x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 11])).drop 0).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_11x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 11])).drop 6).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_11x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 11])).drop 15).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_11x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 11])).drop 21).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_11x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 11])).drop 29).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_11x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 11])).drop 35).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_11x6 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 11])).drop 42).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_11 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 11]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 11] 3
    (any_drop_split _ _ 0 6 c_0_0_0_0_0_3_11x0
      (any_drop_split _ _ 6 9 c_0_0_0_0_0_3_11x1
      (any_drop_split _ _ 15 6 c_0_0_0_0_0_3_11x2
      (any_drop_split _ _ 21 8 c_0_0_0_0_0_3_11x3
      (any_drop_split _ _ 29 6 c_0_0_0_0_0_3_11x4
      (any_drop_split _ _ 35 7 c_0_0_0_0_0_3_11x5
      (c_0_0_0_0_0_3_11x6)))))))

theorem c_0_0_0_0_0_3_2x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 4).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 9).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 13).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 18).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 23).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 26).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 31).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 40).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 45).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 49).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 56).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 62).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_2x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 68).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_3_2 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2])).drop 70).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_2 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 2]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 2] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_3_2x0
      (any_drop_split _ _ 4 5 c_0_0_0_0_0_3_2x1
      (any_drop_split _ _ 9 4 c_0_0_0_0_0_3_2x2
      (any_drop_split _ _ 13 5 c_0_0_0_0_0_3_2x3
      (any_drop_split _ _ 18 5 c_0_0_0_0_0_3_2x4
      (any_drop_split _ _ 23 3 c_0_0_0_0_0_3_2x5
      (any_drop_split _ _ 26 5 c_0_0_0_0_0_3_2x6
      (any_drop_split _ _ 31 4 c_0_0_0_0_0_3_2x7
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_3_2x8
      (any_drop_split _ _ 40 5 c_0_0_0_0_0_3_2x9
      (any_drop_split _ _ 45 4 c_0_0_0_0_0_3_2x10
      (any_drop_split _ _ 49 7 c_0_0_0_0_0_3_2x11
      (any_drop_split _ _ 56 6 c_0_0_0_0_0_3_2x12
      (any_drop_split _ _ 62 6 c_0_0_0_0_0_3_2x13
      (any_drop_split _ _ 68 1 c_0_0_0_0_0_3_2x14
      (any_drop_split _ _ 69 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 2] 69 3 n_0_0_0_0_0_3_2_69)
      (t_0_0_0_0_0_3_2)))))))))))))))))

theorem c_0_0_0_0_0_4_5x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 2).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 7).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 11).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 14).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 16).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 20).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 25).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 28).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 31).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 37).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 39).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_5x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_5 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 5]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 5] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_4_5x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_4_5x1
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_4_5x2
      (any_drop_split _ _ 7 4 c_0_0_0_0_0_4_5x3
      (any_drop_split _ _ 11 3 c_0_0_0_0_0_4_5x4
      (any_drop_split _ _ 14 2 c_0_0_0_0_0_4_5x5
      (any_drop_split _ _ 16 4 c_0_0_0_0_0_4_5x6
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_4_5x7
      (any_drop_split _ _ 25 3 c_0_0_0_0_0_4_5x8
      (any_drop_split _ _ 28 3 c_0_0_0_0_0_4_5x9
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_4_5x10
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_4_5x11
      (any_drop_split _ _ 37 1 c_0_0_0_0_0_4_5x12
      (any_drop_split _ _ 38 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 4, 5] 38 3 n_0_0_0_0_0_4_5_38)
      (any_drop_split _ _ 39 2 c_0_0_0_0_0_4_5x14
      (c_0_0_0_0_0_4_5x15))))))))))))))))

end Zeros4

end PlaneGram

end Conway99
