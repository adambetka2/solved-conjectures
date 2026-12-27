module

public import Conway99.PlaneSearch.Zeros4D

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros4

open GramSearch

theorem c_0_0_0_0_0_1_13_15x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13, 15])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13_15x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13, 15])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13_15x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13, 15])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_13_15 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13, 15]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 13, 15] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_1_13_15x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_1_13_15x1
      (c_0_0_0_0_0_1_13_15x2)))

theorem c_0_0_0_0_0_1_14_41x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14, 41])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14_41x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14, 41])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_14_41 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14, 41]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 14, 41] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_1_14_41x0
      (c_0_0_0_0_0_1_14_41x1))

theorem c_0_0_0_0_0_2_1_88x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1, 88])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1_88x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1, 88])).drop 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_1_88 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1, 88]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 1, 88] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_1_88x0
      (c_0_0_0_0_0_2_1_88x1))

theorem c_0_0_0_0_0_2_8_15x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8, 15])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8_15x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8, 15])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8_15x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8, 15])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_8_15 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8, 15]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 8, 15] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_2_8_15x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_2_8_15x1
      (c_0_0_0_0_0_2_8_15x2)))

theorem c_0_0_0_0_0_3_0_3x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0, 3])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0_3x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0, 3])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0_3x2 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0, 3])).drop 26).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0_3x3 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0, 3])).drop 39).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_0_3 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0, 3]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 0, 3] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_0_3x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_0_3x1
      (any_drop_split _ _ 26 13 c_0_0_0_0_0_3_0_3x2
      (c_0_0_0_0_0_3_0_3x3))))

theorem c_0_0_0_0_0_3_1_68x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1, 68])).drop 0).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1_68x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1, 68])).drop 13).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1_68x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1, 68])).drop 26).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_1_68 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1, 68]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 1, 68] 2
    (any_drop_split _ _ 0 13 c_0_0_0_0_0_3_1_68x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_0_3_1_68x1
      (c_0_0_0_0_0_3_1_68x2)))

theorem c_0_0_0_0_0_3_7_50x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7, 50])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7_50x1 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7, 50])).drop 12).take 13).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7_50x2 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7, 50])).drop 25).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_7_50 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7, 50]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 7, 50] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_3_7_50x0
      (any_drop_split _ _ 12 13 c_0_0_0_0_0_3_7_50x1
      (c_0_0_0_0_0_3_7_50x2)))

theorem c_0_0_0_0_0_4_7_29x0 :
    (((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7, 29])).drop 0).take 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7_29x1 :
    ((expand (specP 4 7) 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7, 29])).drop 12).any (dfsOpt (specP 4 7) 2 9) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_7_29 :
    dfsOpt (specP 4 7) 3 8 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7, 29]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 7, 29] 2
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_4_7_29x0
      (c_0_0_0_0_0_4_7_29x1))

theorem c_0_0_0_0_0_0_0x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 3).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 5).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 8).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 11).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 14).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 16).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 19).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 21).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 24).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 27).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 32).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 35).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 40).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 43).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 47).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 49).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 52).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 56).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 61).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 65).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 69).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 73).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 78).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x24 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 82).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x25 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 84).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x26 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 86).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_0x27 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0])).drop 88).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_0 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 0]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 0] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0_0x0
      (any_drop_split _ _ 3 2 c_0_0_0_0_0_0_0x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_0_0_0x2
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_0_0x3
      (any_drop_split _ _ 11 3 c_0_0_0_0_0_0_0x4
      (any_drop_split _ _ 14 2 c_0_0_0_0_0_0_0x5
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_0_0x6
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_0_0x7
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_0_0x8
      (any_drop_split _ _ 24 3 c_0_0_0_0_0_0_0x9
      (any_drop_split _ _ 27 5 c_0_0_0_0_0_0_0x10
      (any_drop_split _ _ 32 3 c_0_0_0_0_0_0_0x11
      (any_drop_split _ _ 35 5 c_0_0_0_0_0_0_0x12
      (any_drop_split _ _ 40 3 c_0_0_0_0_0_0_0x13
      (any_drop_split _ _ 43 4 c_0_0_0_0_0_0_0x14
      (any_drop_split _ _ 47 2 c_0_0_0_0_0_0_0x15
      (any_drop_split _ _ 49 3 c_0_0_0_0_0_0_0x16
      (any_drop_split _ _ 52 4 c_0_0_0_0_0_0_0x17
      (any_drop_split _ _ 56 5 c_0_0_0_0_0_0_0x18
      (any_drop_split _ _ 61 4 c_0_0_0_0_0_0_0x19
      (any_drop_split _ _ 65 4 c_0_0_0_0_0_0_0x20
      (any_drop_split _ _ 69 4 c_0_0_0_0_0_0_0x21
      (any_drop_split _ _ 73 5 c_0_0_0_0_0_0_0x22
      (any_drop_split _ _ 78 4 c_0_0_0_0_0_0_0x23
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_0_0x24
      (any_drop_split _ _ 84 2 c_0_0_0_0_0_0_0x25
      (any_drop_split _ _ 86 2 c_0_0_0_0_0_0_0x26
      (c_0_0_0_0_0_0_0x27))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_0_12x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 5).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 8).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 13).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 16).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 19).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 21).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 24).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 37).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 42).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 45).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 48).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 51).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 54).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 57).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 60).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 65).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 68).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 73).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 80).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 83).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 86).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0_12x24 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12])).drop 90).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0_12 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 0, 12]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 0, 12] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_0_12x0
      (any_drop_split _ _ 5 3 c_0_0_0_0_0_0_12x1
      (any_drop_split _ _ 8 5 c_0_0_0_0_0_0_12x2
      (any_drop_split _ _ 13 3 c_0_0_0_0_0_0_12x3
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_0_12x4
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_0_12x5
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_0_12x6
      (any_drop_split _ _ 24 6 c_0_0_0_0_0_0_12x7
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_0_12x8
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_0_12x9
      (any_drop_split _ _ 37 5 c_0_0_0_0_0_0_12x10
      (any_drop_split _ _ 42 3 c_0_0_0_0_0_0_12x11
      (any_drop_split _ _ 45 3 c_0_0_0_0_0_0_12x12
      (any_drop_split _ _ 48 3 c_0_0_0_0_0_0_12x13
      (any_drop_split _ _ 51 3 c_0_0_0_0_0_0_12x14
      (any_drop_split _ _ 54 3 c_0_0_0_0_0_0_12x15
      (any_drop_split _ _ 57 3 c_0_0_0_0_0_0_12x16
      (any_drop_split _ _ 60 5 c_0_0_0_0_0_0_12x17
      (any_drop_split _ _ 65 3 c_0_0_0_0_0_0_12x18
      (any_drop_split _ _ 68 5 c_0_0_0_0_0_0_12x19
      (any_drop_split _ _ 73 7 c_0_0_0_0_0_0_12x20
      (any_drop_split _ _ 80 3 c_0_0_0_0_0_0_12x21
      (any_drop_split _ _ 83 3 c_0_0_0_0_0_0_12x22
      (any_drop_split _ _ 86 4 c_0_0_0_0_0_0_12x23
      (c_0_0_0_0_0_0_12x24)))))))))))))))))))))))))

theorem c_0_0_0_0_0_1_13x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 5).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 10).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 16).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 22).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 27).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 32).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 37).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 43).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 47).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 51).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 55).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 61).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_13x14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13])).drop 65).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_13 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 13]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 13] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_1_13x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_0_1_13x1
      (any_drop_split _ _ 10 5 c_0_0_0_0_0_1_13x2
      (any_drop_split _ _ 15 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 13] 15 3 n_0_0_0_0_0_1_13_15)
      (any_drop_split _ _ 16 6 c_0_0_0_0_0_1_13x4
      (any_drop_split _ _ 22 5 c_0_0_0_0_0_1_13x5
      (any_drop_split _ _ 27 5 c_0_0_0_0_0_1_13x6
      (any_drop_split _ _ 32 5 c_0_0_0_0_0_1_13x7
      (any_drop_split _ _ 37 6 c_0_0_0_0_0_1_13x8
      (any_drop_split _ _ 43 4 c_0_0_0_0_0_1_13x9
      (any_drop_split _ _ 47 4 c_0_0_0_0_0_1_13x10
      (any_drop_split _ _ 51 4 c_0_0_0_0_0_1_13x11
      (any_drop_split _ _ 55 6 c_0_0_0_0_0_1_13x12
      (any_drop_split _ _ 61 4 c_0_0_0_0_0_1_13x13
      (c_0_0_0_0_0_1_13x14)))))))))))))))

theorem c_0_0_0_0_0_1_14x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 4).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 7).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 9).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 12).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 14).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 17).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 19).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 20).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 23).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 26).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 28).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 34).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_1_14x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 37).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_1_14 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14])).drop 42).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_1_14 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 1, 14]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 1, 14] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_1_14x0
      (any_drop_split _ _ 4 3 c_0_0_0_0_0_1_14x1
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_1_14x2
      (any_drop_split _ _ 9 3 c_0_0_0_0_0_1_14x3
      (any_drop_split _ _ 12 2 c_0_0_0_0_0_1_14x4
      (any_drop_split _ _ 14 3 c_0_0_0_0_0_1_14x5
      (any_drop_split _ _ 17 2 c_0_0_0_0_0_1_14x6
      (any_drop_split _ _ 19 1 c_0_0_0_0_0_1_14x7
      (any_drop_split _ _ 20 3 c_0_0_0_0_0_1_14x8
      (any_drop_split _ _ 23 3 c_0_0_0_0_0_1_14x9
      (any_drop_split _ _ 26 2 c_0_0_0_0_0_1_14x10
      (any_drop_split _ _ 28 6 c_0_0_0_0_0_1_14x11
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_1_14x12
      (any_drop_split _ _ 37 4 c_0_0_0_0_0_1_14x13
      (any_drop_split _ _ 41 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 1, 14] 41 3 n_0_0_0_0_0_1_14_41)
      (t_0_0_0_0_0_1_14))))))))))))))))

theorem c_0_0_0_0_0_2_1x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 0).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 4).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 8).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 12).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 15).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 18).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 21).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 24).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 34).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 36).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 39).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 43).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 44).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 48).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 53).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x16 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 58).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x17 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 61).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x18 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 63).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x19 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 65).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x20 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 70).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x21 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 74).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x22 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 79).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x23 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 85).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_1x25 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1])).drop 89).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_1 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 1]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 1] 3
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_2_1x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_0_2_1x1
      (any_drop_split _ _ 8 4 c_0_0_0_0_0_2_1x2
      (any_drop_split _ _ 12 3 c_0_0_0_0_0_2_1x3
      (any_drop_split _ _ 15 3 c_0_0_0_0_0_2_1x4
      (any_drop_split _ _ 18 3 c_0_0_0_0_0_2_1x5
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_2_1x6
      (any_drop_split _ _ 24 6 c_0_0_0_0_0_2_1x7
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_2_1x8
      (any_drop_split _ _ 34 2 c_0_0_0_0_0_2_1x9
      (any_drop_split _ _ 36 3 c_0_0_0_0_0_2_1x10
      (any_drop_split _ _ 39 4 c_0_0_0_0_0_2_1x11
      (any_drop_split _ _ 43 1 c_0_0_0_0_0_2_1x12
      (any_drop_split _ _ 44 4 c_0_0_0_0_0_2_1x13
      (any_drop_split _ _ 48 5 c_0_0_0_0_0_2_1x14
      (any_drop_split _ _ 53 5 c_0_0_0_0_0_2_1x15
      (any_drop_split _ _ 58 3 c_0_0_0_0_0_2_1x16
      (any_drop_split _ _ 61 2 c_0_0_0_0_0_2_1x17
      (any_drop_split _ _ 63 2 c_0_0_0_0_0_2_1x18
      (any_drop_split _ _ 65 5 c_0_0_0_0_0_2_1x19
      (any_drop_split _ _ 70 4 c_0_0_0_0_0_2_1x20
      (any_drop_split _ _ 74 5 c_0_0_0_0_0_2_1x21
      (any_drop_split _ _ 79 6 c_0_0_0_0_0_2_1x22
      (any_drop_split _ _ 85 3 c_0_0_0_0_0_2_1x23
      (any_drop_split _ _ 88 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 1] 88 3 n_0_0_0_0_0_2_1_88)
      (c_0_0_0_0_0_2_1x25))))))))))))))))))))))))))

theorem c_0_0_0_0_0_2_8x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 0).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 5).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 10).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 16).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 21).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 27).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 33).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 37).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 43).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 48).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 52).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 58).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_2_8x13 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8])).drop 64).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_2_8 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 2, 8]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 2, 8] 3
    (any_drop_split _ _ 0 5 c_0_0_0_0_0_2_8x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_0_2_8x1
      (any_drop_split _ _ 10 5 c_0_0_0_0_0_2_8x2
      (any_drop_split _ _ 15 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 2, 8] 15 3 n_0_0_0_0_0_2_8_15)
      (any_drop_split _ _ 16 5 c_0_0_0_0_0_2_8x4
      (any_drop_split _ _ 21 6 c_0_0_0_0_0_2_8x5
      (any_drop_split _ _ 27 6 c_0_0_0_0_0_2_8x6
      (any_drop_split _ _ 33 4 c_0_0_0_0_0_2_8x7
      (any_drop_split _ _ 37 6 c_0_0_0_0_0_2_8x8
      (any_drop_split _ _ 43 5 c_0_0_0_0_0_2_8x9
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_2_8x10
      (any_drop_split _ _ 52 6 c_0_0_0_0_0_2_8x11
      (any_drop_split _ _ 58 6 c_0_0_0_0_0_2_8x12
      (c_0_0_0_0_0_2_8x13))))))))))))))

theorem c_0_0_0_0_0_3_0x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 4).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 10).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 13).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 17).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 23).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 27).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 32).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 35).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 39).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 45).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 49).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 54).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 59).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x15 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 63).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_0x16 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0])).drop 64).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_0 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 0]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 0] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_3_0x0
      (any_drop_split _ _ 3 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 0] 3 3 n_0_0_0_0_0_3_0_3)
      (any_drop_split _ _ 4 6 c_0_0_0_0_0_3_0x2
      (any_drop_split _ _ 10 3 c_0_0_0_0_0_3_0x3
      (any_drop_split _ _ 13 4 c_0_0_0_0_0_3_0x4
      (any_drop_split _ _ 17 6 c_0_0_0_0_0_3_0x5
      (any_drop_split _ _ 23 4 c_0_0_0_0_0_3_0x6
      (any_drop_split _ _ 27 5 c_0_0_0_0_0_3_0x7
      (any_drop_split _ _ 32 3 c_0_0_0_0_0_3_0x8
      (any_drop_split _ _ 35 4 c_0_0_0_0_0_3_0x9
      (any_drop_split _ _ 39 6 c_0_0_0_0_0_3_0x10
      (any_drop_split _ _ 45 4 c_0_0_0_0_0_3_0x11
      (any_drop_split _ _ 49 5 c_0_0_0_0_0_3_0x12
      (any_drop_split _ _ 54 5 c_0_0_0_0_0_3_0x13
      (any_drop_split _ _ 59 4 c_0_0_0_0_0_3_0x14
      (any_drop_split _ _ 63 1 c_0_0_0_0_0_3_0x15
      (c_0_0_0_0_0_3_0x16)))))))))))))))))

theorem c_0_0_0_0_0_3_1x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 0).take 7).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 7).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 11).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 15).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 19).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 23).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 26).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 31).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 36).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 41).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 46).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 52).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 60).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_1x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 65).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem t_0_0_0_0_0_3_1 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1])).drop 69).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_1 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 1]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 1] 3
    (any_drop_split _ _ 0 7 c_0_0_0_0_0_3_1x0
      (any_drop_split _ _ 7 4 c_0_0_0_0_0_3_1x1
      (any_drop_split _ _ 11 4 c_0_0_0_0_0_3_1x2
      (any_drop_split _ _ 15 4 c_0_0_0_0_0_3_1x3
      (any_drop_split _ _ 19 4 c_0_0_0_0_0_3_1x4
      (any_drop_split _ _ 23 3 c_0_0_0_0_0_3_1x5
      (any_drop_split _ _ 26 5 c_0_0_0_0_0_3_1x6
      (any_drop_split _ _ 31 5 c_0_0_0_0_0_3_1x7
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_3_1x8
      (any_drop_split _ _ 41 5 c_0_0_0_0_0_3_1x9
      (any_drop_split _ _ 46 6 c_0_0_0_0_0_3_1x10
      (any_drop_split _ _ 52 8 c_0_0_0_0_0_3_1x11
      (any_drop_split _ _ 60 5 c_0_0_0_0_0_3_1x12
      (any_drop_split _ _ 65 3 c_0_0_0_0_0_3_1x13
      (any_drop_split _ _ 68 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 1] 68 3 n_0_0_0_0_0_3_1_68)
      (t_0_0_0_0_0_3_1))))))))))))))))

theorem c_0_0_0_0_0_3_14x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 14])).drop 0).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_14x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 14])).drop 8).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_14x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 14])).drop 14).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_14x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 14])).drop 20).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_14x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 14])).drop 25).take 8).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_14x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 14])).drop 33).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_14x6 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 14])).drop 42).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_14 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 14]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 14] 3
    (any_drop_split _ _ 0 8 c_0_0_0_0_0_3_14x0
      (any_drop_split _ _ 8 6 c_0_0_0_0_0_3_14x1
      (any_drop_split _ _ 14 6 c_0_0_0_0_0_3_14x2
      (any_drop_split _ _ 20 5 c_0_0_0_0_0_3_14x3
      (any_drop_split _ _ 25 8 c_0_0_0_0_0_3_14x4
      (any_drop_split _ _ 33 9 c_0_0_0_0_0_3_14x5
      (c_0_0_0_0_0_3_14x6)))))))

theorem c_0_0_0_0_0_3_7x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 3).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 7).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 11).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 17).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 22).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 26).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 34).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 39).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x10 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 44).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 48).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_3_7x13 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7])).drop 51).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_3_7 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 3, 7]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 3, 7] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_3_7x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_3_7x1
      (any_drop_split _ _ 7 4 c_0_0_0_0_0_3_7x2
      (any_drop_split _ _ 11 6 c_0_0_0_0_0_3_7x3
      (any_drop_split _ _ 17 5 c_0_0_0_0_0_3_7x4
      (any_drop_split _ _ 22 4 c_0_0_0_0_0_3_7x5
      (any_drop_split _ _ 26 4 c_0_0_0_0_0_3_7x6
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_3_7x7
      (any_drop_split _ _ 34 5 c_0_0_0_0_0_3_7x8
      (any_drop_split _ _ 39 5 c_0_0_0_0_0_3_7x9
      (any_drop_split _ _ 44 4 c_0_0_0_0_0_3_7x10
      (any_drop_split _ _ 48 2 c_0_0_0_0_0_3_7x11
      (any_drop_split _ _ 50 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 3, 7] 50 3 n_0_0_0_0_0_3_7_50)
      (c_0_0_0_0_0_3_7x13))))))))))))))

theorem c_0_0_0_0_0_4_4x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4])).drop 0).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_4x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4])).drop 3).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_4x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4])).drop 8).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_4x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4])).drop 17).take 6).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_4x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4])).drop 23).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_4x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4])).drop 27).take 9).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_4x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4])).drop 36).take 5).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_4x7 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_4 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 4]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 4] 3
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_4_4x0
      (any_drop_split _ _ 3 5 c_0_0_0_0_0_4_4x1
      (any_drop_split _ _ 8 9 c_0_0_0_0_0_4_4x2
      (any_drop_split _ _ 17 6 c_0_0_0_0_0_4_4x3
      (any_drop_split _ _ 23 4 c_0_0_0_0_0_4_4x4
      (any_drop_split _ _ 27 9 c_0_0_0_0_0_4_4x5
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_4_4x6
      (c_0_0_0_0_0_4_4x7))))))))

theorem c_0_0_0_0_0_4_7x0 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 0).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x1 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 2).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x2 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 4).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x3 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 6).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x4 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 10).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x5 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 13).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x6 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 17).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x7 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 21).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x8 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 25).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x9 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 28).take 1).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x11 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 30).take 4).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x12 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 34).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x13 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 36).take 3).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x14 :
    (((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 39).take 2).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_4_7x15 :
    ((expand (specP 4 7) 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7])).drop 41).any (dfsOpt (specP 4 7) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_4_7 :
    dfsOpt (specP 4 7) 4 7 (nodeAt (specP 4 7) [0, 0, 0, 0, 0, 4, 7]) = false :=
  node_of_kids (specP 4 7) [0, 0, 0, 0, 0, 4, 7] 3
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_4_7x0
      (any_drop_split _ _ 2 2 c_0_0_0_0_0_4_7x1
      (any_drop_split _ _ 4 2 c_0_0_0_0_0_4_7x2
      (any_drop_split _ _ 6 4 c_0_0_0_0_0_4_7x3
      (any_drop_split _ _ 10 3 c_0_0_0_0_0_4_7x4
      (any_drop_split _ _ 13 4 c_0_0_0_0_0_4_7x5
      (any_drop_split _ _ 17 4 c_0_0_0_0_0_4_7x6
      (any_drop_split _ _ 21 4 c_0_0_0_0_0_4_7x7
      (any_drop_split _ _ 25 3 c_0_0_0_0_0_4_7x8
      (any_drop_split _ _ 28 1 c_0_0_0_0_0_4_7x9
      (any_drop_split _ _ 29 1 (heavy_step (specP 4 7) [0, 0, 0, 0, 0, 4, 7] 29 3 n_0_0_0_0_0_4_7_29)
      (any_drop_split _ _ 30 4 c_0_0_0_0_0_4_7x11
      (any_drop_split _ _ 34 2 c_0_0_0_0_0_4_7x12
      (any_drop_split _ _ 36 3 c_0_0_0_0_0_4_7x13
      (any_drop_split _ _ 39 2 c_0_0_0_0_0_4_7x14
      (c_0_0_0_0_0_4_7x15))))))))))))))))

end Zeros4

end PlaneGram

end Conway99
