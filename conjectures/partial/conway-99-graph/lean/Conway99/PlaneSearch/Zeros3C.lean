module

public import Conway99.PlaneSearch.Zeros3A

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros3

open GramSearch

theorem c_0_0_0_0_0_11_84x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11, 84])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11_84x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11, 84])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11_84x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11, 84])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_11_84 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11, 84]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 11, 84] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_11_84x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_0_11_84x1
      (c_0_0_0_0_0_11_84x2)))

theorem c_0_0_0_0_0_19_25x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19, 25])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19_25x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19, 25])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19_25x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19, 25])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_19_25 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19, 25]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 19, 25] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_0_19_25x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_0_19_25x1
      (c_0_0_0_0_0_19_25x2)))

theorem c_0_0_0_0_0_19_3x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19, 3])).drop 0).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19_3x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19, 3])).drop 11).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19_3x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19, 3])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_19_3 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19, 3]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 19, 3] 3
    (any_drop_split _ _ 0 11 c_0_0_0_0_0_19_3x0
      (any_drop_split _ _ 11 12 c_0_0_0_0_0_19_3x1
      (c_0_0_0_0_0_19_3x2)))

theorem c_0_0_0_0_0_20_24x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20, 24])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20_24x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20, 24])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_0_20_24 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20, 24]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 20, 24] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_0_20_24x0
      (c_0_0_0_0_0_20_24x1))

theorem c_0_0_0_0_1_13_15x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13, 15])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13_15x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13, 15])).drop 13).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13_15x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13, 15])).drop 26).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13_15x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13, 15])).drop 38).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_1_13_15 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13, 15]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 13, 15] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_1_13_15x0
      (any_drop_split _ _ 13 13 c_0_0_0_0_1_13_15x1
      (any_drop_split _ _ 26 12 c_0_0_0_0_1_13_15x2
      (c_0_0_0_0_1_13_15x3))))

theorem c_0_0_0_0_2_8_15x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8, 15])).drop 0).take 13).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8_15x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8, 15])).drop 13).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8_15x2 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8, 15])).drop 25).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8_15x3 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8, 15])).drop 37).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_2_8_15 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8, 15]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 8, 15] 3
    (any_drop_split _ _ 0 13 c_0_0_0_0_2_8_15x0
      (any_drop_split _ _ 13 12 c_0_0_0_0_2_8_15x1
      (any_drop_split _ _ 25 12 c_0_0_0_0_2_8_15x2
      (c_0_0_0_0_2_8_15x3))))

theorem c_0_0_0_0_4_3_7x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3, 7])).drop 0).take 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3_7x1 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3, 7])).drop 10).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_4_3_7 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3, 7]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 3, 7] 3
    (any_drop_split _ _ 0 10 c_0_0_0_0_4_3_7x0
      (c_0_0_0_0_4_3_7x1))

theorem c_0_0_0_0_4_8_0x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8, 0])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8_0x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8, 0])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8_0x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8, 0])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_4_8_0 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8, 0]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 8, 0] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_4_8_0x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_4_8_0x1
      (c_0_0_0_0_4_8_0x2)))

theorem c_0_0_0_0_4_8_33x0 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8, 33])).drop 0).take 12).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8_33x1 :
    (((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8, 33])).drop 12).take 11).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8_33x2 :
    ((expand (specP 3 6) 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8, 33])).drop 23).any (dfsOpt (specP 3 6) 3 8) = false := by
  decide +kernel

theorem n_0_0_0_0_4_8_33 :
    dfsOpt (specP 3 6) 4 7 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8, 33]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 8, 33] 3
    (any_drop_split _ _ 0 12 c_0_0_0_0_4_8_33x0
      (any_drop_split _ _ 12 11 c_0_0_0_0_4_8_33x1
      (c_0_0_0_0_4_8_33x2)))

theorem c_0_0_0_0_0_0x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 3).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 5).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 8).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 11).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 14).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 16).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 21).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 24).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 26).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 34).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 39).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 42).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 45).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 48).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 49).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 52).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 56).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 61).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 65).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 69).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 73).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 78).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x25 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 82).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 84).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x27 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 86).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x28 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0])).drop 88).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 0]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0x0
      (any_drop_split _ _ 3 2 c_0_0_0_0_0_0x1
      (any_drop_split _ _ 5 3 c_0_0_0_0_0_0x2
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_0x3
      (any_drop_split _ _ 11 3 c_0_0_0_0_0_0x4
      (any_drop_split _ _ 14 2 c_0_0_0_0_0_0x5
      (any_drop_split _ _ 16 3 c_0_0_0_0_0_0x6
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_0x7
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_0x8
      (any_drop_split _ _ 24 2 c_0_0_0_0_0_0x9
      (any_drop_split _ _ 26 5 c_0_0_0_0_0_0x10
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_0x11
      (any_drop_split _ _ 34 5 c_0_0_0_0_0_0x12
      (any_drop_split _ _ 39 3 c_0_0_0_0_0_0x13
      (any_drop_split _ _ 42 3 c_0_0_0_0_0_0x14
      (any_drop_split _ _ 45 3 c_0_0_0_0_0_0x15
      (any_drop_split _ _ 48 1 c_0_0_0_0_0_0x16
      (any_drop_split _ _ 49 3 c_0_0_0_0_0_0x17
      (any_drop_split _ _ 52 4 c_0_0_0_0_0_0x18
      (any_drop_split _ _ 56 5 c_0_0_0_0_0_0x19
      (any_drop_split _ _ 61 4 c_0_0_0_0_0_0x20
      (any_drop_split _ _ 65 4 c_0_0_0_0_0_0x21
      (any_drop_split _ _ 69 4 c_0_0_0_0_0_0x22
      (any_drop_split _ _ 73 5 c_0_0_0_0_0_0x23
      (any_drop_split _ _ 78 4 c_0_0_0_0_0_0x24
      (any_drop_split _ _ 82 2 c_0_0_0_0_0_0x25
      (any_drop_split _ _ 84 2 c_0_0_0_0_0_0x26
      (any_drop_split _ _ 86 2 c_0_0_0_0_0_0x27
      (c_0_0_0_0_0_0x28)))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_11x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 3).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 8).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 12).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 14).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 18).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 20).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 22).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 24).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 30).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 32).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 34).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 36).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 38).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 42).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 44).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 48).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 52).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 55).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 58).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 61).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 65).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 68).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 73).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 79).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x26 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 85).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_11x27 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11])).drop 88).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_11 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 11]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 11] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_11x0
      (any_drop_split _ _ 3 5 c_0_0_0_0_0_11x1
      (any_drop_split _ _ 8 4 c_0_0_0_0_0_11x2
      (any_drop_split _ _ 12 2 c_0_0_0_0_0_11x3
      (any_drop_split _ _ 14 4 c_0_0_0_0_0_11x4
      (any_drop_split _ _ 18 2 c_0_0_0_0_0_11x5
      (any_drop_split _ _ 20 2 c_0_0_0_0_0_11x6
      (any_drop_split _ _ 22 2 c_0_0_0_0_0_11x7
      (any_drop_split _ _ 24 6 c_0_0_0_0_0_11x8
      (any_drop_split _ _ 30 2 c_0_0_0_0_0_11x9
      (any_drop_split _ _ 32 2 c_0_0_0_0_0_11x10
      (any_drop_split _ _ 34 2 c_0_0_0_0_0_11x11
      (any_drop_split _ _ 36 2 c_0_0_0_0_0_11x12
      (any_drop_split _ _ 38 4 c_0_0_0_0_0_11x13
      (any_drop_split _ _ 42 2 c_0_0_0_0_0_11x14
      (any_drop_split _ _ 44 4 c_0_0_0_0_0_11x15
      (any_drop_split _ _ 48 4 c_0_0_0_0_0_11x16
      (any_drop_split _ _ 52 3 c_0_0_0_0_0_11x17
      (any_drop_split _ _ 55 3 c_0_0_0_0_0_11x18
      (any_drop_split _ _ 58 3 c_0_0_0_0_0_11x19
      (any_drop_split _ _ 61 4 c_0_0_0_0_0_11x20
      (any_drop_split _ _ 65 3 c_0_0_0_0_0_11x21
      (any_drop_split _ _ 68 5 c_0_0_0_0_0_11x22
      (any_drop_split _ _ 73 6 c_0_0_0_0_0_11x23
      (any_drop_split _ _ 79 5 c_0_0_0_0_0_11x24
      (any_drop_split _ _ 84 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 11] 84 4 n_0_0_0_0_0_11_84)
      (any_drop_split _ _ 85 3 c_0_0_0_0_0_11x26
      (c_0_0_0_0_0_11x27))))))))))))))))))))))))))))

theorem c_0_0_0_0_0_18x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 4).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 10).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 15).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 16).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 21).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 25).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 32).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 39).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 45).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 49).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 51).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_18x12 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18])).drop 57).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_18 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 18]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 18] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_0_18x0
      (any_drop_split _ _ 4 6 c_0_0_0_0_0_18x1
      (any_drop_split _ _ 10 5 c_0_0_0_0_0_18x2
      (any_drop_split _ _ 15 1 c_0_0_0_0_0_18x3
      (any_drop_split _ _ 16 5 c_0_0_0_0_0_18x4
      (any_drop_split _ _ 21 4 c_0_0_0_0_0_18x5
      (any_drop_split _ _ 25 7 c_0_0_0_0_0_18x6
      (any_drop_split _ _ 32 7 c_0_0_0_0_0_18x7
      (any_drop_split _ _ 39 6 c_0_0_0_0_0_18x8
      (any_drop_split _ _ 45 4 c_0_0_0_0_0_18x9
      (any_drop_split _ _ 49 2 c_0_0_0_0_0_18x10
      (any_drop_split _ _ 51 6 c_0_0_0_0_0_18x11
      (c_0_0_0_0_0_18x12)))))))))))))

theorem c_0_0_0_0_0_19x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 2).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 6).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 7).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 9).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 11).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 13).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 15).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 17).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 21).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 22).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 24).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 26).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 28).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 31).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_19x19 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19])).drop 33).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_19 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 19]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 19] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_0_19x0
      (any_drop_split _ _ 2 1 c_0_0_0_0_0_19x1
      (any_drop_split _ _ 3 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 19] 3 4 n_0_0_0_0_0_19_3)
      (any_drop_split _ _ 4 2 c_0_0_0_0_0_19x3
      (any_drop_split _ _ 6 1 c_0_0_0_0_0_19x4
      (any_drop_split _ _ 7 2 c_0_0_0_0_0_19x5
      (any_drop_split _ _ 9 2 c_0_0_0_0_0_19x6
      (any_drop_split _ _ 11 2 c_0_0_0_0_0_19x7
      (any_drop_split _ _ 13 2 c_0_0_0_0_0_19x8
      (any_drop_split _ _ 15 2 c_0_0_0_0_0_19x9
      (any_drop_split _ _ 17 2 c_0_0_0_0_0_19x10
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_19x11
      (any_drop_split _ _ 21 1 c_0_0_0_0_0_19x12
      (any_drop_split _ _ 22 2 c_0_0_0_0_0_19x13
      (any_drop_split _ _ 24 1 c_0_0_0_0_0_19x14
      (any_drop_split _ _ 25 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 19] 25 4 n_0_0_0_0_0_19_25)
      (any_drop_split _ _ 26 2 c_0_0_0_0_0_19x16
      (any_drop_split _ _ 28 3 c_0_0_0_0_0_19x17
      (any_drop_split _ _ 31 2 c_0_0_0_0_0_19x18
      (c_0_0_0_0_0_19x19))))))))))))))))))))

theorem c_0_0_0_0_0_20x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 3).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 6).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 8).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 11).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 12).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 15).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 19).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 21).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 25).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 29).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 31).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 33).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 36).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_20x15 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_20 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 20]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 20] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_20x0
      (any_drop_split _ _ 3 3 c_0_0_0_0_0_20x1
      (any_drop_split _ _ 6 2 c_0_0_0_0_0_20x2
      (any_drop_split _ _ 8 3 c_0_0_0_0_0_20x3
      (any_drop_split _ _ 11 1 c_0_0_0_0_0_20x4
      (any_drop_split _ _ 12 3 c_0_0_0_0_0_20x5
      (any_drop_split _ _ 15 4 c_0_0_0_0_0_20x6
      (any_drop_split _ _ 19 2 c_0_0_0_0_0_20x7
      (any_drop_split _ _ 21 3 c_0_0_0_0_0_20x8
      (any_drop_split _ _ 24 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 0, 20] 24 4 n_0_0_0_0_0_20_24)
      (any_drop_split _ _ 25 4 c_0_0_0_0_0_20x10
      (any_drop_split _ _ 29 2 c_0_0_0_0_0_20x11
      (any_drop_split _ _ 31 2 c_0_0_0_0_0_20x12
      (any_drop_split _ _ 33 3 c_0_0_0_0_0_20x13
      (any_drop_split _ _ 36 5 c_0_0_0_0_0_20x14
      (c_0_0_0_0_0_20x15))))))))))))))))

theorem c_0_0_0_0_0_21x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 0).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 3).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 7).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 12).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 14).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 19).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 23).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 28).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 30).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 34).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 37).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_21x12 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21])).drop 40).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_21 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 0, 21]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 0, 21] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_21x0
      (any_drop_split _ _ 3 4 c_0_0_0_0_0_21x1
      (any_drop_split _ _ 7 5 c_0_0_0_0_0_21x2
      (any_drop_split _ _ 12 2 c_0_0_0_0_0_21x3
      (any_drop_split _ _ 14 5 c_0_0_0_0_0_21x4
      (any_drop_split _ _ 19 4 c_0_0_0_0_0_21x5
      (any_drop_split _ _ 23 5 c_0_0_0_0_0_21x6
      (any_drop_split _ _ 28 2 c_0_0_0_0_0_21x7
      (any_drop_split _ _ 30 1 c_0_0_0_0_0_21x8
      (any_drop_split _ _ 31 3 c_0_0_0_0_0_21x9
      (any_drop_split _ _ 34 3 c_0_0_0_0_0_21x10
      (any_drop_split _ _ 37 3 c_0_0_0_0_0_21x11
      (c_0_0_0_0_0_21x12)))))))))))))

theorem c_0_0_0_0_1_13x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 5).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 10).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 16).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 22).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 27).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 32).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 37).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 43).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 47).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 51).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 54).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 59).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_1_13x14 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13])).drop 64).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_1_13 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 1, 13]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 1, 13] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_1_13x0
      (any_drop_split _ _ 5 5 c_0_0_0_0_1_13x1
      (any_drop_split _ _ 10 5 c_0_0_0_0_1_13x2
      (any_drop_split _ _ 15 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 1, 13] 15 4 n_0_0_0_0_1_13_15)
      (any_drop_split _ _ 16 6 c_0_0_0_0_1_13x4
      (any_drop_split _ _ 22 5 c_0_0_0_0_1_13x5
      (any_drop_split _ _ 27 5 c_0_0_0_0_1_13x6
      (any_drop_split _ _ 32 5 c_0_0_0_0_1_13x7
      (any_drop_split _ _ 37 6 c_0_0_0_0_1_13x8
      (any_drop_split _ _ 43 4 c_0_0_0_0_1_13x9
      (any_drop_split _ _ 47 4 c_0_0_0_0_1_13x10
      (any_drop_split _ _ 51 3 c_0_0_0_0_1_13x11
      (any_drop_split _ _ 54 5 c_0_0_0_0_1_13x12
      (any_drop_split _ _ 59 5 c_0_0_0_0_1_13x13
      (c_0_0_0_0_1_13x14)))))))))))))))

theorem c_0_0_0_0_2_10x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 0).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 4).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 5).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 9).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 13).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 19).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 22).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 26).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 34).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 38).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 42).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 45).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 48).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 51).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 53).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 56).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x17 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 59).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x18 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 63).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x19 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 65).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x20 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 69).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x21 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 76).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x22 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 83).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x23 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 86).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x24 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 88).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_10x25 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10])).drop 90).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_10 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 10]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 10] 4
    (any_drop_split _ _ 0 4 c_0_0_0_0_2_10x0
      (any_drop_split _ _ 4 1 c_0_0_0_0_2_10x1
      (any_drop_split _ _ 5 4 c_0_0_0_0_2_10x2
      (any_drop_split _ _ 9 4 c_0_0_0_0_2_10x3
      (any_drop_split _ _ 13 6 c_0_0_0_0_2_10x4
      (any_drop_split _ _ 19 3 c_0_0_0_0_2_10x5
      (any_drop_split _ _ 22 4 c_0_0_0_0_2_10x6
      (any_drop_split _ _ 26 5 c_0_0_0_0_2_10x7
      (any_drop_split _ _ 31 3 c_0_0_0_0_2_10x8
      (any_drop_split _ _ 34 4 c_0_0_0_0_2_10x9
      (any_drop_split _ _ 38 4 c_0_0_0_0_2_10x10
      (any_drop_split _ _ 42 3 c_0_0_0_0_2_10x11
      (any_drop_split _ _ 45 3 c_0_0_0_0_2_10x12
      (any_drop_split _ _ 48 3 c_0_0_0_0_2_10x13
      (any_drop_split _ _ 51 2 c_0_0_0_0_2_10x14
      (any_drop_split _ _ 53 3 c_0_0_0_0_2_10x15
      (any_drop_split _ _ 56 3 c_0_0_0_0_2_10x16
      (any_drop_split _ _ 59 4 c_0_0_0_0_2_10x17
      (any_drop_split _ _ 63 2 c_0_0_0_0_2_10x18
      (any_drop_split _ _ 65 4 c_0_0_0_0_2_10x19
      (any_drop_split _ _ 69 7 c_0_0_0_0_2_10x20
      (any_drop_split _ _ 76 7 c_0_0_0_0_2_10x21
      (any_drop_split _ _ 83 3 c_0_0_0_0_2_10x22
      (any_drop_split _ _ 86 2 c_0_0_0_0_2_10x23
      (any_drop_split _ _ 88 2 c_0_0_0_0_2_10x24
      (c_0_0_0_0_2_10x25))))))))))))))))))))))))))

theorem c_0_0_0_0_2_8x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 0).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 5).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 9).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 16).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 21).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 27).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 33).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 37).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 43).take 5).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 48).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 51).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 55).take 7).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 62).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_2_8x14 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8])).drop 65).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_2_8 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 2, 8]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 2, 8] 4
    (any_drop_split _ _ 0 5 c_0_0_0_0_2_8x0
      (any_drop_split _ _ 5 4 c_0_0_0_0_2_8x1
      (any_drop_split _ _ 9 6 c_0_0_0_0_2_8x2
      (any_drop_split _ _ 15 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 2, 8] 15 4 n_0_0_0_0_2_8_15)
      (any_drop_split _ _ 16 5 c_0_0_0_0_2_8x4
      (any_drop_split _ _ 21 6 c_0_0_0_0_2_8x5
      (any_drop_split _ _ 27 6 c_0_0_0_0_2_8x6
      (any_drop_split _ _ 33 4 c_0_0_0_0_2_8x7
      (any_drop_split _ _ 37 6 c_0_0_0_0_2_8x8
      (any_drop_split _ _ 43 5 c_0_0_0_0_2_8x9
      (any_drop_split _ _ 48 3 c_0_0_0_0_2_8x10
      (any_drop_split _ _ 51 4 c_0_0_0_0_2_8x11
      (any_drop_split _ _ 55 7 c_0_0_0_0_2_8x12
      (any_drop_split _ _ 62 3 c_0_0_0_0_2_8x13
      (c_0_0_0_0_2_8x14)))))))))))))))

theorem c_0_0_0_0_4_3x0 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 0).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 2).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 3).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 5).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 8).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 11).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 14).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 17).take 6).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 23).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 25).take 4).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 29).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 31).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 34).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 37).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 39).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_3x16 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3])).drop 41).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_3 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 3]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 3] 4
    (any_drop_split _ _ 0 2 c_0_0_0_0_4_3x0
      (any_drop_split _ _ 2 1 c_0_0_0_0_4_3x1
      (any_drop_split _ _ 3 2 c_0_0_0_0_4_3x2
      (any_drop_split _ _ 5 2 c_0_0_0_0_4_3x3
      (any_drop_split _ _ 7 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 4, 3] 7 4 n_0_0_0_0_4_3_7)
      (any_drop_split _ _ 8 3 c_0_0_0_0_4_3x5
      (any_drop_split _ _ 11 3 c_0_0_0_0_4_3x6
      (any_drop_split _ _ 14 3 c_0_0_0_0_4_3x7
      (any_drop_split _ _ 17 6 c_0_0_0_0_4_3x8
      (any_drop_split _ _ 23 2 c_0_0_0_0_4_3x9
      (any_drop_split _ _ 25 4 c_0_0_0_0_4_3x10
      (any_drop_split _ _ 29 2 c_0_0_0_0_4_3x11
      (any_drop_split _ _ 31 3 c_0_0_0_0_4_3x12
      (any_drop_split _ _ 34 3 c_0_0_0_0_4_3x13
      (any_drop_split _ _ 37 2 c_0_0_0_0_4_3x14
      (any_drop_split _ _ 39 2 c_0_0_0_0_4_3x15
      (c_0_0_0_0_4_3x16)))))))))))))))))

theorem c_0_0_0_0_4_8x1 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 1).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x2 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 4).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x3 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 6).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x4 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 8).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x5 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 9).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x6 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 11).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x7 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 13).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x8 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 15).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x9 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 17).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x10 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 19).take 3).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x11 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 22).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x12 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 24).take 1).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x13 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 25).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x14 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 27).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x15 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 29).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_4_8x16 :
    (((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 31).take 2).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem t_0_0_0_0_4_8 :
    ((expand (specP 3 6) 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8])).drop 34).any (dfsOpt (specP 3 6) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_4_8 :
    dfsOpt (specP 3 6) 5 6 (nodeAt (specP 3 6) [0, 0, 0, 0, 4, 8]) = false :=
  node_of_kids (specP 3 6) [0, 0, 0, 0, 4, 8] 4
    (any_drop_split _ _ 0 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 4, 8] 0 4 n_0_0_0_0_4_8_0)
      (any_drop_split _ _ 1 3 c_0_0_0_0_4_8x1
      (any_drop_split _ _ 4 2 c_0_0_0_0_4_8x2
      (any_drop_split _ _ 6 2 c_0_0_0_0_4_8x3
      (any_drop_split _ _ 8 1 c_0_0_0_0_4_8x4
      (any_drop_split _ _ 9 2 c_0_0_0_0_4_8x5
      (any_drop_split _ _ 11 2 c_0_0_0_0_4_8x6
      (any_drop_split _ _ 13 2 c_0_0_0_0_4_8x7
      (any_drop_split _ _ 15 2 c_0_0_0_0_4_8x8
      (any_drop_split _ _ 17 2 c_0_0_0_0_4_8x9
      (any_drop_split _ _ 19 3 c_0_0_0_0_4_8x10
      (any_drop_split _ _ 22 2 c_0_0_0_0_4_8x11
      (any_drop_split _ _ 24 1 c_0_0_0_0_4_8x12
      (any_drop_split _ _ 25 2 c_0_0_0_0_4_8x13
      (any_drop_split _ _ 27 2 c_0_0_0_0_4_8x14
      (any_drop_split _ _ 29 2 c_0_0_0_0_4_8x15
      (any_drop_split _ _ 31 2 c_0_0_0_0_4_8x16
      (any_drop_split _ _ 33 1 (heavy_step (specP 3 6) [0, 0, 0, 0, 4, 8] 33 4 n_0_0_0_0_4_8_33)
      (t_0_0_0_0_4_8)))))))))))))))))))

end Zeros3

end PlaneGram

end Conway99
