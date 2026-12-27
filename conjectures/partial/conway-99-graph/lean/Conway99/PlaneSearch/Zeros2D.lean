module

public import Conway99.PlaneSearch.Zeros2B

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros2

open GramSearch

theorem c_0_0_0_0_0_0x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 0, 0])).drop 0).take 3).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_0_0_0x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 0, 0])).drop 3).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_0 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 0, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 0, 0] 4
    (any_drop_split _ _ 0 3 c_0_0_0_0_0_0x0
      (c_0_0_0_0_0_0x1))

theorem c_0_0_0_0_0_56x0 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 0, 56])).drop 0).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_0_0_56 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 0, 0, 56]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 0, 56] 4
    (c_0_0_0_0_0_56x0)

theorem c_0_0_0_1_8_30x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 8, 30])).drop 0).take 29).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_8_30x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 8, 30])).drop 29).take 17).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_1_8_30x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 8, 30])).drop 46).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_1_8_30 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 1, 8, 30]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 8, 30] 4
    (any_drop_split _ _ 0 29 c_0_0_0_1_8_30x0
      (any_drop_split _ _ 29 17 c_0_0_0_1_8_30x1
      (c_0_0_0_1_8_30x2)))

theorem c_0_0_0_2_1_88x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 1, 88])).drop 0).take 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_1_88x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 1, 88])).drop 21).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_1_88 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 1, 88]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 1, 88] 4
    (any_drop_split _ _ 0 21 c_0_0_0_2_1_88x0
      (c_0_0_0_2_1_88x1))

theorem c_0_0_0_2_20_29x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 20, 29])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_20_29x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 20, 29])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_20_29 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 20, 29]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 20, 29] 4
    (any_drop_split _ _ 0 12 c_0_0_0_2_20_29x0
      (c_0_0_0_2_20_29x1))

theorem c_0_0_0_2_8_15x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 8, 15])).drop 0).take 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_2_8_15x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 8, 15])).drop 23).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_2_8_15 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 2, 8, 15]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 8, 15] 4
    (any_drop_split _ _ 0 23 c_0_0_0_2_8_15x0
      (c_0_0_0_2_8_15x1))

theorem c_0_0_0_3_0_3x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 0, 3])).drop 0).take 15).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_0_3x1 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 0, 3])).drop 15).take 19).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_0_3x2 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 0, 3])).drop 34).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_0_3 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 0, 3]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 0, 3] 4
    (any_drop_split _ _ 0 15 c_0_0_0_3_0_3x0
      (any_drop_split _ _ 15 19 c_0_0_0_3_0_3x1
      (c_0_0_0_3_0_3x2)))

theorem c_0_0_0_3_1_68x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 1, 68])).drop 0).take 26).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_3_1_68x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 1, 68])).drop 26).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_3_1_68 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 3, 1, 68]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 1, 68] 4
    (any_drop_split _ _ 0 26 c_0_0_0_3_1_68x0
      (c_0_0_0_3_1_68x1))

theorem c_0_0_0_4_1_16x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 1, 16])).drop 0).take 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_4_1_16x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 1, 16])).drop 12).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_4_1_16 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 1, 16]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 1, 16] 4
    (any_drop_split _ _ 0 12 c_0_0_0_4_1_16x0
      (c_0_0_0_4_1_16x1))

theorem c_0_0_0_4_8_0x0 :
    (((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 8, 0])).drop 0).take 20).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem c_0_0_0_4_8_0x1 :
    ((expand (specP 2 5) 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 8, 0])).drop 20).any (dfsOpt (specP 2 5) 4 7) = false := by
  decide +kernel

theorem n_0_0_0_4_8_0 :
    dfsOpt (specP 2 5) 5 6 (nodeAt (specP 2 5) [0, 0, 0, 4, 8, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 8, 0] 4
    (any_drop_split _ _ 0 20 c_0_0_0_4_8_0x0
      (c_0_0_0_4_8_0x1))

theorem c_0_0_0_0_0x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 1).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 3).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 4).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 7).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 11).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 14).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 15).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 16).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 19).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 21).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 24).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 28).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 32).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 35).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 39).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 42).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 45).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 48).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 51).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x21 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 57).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x22 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 63).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x23 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 66).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x24 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 67).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x25 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 72).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x26 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 76).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x27 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 82).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x28 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 84).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_0x29 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0])).drop 87).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_0 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 0] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 0] 0 5 n_0_0_0_0_0_0)
      (any_drop_split _ _ 1 2 c_0_0_0_0_0x1
      (any_drop_split _ _ 3 1 c_0_0_0_0_0x2
      (any_drop_split _ _ 4 3 c_0_0_0_0_0x3
      (any_drop_split _ _ 7 4 c_0_0_0_0_0x4
      (any_drop_split _ _ 11 3 c_0_0_0_0_0x5
      (any_drop_split _ _ 14 1 c_0_0_0_0_0x6
      (any_drop_split _ _ 15 1 c_0_0_0_0_0x7
      (any_drop_split _ _ 16 3 c_0_0_0_0_0x8
      (any_drop_split _ _ 19 2 c_0_0_0_0_0x9
      (any_drop_split _ _ 21 3 c_0_0_0_0_0x10
      (any_drop_split _ _ 24 4 c_0_0_0_0_0x11
      (any_drop_split _ _ 28 4 c_0_0_0_0_0x12
      (any_drop_split _ _ 32 3 c_0_0_0_0_0x13
      (any_drop_split _ _ 35 4 c_0_0_0_0_0x14
      (any_drop_split _ _ 39 3 c_0_0_0_0_0x15
      (any_drop_split _ _ 42 3 c_0_0_0_0_0x16
      (any_drop_split _ _ 45 3 c_0_0_0_0_0x17
      (any_drop_split _ _ 48 3 c_0_0_0_0_0x18
      (any_drop_split _ _ 51 5 c_0_0_0_0_0x19
      (any_drop_split _ _ 56 1 (heavy_step (specP 2 5) [0, 0, 0, 0, 0] 56 5 n_0_0_0_0_0_56)
      (any_drop_split _ _ 57 6 c_0_0_0_0_0x21
      (any_drop_split _ _ 63 3 c_0_0_0_0_0x22
      (any_drop_split _ _ 66 1 c_0_0_0_0_0x23
      (any_drop_split _ _ 67 5 c_0_0_0_0_0x24
      (any_drop_split _ _ 72 4 c_0_0_0_0_0x25
      (any_drop_split _ _ 76 6 c_0_0_0_0_0x26
      (any_drop_split _ _ 82 2 c_0_0_0_0_0x27
      (any_drop_split _ _ 84 3 c_0_0_0_0_0x28
      (c_0_0_0_0_0x29))))))))))))))))))))))))))))))

theorem c_0_0_0_0_14x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_14x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 4).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_14x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 8).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_14x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 14).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_14x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 19).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_14x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 23).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_14x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 27).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_14x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 35).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_0_14x8 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14])).drop 40).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_0_14 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 0, 14]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 0, 14] 5
    (any_drop_split _ _ 0 4 c_0_0_0_0_14x0
      (any_drop_split _ _ 4 4 c_0_0_0_0_14x1
      (any_drop_split _ _ 8 6 c_0_0_0_0_14x2
      (any_drop_split _ _ 14 5 c_0_0_0_0_14x3
      (any_drop_split _ _ 19 4 c_0_0_0_0_14x4
      (any_drop_split _ _ 23 4 c_0_0_0_0_14x5
      (any_drop_split _ _ 27 8 c_0_0_0_0_14x6
      (any_drop_split _ _ 35 5 c_0_0_0_0_14x7
      (c_0_0_0_0_14x8)))))))))

theorem c_0_0_0_1_8x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 0).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 5).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 10).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 14).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 19).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 22).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 23).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 28).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 29).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 31).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 36).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 41).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 45).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 48).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 51).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 54).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 58).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 62).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_1_8x19 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8])).drop 66).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_1_8 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 1, 8]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 1, 8] 5
    (any_drop_split _ _ 0 5 c_0_0_0_1_8x0
      (any_drop_split _ _ 5 5 c_0_0_0_1_8x1
      (any_drop_split _ _ 10 4 c_0_0_0_1_8x2
      (any_drop_split _ _ 14 5 c_0_0_0_1_8x3
      (any_drop_split _ _ 19 3 c_0_0_0_1_8x4
      (any_drop_split _ _ 22 1 c_0_0_0_1_8x5
      (any_drop_split _ _ 23 5 c_0_0_0_1_8x6
      (any_drop_split _ _ 28 1 c_0_0_0_1_8x7
      (any_drop_split _ _ 29 1 c_0_0_0_1_8x8
      (any_drop_split _ _ 30 1 (heavy_step (specP 2 5) [0, 0, 0, 1, 8] 30 5 n_0_0_0_1_8_30)
      (any_drop_split _ _ 31 5 c_0_0_0_1_8x10
      (any_drop_split _ _ 36 5 c_0_0_0_1_8x11
      (any_drop_split _ _ 41 4 c_0_0_0_1_8x12
      (any_drop_split _ _ 45 3 c_0_0_0_1_8x13
      (any_drop_split _ _ 48 3 c_0_0_0_1_8x14
      (any_drop_split _ _ 51 3 c_0_0_0_1_8x15
      (any_drop_split _ _ 54 4 c_0_0_0_1_8x16
      (any_drop_split _ _ 58 4 c_0_0_0_1_8x17
      (any_drop_split _ _ 62 4 c_0_0_0_1_8x18
      (c_0_0_0_1_8x19))))))))))))))))))))

theorem c_0_0_0_2_1x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 4).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 8).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 12).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 15).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 20).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 24).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 30).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 35).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 38).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 43).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 44).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 47).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x13 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 54).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x14 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 58).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x15 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 62).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x16 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 64).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x17 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 70).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x18 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 77).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x19 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 84).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_1x21 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1])).drop 89).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_1 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 1]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 1] 5
    (any_drop_split _ _ 0 4 c_0_0_0_2_1x0
      (any_drop_split _ _ 4 4 c_0_0_0_2_1x1
      (any_drop_split _ _ 8 4 c_0_0_0_2_1x2
      (any_drop_split _ _ 12 3 c_0_0_0_2_1x3
      (any_drop_split _ _ 15 5 c_0_0_0_2_1x4
      (any_drop_split _ _ 20 4 c_0_0_0_2_1x5
      (any_drop_split _ _ 24 6 c_0_0_0_2_1x6
      (any_drop_split _ _ 30 5 c_0_0_0_2_1x7
      (any_drop_split _ _ 35 3 c_0_0_0_2_1x8
      (any_drop_split _ _ 38 5 c_0_0_0_2_1x9
      (any_drop_split _ _ 43 1 c_0_0_0_2_1x10
      (any_drop_split _ _ 44 3 c_0_0_0_2_1x11
      (any_drop_split _ _ 47 7 c_0_0_0_2_1x12
      (any_drop_split _ _ 54 4 c_0_0_0_2_1x13
      (any_drop_split _ _ 58 4 c_0_0_0_2_1x14
      (any_drop_split _ _ 62 2 c_0_0_0_2_1x15
      (any_drop_split _ _ 64 6 c_0_0_0_2_1x16
      (any_drop_split _ _ 70 7 c_0_0_0_2_1x17
      (any_drop_split _ _ 77 7 c_0_0_0_2_1x18
      (any_drop_split _ _ 84 4 c_0_0_0_2_1x19
      (any_drop_split _ _ 88 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 1] 88 5 n_0_0_0_2_1_88)
      (c_0_0_0_2_1x21))))))))))))))))))))))

theorem c_0_0_0_2_20x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 0).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 2).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 5).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 10).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 17).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 19).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 21).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 24).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 30).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 34).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 37).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_20x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20])).drop 41).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_20 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 20]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 20] 5
    (any_drop_split _ _ 0 2 c_0_0_0_2_20x0
      (any_drop_split _ _ 2 3 c_0_0_0_2_20x1
      (any_drop_split _ _ 5 5 c_0_0_0_2_20x2
      (any_drop_split _ _ 10 7 c_0_0_0_2_20x3
      (any_drop_split _ _ 17 2 c_0_0_0_2_20x4
      (any_drop_split _ _ 19 2 c_0_0_0_2_20x5
      (any_drop_split _ _ 21 3 c_0_0_0_2_20x6
      (any_drop_split _ _ 24 5 c_0_0_0_2_20x7
      (any_drop_split _ _ 29 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 20] 29 5 n_0_0_0_2_20_29)
      (any_drop_split _ _ 30 4 c_0_0_0_2_20x9
      (any_drop_split _ _ 34 3 c_0_0_0_2_20x10
      (any_drop_split _ _ 37 4 c_0_0_0_2_20x11
      (c_0_0_0_2_20x12)))))))))))))

theorem c_0_0_0_2_8x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 0).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 7).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 16).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 24).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 30).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 36).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 44).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 50).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 58).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_2_8x10 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8])).drop 63).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_2_8 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 2, 8]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 2, 8] 5
    (any_drop_split _ _ 0 7 c_0_0_0_2_8x0
      (any_drop_split _ _ 7 8 c_0_0_0_2_8x1
      (any_drop_split _ _ 15 1 (heavy_step (specP 2 5) [0, 0, 0, 2, 8] 15 5 n_0_0_0_2_8_15)
      (any_drop_split _ _ 16 8 c_0_0_0_2_8x3
      (any_drop_split _ _ 24 6 c_0_0_0_2_8x4
      (any_drop_split _ _ 30 6 c_0_0_0_2_8x5
      (any_drop_split _ _ 36 8 c_0_0_0_2_8x6
      (any_drop_split _ _ 44 6 c_0_0_0_2_8x7
      (any_drop_split _ _ 50 8 c_0_0_0_2_8x8
      (any_drop_split _ _ 58 5 c_0_0_0_2_8x9
      (c_0_0_0_2_8x10)))))))))))

theorem c_0_0_0_3_0x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 0).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 1).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 4).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 12).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 18).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 25).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 32).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 39).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 47).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 50).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 56).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_0x12 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0])).drop 61).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_0 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 0]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 0] 5
    (any_drop_split _ _ 0 1 c_0_0_0_3_0x0
      (any_drop_split _ _ 1 2 c_0_0_0_3_0x1
      (any_drop_split _ _ 3 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 0] 3 5 n_0_0_0_3_0_3)
      (any_drop_split _ _ 4 8 c_0_0_0_3_0x3
      (any_drop_split _ _ 12 6 c_0_0_0_3_0x4
      (any_drop_split _ _ 18 7 c_0_0_0_3_0x5
      (any_drop_split _ _ 25 7 c_0_0_0_3_0x6
      (any_drop_split _ _ 32 7 c_0_0_0_3_0x7
      (any_drop_split _ _ 39 8 c_0_0_0_3_0x8
      (any_drop_split _ _ 47 3 c_0_0_0_3_0x9
      (any_drop_split _ _ 50 6 c_0_0_0_3_0x10
      (any_drop_split _ _ 56 5 c_0_0_0_3_0x11
      (c_0_0_0_3_0x12)))))))))))))

theorem c_0_0_0_3_1x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 0).take 8).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 8).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 13).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 20).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 25).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 30).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 37).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 44).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 50).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 56).take 10).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_3_1x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 66).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem t_0_0_0_3_1 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1])).drop 69).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_3_1 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 3, 1]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 3, 1] 5
    (any_drop_split _ _ 0 8 c_0_0_0_3_1x0
      (any_drop_split _ _ 8 5 c_0_0_0_3_1x1
      (any_drop_split _ _ 13 7 c_0_0_0_3_1x2
      (any_drop_split _ _ 20 5 c_0_0_0_3_1x3
      (any_drop_split _ _ 25 5 c_0_0_0_3_1x4
      (any_drop_split _ _ 30 7 c_0_0_0_3_1x5
      (any_drop_split _ _ 37 7 c_0_0_0_3_1x6
      (any_drop_split _ _ 44 6 c_0_0_0_3_1x7
      (any_drop_split _ _ 50 6 c_0_0_0_3_1x8
      (any_drop_split _ _ 56 10 c_0_0_0_3_1x9
      (any_drop_split _ _ 66 2 c_0_0_0_3_1x10
      (any_drop_split _ _ 68 1 (heavy_step (specP 2 5) [0, 0, 0, 3, 1] 68 5 n_0_0_0_3_1_68)
      (t_0_0_0_3_1)))))))))))))

theorem c_0_0_0_4_1x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 0).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 3).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 8).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 12).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 14).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 17).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 23).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 25).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 30).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 35).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_1x11 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1])).drop 38).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_1 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 1]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 1] 5
    (any_drop_split _ _ 0 3 c_0_0_0_4_1x0
      (any_drop_split _ _ 3 5 c_0_0_0_4_1x1
      (any_drop_split _ _ 8 4 c_0_0_0_4_1x2
      (any_drop_split _ _ 12 2 c_0_0_0_4_1x3
      (any_drop_split _ _ 14 2 c_0_0_0_4_1x4
      (any_drop_split _ _ 16 1 (heavy_step (specP 2 5) [0, 0, 0, 4, 1] 16 5 n_0_0_0_4_1_16)
      (any_drop_split _ _ 17 6 c_0_0_0_4_1x6
      (any_drop_split _ _ 23 2 c_0_0_0_4_1x7
      (any_drop_split _ _ 25 5 c_0_0_0_4_1x8
      (any_drop_split _ _ 30 5 c_0_0_0_4_1x9
      (any_drop_split _ _ 35 3 c_0_0_0_4_1x10
      (c_0_0_0_4_1x11))))))))))))

theorem c_0_0_0_4_6x0 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6])).drop 0).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_6x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6])).drop 4).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_6x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6])).drop 9).take 7).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_6x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6])).drop 16).take 6).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_6x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6])).drop 22).take 5).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_6x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6])).drop 27).take 9).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_6x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6])).drop 36).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_6x7 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6])).drop 39).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_6 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 6]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 6] 5
    (any_drop_split _ _ 0 4 c_0_0_0_4_6x0
      (any_drop_split _ _ 4 5 c_0_0_0_4_6x1
      (any_drop_split _ _ 9 7 c_0_0_0_4_6x2
      (any_drop_split _ _ 16 6 c_0_0_0_4_6x3
      (any_drop_split _ _ 22 5 c_0_0_0_4_6x4
      (any_drop_split _ _ 27 9 c_0_0_0_4_6x5
      (any_drop_split _ _ 36 3 c_0_0_0_4_6x6
      (c_0_0_0_4_6x7))))))))

theorem c_0_0_0_4_8x1 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 1).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x2 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 4).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x3 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 6).take 3).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x4 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 9).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x5 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 13).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x6 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 15).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x7 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 19).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x8 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 23).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x9 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 25).take 4).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x10 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 29).take 2).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x11 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 31).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x12 :
    (((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 32).take 1).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem c_0_0_0_4_8x13 :
    ((expand (specP 2 5) 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8])).drop 33).any (dfsOpt (specP 2 5) 5 6) = false := by
  decide +kernel

theorem n_0_0_0_4_8 :
    dfsOpt (specP 2 5) 6 5 (nodeAt (specP 2 5) [0, 0, 0, 4, 8]) = false :=
  node_of_kids (specP 2 5) [0, 0, 0, 4, 8] 5
    (any_drop_split _ _ 0 1 (heavy_step (specP 2 5) [0, 0, 0, 4, 8] 0 5 n_0_0_0_4_8_0)
      (any_drop_split _ _ 1 3 c_0_0_0_4_8x1
      (any_drop_split _ _ 4 2 c_0_0_0_4_8x2
      (any_drop_split _ _ 6 3 c_0_0_0_4_8x3
      (any_drop_split _ _ 9 4 c_0_0_0_4_8x4
      (any_drop_split _ _ 13 2 c_0_0_0_4_8x5
      (any_drop_split _ _ 15 4 c_0_0_0_4_8x6
      (any_drop_split _ _ 19 4 c_0_0_0_4_8x7
      (any_drop_split _ _ 23 2 c_0_0_0_4_8x8
      (any_drop_split _ _ 25 4 c_0_0_0_4_8x9
      (any_drop_split _ _ 29 2 c_0_0_0_4_8x10
      (any_drop_split _ _ 31 1 c_0_0_0_4_8x11
      (any_drop_split _ _ 32 1 c_0_0_0_4_8x12
      (c_0_0_0_4_8x13))))))))))))))

end Zeros2

end PlaneGram

end Conway99
