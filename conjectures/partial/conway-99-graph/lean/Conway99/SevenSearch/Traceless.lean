module

public import Conway99.SevenSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Traceless

open GramSearch

theorem c_0_2_6_14_1_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 14, 1, 0])).drop 0).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_14_1_0x1 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 14, 1, 0])).drop 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_14_1_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 14, 1, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 14, 1, 0] 5
    (any_drop_split _ _ 0 3 c_0_2_6_14_1_0x0
      (c_0_2_6_14_1_0x1))

theorem c_0_2_6_16_1_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 16, 1, 0])).drop 0).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_16_1_0x1 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 16, 1, 0])).drop 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_16_1_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 16, 1, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 16, 1, 0] 5
    (any_drop_split _ _ 0 3 c_0_2_6_16_1_0x0
      (c_0_2_6_16_1_0x1))

theorem c_0_2_6_20_0_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 20, 0, 0])).drop 0).take 6).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_20_0_0x1 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 20, 0, 0])).drop 6).take 4).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_20_0_0x2 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 20, 0, 0])).drop 10).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_20_0_0x3 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 20, 0, 0])).drop 13).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_20_0_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 20, 0, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 20, 0, 0] 5
    (any_drop_split _ _ 0 6 c_0_2_6_20_0_0x0
      (any_drop_split _ _ 6 4 c_0_2_6_20_0_0x1
      (any_drop_split _ _ 10 3 c_0_2_6_20_0_0x2
      (c_0_2_6_20_0_0x3))))

theorem c_0_2_6_20_2_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 20, 2, 0])).drop 0).take 6).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_20_2_0x1 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 20, 2, 0])).drop 6).take 4).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_20_2_0x2 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 20, 2, 0])).drop 10).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_20_2_0x3 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 20, 2, 0])).drop 13).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_20_2_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 20, 2, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 20, 2, 0] 5
    (any_drop_split _ _ 0 6 c_0_2_6_20_2_0x0
      (any_drop_split _ _ 6 4 c_0_2_6_20_2_0x1
      (any_drop_split _ _ 10 3 c_0_2_6_20_2_0x2
      (c_0_2_6_20_2_0x3))))

theorem c_0_2_6_22_2_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 22, 2, 0])).drop 0).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_22_2_0x1 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 22, 2, 0])).drop 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_22_2_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 22, 2, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 22, 2, 0] 5
    (any_drop_split _ _ 0 3 c_0_2_6_22_2_0x0
      (c_0_2_6_22_2_0x1))

theorem c_0_2_6_24_0_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 24, 0, 0])).drop 0).take 6).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_24_0_0x1 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 24, 0, 0])).drop 6).take 4).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_24_0_0x2 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 24, 0, 0])).drop 10).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_24_0_0x3 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 24, 0, 0])).drop 13).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_24_0_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 24, 0, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 24, 0, 0] 5
    (any_drop_split _ _ 0 6 c_0_2_6_24_0_0x0
      (any_drop_split _ _ 6 4 c_0_2_6_24_0_0x1
      (any_drop_split _ _ 10 3 c_0_2_6_24_0_0x2
      (c_0_2_6_24_0_0x3))))

theorem c_0_2_6_24_1_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 24, 1, 0])).drop 0).take 6).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_24_1_0x1 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 24, 1, 0])).drop 6).take 4).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_24_1_0x2 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 24, 1, 0])).drop 10).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_24_1_0x3 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 24, 1, 0])).drop 13).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_24_1_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 24, 1, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 24, 1, 0] 5
    (any_drop_split _ _ 0 6 c_0_2_6_24_1_0x0
      (any_drop_split _ _ 6 4 c_0_2_6_24_1_0x1
      (any_drop_split _ _ 10 3 c_0_2_6_24_1_0x2
      (c_0_2_6_24_1_0x3))))

theorem c_0_2_6_8_1_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 8, 1, 0])).drop 0).take 6).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_8_1_0x1 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 8, 1, 0])).drop 6).take 4).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_8_1_0x2 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 8, 1, 0])).drop 10).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_8_1_0x3 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 8, 1, 0])).drop 13).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_8_1_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 8, 1, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 8, 1, 0] 5
    (any_drop_split _ _ 0 6 c_0_2_6_8_1_0x0
      (any_drop_split _ _ 6 4 c_0_2_6_8_1_0x1
      (any_drop_split _ _ 10 3 c_0_2_6_8_1_0x2
      (c_0_2_6_8_1_0x3))))

theorem c_0_2_6_8_2_0x0 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 8, 2, 0])).drop 0).take 6).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_8_2_0x1 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 8, 2, 0])).drop 6).take 4).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_8_2_0x2 :
    (((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 8, 2, 0])).drop 10).take 3).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem c_0_2_6_8_2_0x3 :
    ((expand (spec1) 6 (nodeAt (spec1) [0, 2, 6, 8, 2, 0])).drop 13).any (dfsOpt (spec1) 5 7) = false := by
  decide +kernel

theorem n_0_2_6_8_2_0 :
    dfsOpt (spec1) 6 6 (nodeAt (spec1) [0, 2, 6, 8, 2, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 8, 2, 0] 5
    (any_drop_split _ _ 0 6 c_0_2_6_8_2_0x0
      (any_drop_split _ _ 6 4 c_0_2_6_8_2_0x1
      (any_drop_split _ _ 10 3 c_0_2_6_8_2_0x2
      (c_0_2_6_8_2_0x3))))

theorem t_0_2_6_14_1 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 14, 1])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_14_1 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 14, 1]) = false :=
  node_of_kids (spec1) [0, 2, 6, 14, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 14, 1] 0 6 n_0_2_6_14_1_0)
      (t_0_2_6_14_1))

theorem t_0_2_6_16_1 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 16, 1])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_16_1 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 16, 1]) = false :=
  node_of_kids (spec1) [0, 2, 6, 16, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 16, 1] 0 6 n_0_2_6_16_1_0)
      (t_0_2_6_16_1))

theorem t_0_2_6_20_0 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 20, 0])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_20_0 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 20, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 20, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 20, 0] 0 6 n_0_2_6_20_0_0)
      (t_0_2_6_20_0))

theorem t_0_2_6_20_2 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 20, 2])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_20_2 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 20, 2]) = false :=
  node_of_kids (spec1) [0, 2, 6, 20, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 20, 2] 0 6 n_0_2_6_20_2_0)
      (t_0_2_6_20_2))

theorem t_0_2_6_22_2 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 22, 2])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_22_2 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 22, 2]) = false :=
  node_of_kids (spec1) [0, 2, 6, 22, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 22, 2] 0 6 n_0_2_6_22_2_0)
      (t_0_2_6_22_2))

theorem t_0_2_6_24_0 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 24, 0])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_24_0 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 24, 0]) = false :=
  node_of_kids (spec1) [0, 2, 6, 24, 0] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 24, 0] 0 6 n_0_2_6_24_0_0)
      (t_0_2_6_24_0))

theorem t_0_2_6_24_1 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 24, 1])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_24_1 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 24, 1]) = false :=
  node_of_kids (spec1) [0, 2, 6, 24, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 24, 1] 0 6 n_0_2_6_24_1_0)
      (t_0_2_6_24_1))

theorem t_0_2_6_8_1 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 8, 1])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_8_1 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 8, 1]) = false :=
  node_of_kids (spec1) [0, 2, 6, 8, 1] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 8, 1] 0 6 n_0_2_6_8_1_0)
      (t_0_2_6_8_1))

theorem t_0_2_6_8_2 :
    ((expand (spec1) 5 (nodeAt (spec1) [0, 2, 6, 8, 2])).drop 1).any (dfsOpt (spec1) 6 6) = false := by
  decide +kernel

theorem n_0_2_6_8_2 :
    dfsOpt (spec1) 7 5 (nodeAt (spec1) [0, 2, 6, 8, 2]) = false :=
  node_of_kids (spec1) [0, 2, 6, 8, 2] 6
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 8, 2] 0 6 n_0_2_6_8_2_0)
      (t_0_2_6_8_2))

theorem c_0_1_12_3x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 12, 3])).drop 0).take 14).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_12_3x1 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 12, 3])).drop 14).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_12_3 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 12, 3]) = false :=
  node_of_kids (spec1) [0, 1, 12, 3] 7
    (any_drop_split _ _ 0 14 c_0_1_12_3x0
      (c_0_1_12_3x1))

theorem c_0_1_1_0x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 0])).drop 0).take 5).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_0x1 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 0])).drop 5).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_0 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 1, 0]) = false :=
  node_of_kids (spec1) [0, 1, 1, 0] 7
    (any_drop_split _ _ 0 5 c_0_1_1_0x0
      (c_0_1_1_0x1))

theorem c_0_1_1_1x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 1])).drop 0).take 7).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_1x1 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 1])).drop 7).take 3).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_1x2 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 1])).drop 10).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_1 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 1, 1]) = false :=
  node_of_kids (spec1) [0, 1, 1, 1] 7
    (any_drop_split _ _ 0 7 c_0_1_1_1x0
      (any_drop_split _ _ 7 3 c_0_1_1_1x1
      (c_0_1_1_1x2)))

theorem c_0_1_1_2x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 2])).drop 0).take 5).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_2x1 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 2])).drop 5).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_2 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 1, 2]) = false :=
  node_of_kids (spec1) [0, 1, 1, 2] 7
    (any_drop_split _ _ 0 5 c_0_1_1_2x0
      (c_0_1_1_2x1))

theorem c_0_1_1_3x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 3])).drop 0).take 8).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_3x1 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 3])).drop 8).take 4).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_3x2 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 3])).drop 12).take 3).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_3x3 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 3])).drop 15).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_3 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 1, 3]) = false :=
  node_of_kids (spec1) [0, 1, 1, 3] 7
    (any_drop_split _ _ 0 8 c_0_1_1_3x0
      (any_drop_split _ _ 8 4 c_0_1_1_3x1
      (any_drop_split _ _ 12 3 c_0_1_1_3x2
      (c_0_1_1_3x3))))

theorem c_0_1_1_4x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 4])).drop 0).take 5).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_4x1 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 4])).drop 5).take 3).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_4x2 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 4])).drop 8).take 3).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_4x3 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 4])).drop 11).take 4).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_4x4 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 4])).drop 15).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_4 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 1, 4]) = false :=
  node_of_kids (spec1) [0, 1, 1, 4] 7
    (any_drop_split _ _ 0 5 c_0_1_1_4x0
      (any_drop_split _ _ 5 3 c_0_1_1_4x1
      (any_drop_split _ _ 8 3 c_0_1_1_4x2
      (any_drop_split _ _ 11 4 c_0_1_1_4x3
      (c_0_1_1_4x4)))))

theorem c_0_1_1_5x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 5])).drop 0).take 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_5x1 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 1, 5])).drop 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_5 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 1, 5]) = false :=
  node_of_kids (spec1) [0, 1, 1, 5] 7
    (any_drop_split _ _ 0 2 c_0_1_1_5x0
      (c_0_1_1_5x1))

theorem c_0_1_2_11x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 2, 11])).drop 0).take 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_2_11x1 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 2, 11])).drop 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_2_11 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 2, 11]) = false :=
  node_of_kids (spec1) [0, 1, 2, 11] 7
    (any_drop_split _ _ 0 2 c_0_1_2_11x0
      (c_0_1_2_11x1))

theorem c_0_1_4_1x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 4, 1])).drop 0).take 10).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_4_1x1 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 4, 1])).drop 10).take 4).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_4_1x2 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 4, 1])).drop 14).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_4_1 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 4, 1]) = false :=
  node_of_kids (spec1) [0, 1, 4, 1] 7
    (any_drop_split _ _ 0 10 c_0_1_4_1x0
      (any_drop_split _ _ 10 4 c_0_1_4_1x1
      (c_0_1_4_1x2)))

theorem c_0_1_5_11x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 1, 5, 11])).drop 0).take 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_1_5_11x1 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 1, 5, 11])).drop 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_1_5_11 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 1, 5, 11]) = false :=
  node_of_kids (spec1) [0, 1, 5, 11] 7
    (any_drop_split _ _ 0 2 c_0_1_5_11x0
      (c_0_1_5_11x1))

theorem c_0_2_1_11x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 2, 1, 11])).drop 0).take 1).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_2_1_11x1 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 2, 1, 11])).drop 1).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_2_1_11 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 2, 1, 11]) = false :=
  node_of_kids (spec1) [0, 2, 1, 11] 7
    (any_drop_split _ _ 0 1 c_0_2_1_11x0
      (c_0_2_1_11x1))

theorem c_0_2_6_14x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 14])).drop 0).take 1).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_2_6_14x2 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 14])).drop 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_2_6_14 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 2, 6, 14]) = false :=
  node_of_kids (spec1) [0, 2, 6, 14] 7
    (any_drop_split _ _ 0 1 c_0_2_6_14x0
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 2, 6, 14] 1 7 n_0_2_6_14_1)
      (c_0_2_6_14x2)))

theorem c_0_2_6_16x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 16])).drop 0).take 1).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_2_6_16x2 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 16])).drop 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_2_6_16 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 2, 6, 16]) = false :=
  node_of_kids (spec1) [0, 2, 6, 16] 7
    (any_drop_split _ _ 0 1 c_0_2_6_16x0
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 2, 6, 16] 1 7 n_0_2_6_16_1)
      (c_0_2_6_16x2)))

theorem c_0_2_6_20x1 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 20])).drop 1).take 1).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem t_0_2_6_20 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 20])).drop 3).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_2_6_20 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 2, 6, 20]) = false :=
  node_of_kids (spec1) [0, 2, 6, 20] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 20] 0 7 n_0_2_6_20_0)
      (any_drop_split _ _ 1 1 c_0_2_6_20x1
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0, 2, 6, 20] 2 7 n_0_2_6_20_2)
      (t_0_2_6_20))))

theorem c_0_2_6_22x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 22])).drop 0).take 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_2_6_22x2 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 22])).drop 3).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_2_6_22 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 2, 6, 22]) = false :=
  node_of_kids (spec1) [0, 2, 6, 22] 7
    (any_drop_split _ _ 0 2 c_0_2_6_22x0
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0, 2, 6, 22] 2 7 n_0_2_6_22_2)
      (c_0_2_6_22x2)))

theorem c_0_2_6_24x2 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 24])).drop 2).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_2_6_24 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 2, 6, 24]) = false :=
  node_of_kids (spec1) [0, 2, 6, 24] 7
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 2, 6, 24] 0 7 n_0_2_6_24_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 2, 6, 24] 1 7 n_0_2_6_24_1)
      (c_0_2_6_24x2)))

theorem c_0_2_6_8x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 8])).drop 0).take 1).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem t_0_2_6_8 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 2, 6, 8])).drop 3).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_2_6_8 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 2, 6, 8]) = false :=
  node_of_kids (spec1) [0, 2, 6, 8] 7
    (any_drop_split _ _ 0 1 c_0_2_6_8x0
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 2, 6, 8] 1 7 n_0_2_6_8_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0, 2, 6, 8] 2 7 n_0_2_6_8_2)
      (t_0_2_6_8))))

theorem c_0_4_1_3x0 :
    (((expand (spec1) 4 (nodeAt (spec1) [0, 4, 1, 3])).drop 0).take 14).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem c_0_4_1_3x1 :
    ((expand (spec1) 4 (nodeAt (spec1) [0, 4, 1, 3])).drop 14).any (dfsOpt (spec1) 7 5) = false := by
  decide +kernel

theorem n_0_4_1_3 :
    dfsOpt (spec1) 8 4 (nodeAt (spec1) [0, 4, 1, 3]) = false :=
  node_of_kids (spec1) [0, 4, 1, 3] 7
    (any_drop_split _ _ 0 14 c_0_4_1_3x0
      (c_0_4_1_3x1))

theorem t_0_1_1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 1])).drop 6).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 1]) = false :=
  node_of_kids (spec1) [0, 1, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [0, 1, 1] 0 8 n_0_1_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 1, 1] 1 8 n_0_1_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0, 1, 1] 2 8 n_0_1_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec1) [0, 1, 1] 3 8 n_0_1_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec1) [0, 1, 1] 4 8 n_0_1_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec1) [0, 1, 1] 5 8 n_0_1_1_5)
      (t_0_1_1)))))))

theorem c_0_1_10x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 10])).drop 0).take 8).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_10x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 10])).drop 8).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_10 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 10]) = false :=
  node_of_kids (spec1) [0, 1, 10] 8
    (any_drop_split _ _ 0 8 c_0_1_10x0
      (c_0_1_10x1))

theorem c_0_1_12x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 12])).drop 0).take 3).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_12x2 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 12])).drop 4).take 2).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_12x3 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 12])).drop 6).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 12]) = false :=
  node_of_kids (spec1) [0, 1, 12] 8
    (any_drop_split _ _ 0 3 c_0_1_12x0
      (any_drop_split _ _ 3 1 (heavy_step (spec1) [0, 1, 12] 3 8 n_0_1_12_3)
      (any_drop_split _ _ 4 2 c_0_1_12x2
      (c_0_1_12x3))))

theorem c_0_1_2x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 2])).drop 0).take 11).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 2])).drop 12).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 2]) = false :=
  node_of_kids (spec1) [0, 1, 2] 8
    (any_drop_split _ _ 0 11 c_0_1_2x0
      (any_drop_split _ _ 11 1 (heavy_step (spec1) [0, 1, 2] 11 8 n_0_1_2_11)
      (c_0_1_2x2)))

theorem c_0_1_3x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 3])).drop 0).take 5).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 3])).drop 5).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 3]) = false :=
  node_of_kids (spec1) [0, 1, 3] 8
    (any_drop_split _ _ 0 5 c_0_1_3x0
      (c_0_1_3x1))

theorem c_0_1_4x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 4])).drop 0).take 1).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_4x2 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 4])).drop 2).take 2).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_4x3 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 4])).drop 4).take 3).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_4x4 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 4])).drop 7).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_4 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 4]) = false :=
  node_of_kids (spec1) [0, 1, 4] 8
    (any_drop_split _ _ 0 1 c_0_1_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 1, 4] 1 8 n_0_1_4_1)
      (any_drop_split _ _ 2 2 c_0_1_4x2
      (any_drop_split _ _ 4 3 c_0_1_4x3
      (c_0_1_4x4)))))

theorem c_0_1_5x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 5])).drop 0).take 11).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 5])).drop 12).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 5]) = false :=
  node_of_kids (spec1) [0, 1, 5] 8
    (any_drop_split _ _ 0 11 c_0_1_5x0
      (any_drop_split _ _ 11 1 (heavy_step (spec1) [0, 1, 5] 11 8 n_0_1_5_11)
      (c_0_1_5x2)))

theorem c_0_1_6x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 6])).drop 0).take 11).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_6x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 6])).drop 11).take 4).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_6x2 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 6])).drop 15).take 5).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_6x3 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 6])).drop 20).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_6 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 6]) = false :=
  node_of_kids (spec1) [0, 1, 6] 8
    (any_drop_split _ _ 0 11 c_0_1_6x0
      (any_drop_split _ _ 11 4 c_0_1_6x1
      (any_drop_split _ _ 15 5 c_0_1_6x2
      (c_0_1_6x3))))

theorem c_0_1_7x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 7])).drop 0).take 8).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_7x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 7])).drop 8).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_7 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 7]) = false :=
  node_of_kids (spec1) [0, 1, 7] 8
    (any_drop_split _ _ 0 8 c_0_1_7x0
      (c_0_1_7x1))

theorem c_0_1_9x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 9])).drop 0).take 7).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_9x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 1, 9])).drop 7).take 4).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_1_9x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 1, 9])).drop 11).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_1_9 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 1, 9]) = false :=
  node_of_kids (spec1) [0, 1, 9] 8
    (any_drop_split _ _ 0 7 c_0_1_9x0
      (any_drop_split _ _ 7 4 c_0_1_9x1
      (c_0_1_9x2)))

theorem c_0_2_1x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 1])).drop 0).take 11).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_1x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 1])).drop 12).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_1 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 1]) = false :=
  node_of_kids (spec1) [0, 2, 1] 8
    (any_drop_split _ _ 0 11 c_0_2_1x0
      (any_drop_split _ _ 11 1 (heavy_step (spec1) [0, 2, 1] 11 8 n_0_2_1_11)
      (c_0_2_1x2)))

theorem c_0_2_10x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 10])).drop 0).take 16).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_10x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 10])).drop 16).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_10 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 10]) = false :=
  node_of_kids (spec1) [0, 2, 10] 8
    (any_drop_split _ _ 0 16 c_0_2_10x0
      (c_0_2_10x1))

theorem c_0_2_12x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 12])).drop 0).take 4).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_12x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 12])).drop 4).take 3).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_12x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 12])).drop 7).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_12 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 12]) = false :=
  node_of_kids (spec1) [0, 2, 12] 8
    (any_drop_split _ _ 0 4 c_0_2_12x0
      (any_drop_split _ _ 4 3 c_0_2_12x1
      (c_0_2_12x2)))

theorem c_0_2_2x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 2])).drop 0).take 11).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_2x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 2])).drop 11).take 4).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_2x2 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 2])).drop 15).take 3).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_2x3 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 2])).drop 18).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_2 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 2]) = false :=
  node_of_kids (spec1) [0, 2, 2] 8
    (any_drop_split _ _ 0 11 c_0_2_2x0
      (any_drop_split _ _ 11 4 c_0_2_2x1
      (any_drop_split _ _ 15 3 c_0_2_2x2
      (c_0_2_2x3))))

theorem c_0_2_3x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 3])).drop 0).take 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_3x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 3])).drop 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_3 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 3]) = false :=
  node_of_kids (spec1) [0, 2, 3] 8
    (any_drop_split _ _ 0 9 c_0_2_3x0
      (c_0_2_3x1))

theorem c_0_2_5x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 5])).drop 0).take 7).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_5x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 5])).drop 7).take 10).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_5x2 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 5])).drop 17).take 3).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_5x3 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 5])).drop 20).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_5 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 5]) = false :=
  node_of_kids (spec1) [0, 2, 5] 8
    (any_drop_split _ _ 0 7 c_0_2_5x0
      (any_drop_split _ _ 7 10 c_0_2_5x1
      (any_drop_split _ _ 17 3 c_0_2_5x2
      (c_0_2_5x3))))

theorem c_0_2_6x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 6])).drop 0).take 8).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_6x2 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 6])).drop 9).take 5).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_6x4 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 6])).drop 15).take 1).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_6x6 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 6])).drop 17).take 3).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_6x8 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 6])).drop 21).take 1).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_6x10 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 6])).drop 23).take 1).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_6x12 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 6])).drop 25).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_6 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 6]) = false :=
  node_of_kids (spec1) [0, 2, 6] 8
    (any_drop_split _ _ 0 8 c_0_2_6x0
      (any_drop_split _ _ 8 1 (heavy_step (spec1) [0, 2, 6] 8 8 n_0_2_6_8)
      (any_drop_split _ _ 9 5 c_0_2_6x2
      (any_drop_split _ _ 14 1 (heavy_step (spec1) [0, 2, 6] 14 8 n_0_2_6_14)
      (any_drop_split _ _ 15 1 c_0_2_6x4
      (any_drop_split _ _ 16 1 (heavy_step (spec1) [0, 2, 6] 16 8 n_0_2_6_16)
      (any_drop_split _ _ 17 3 c_0_2_6x6
      (any_drop_split _ _ 20 1 (heavy_step (spec1) [0, 2, 6] 20 8 n_0_2_6_20)
      (any_drop_split _ _ 21 1 c_0_2_6x8
      (any_drop_split _ _ 22 1 (heavy_step (spec1) [0, 2, 6] 22 8 n_0_2_6_22)
      (any_drop_split _ _ 23 1 c_0_2_6x10
      (any_drop_split _ _ 24 1 (heavy_step (spec1) [0, 2, 6] 24 8 n_0_2_6_24)
      (c_0_2_6x12)))))))))))))

theorem c_0_2_7x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 7])).drop 0).take 6).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_7x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 7])).drop 6).take 6).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_7x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 7])).drop 12).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_7 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 7]) = false :=
  node_of_kids (spec1) [0, 2, 7] 8
    (any_drop_split _ _ 0 6 c_0_2_7x0
      (any_drop_split _ _ 6 6 c_0_2_7x1
      (c_0_2_7x2)))

theorem c_0_2_8x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 8])).drop 0).take 2).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 8])).drop 2).take 2).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_8x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 8])).drop 4).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 8]) = false :=
  node_of_kids (spec1) [0, 2, 8] 8
    (any_drop_split _ _ 0 2 c_0_2_8x0
      (any_drop_split _ _ 2 2 c_0_2_8x1
      (c_0_2_8x2)))

theorem c_0_2_9x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 2, 9])).drop 0).take 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_2_9x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 2, 9])).drop 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_2_9 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 2, 9]) = false :=
  node_of_kids (spec1) [0, 2, 9] 8
    (any_drop_split _ _ 0 9 c_0_2_9x0
      (c_0_2_9x1))

theorem c_0_3_2x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 3, 2])).drop 0).take 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_3_2x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 3, 2])).drop 9).take 5).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_3_2x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 3, 2])).drop 14).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_3_2 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 3, 2]) = false :=
  node_of_kids (spec1) [0, 3, 2] 8
    (any_drop_split _ _ 0 9 c_0_3_2x0
      (any_drop_split _ _ 9 5 c_0_3_2x1
      (c_0_3_2x2)))

theorem c_0_3_3x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 3, 3])).drop 0).take 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_3_3x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 3, 3])).drop 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_3_3 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 3, 3]) = false :=
  node_of_kids (spec1) [0, 3, 3] 8
    (any_drop_split _ _ 0 9 c_0_3_3x0
      (c_0_3_3x1))

theorem c_0_3_5x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 3, 5])).drop 0).take 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_3_5x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 3, 5])).drop 9).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_3_5 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 3, 5]) = false :=
  node_of_kids (spec1) [0, 3, 5] 8
    (any_drop_split _ _ 0 9 c_0_3_5x0
      (c_0_3_5x1))

theorem c_0_3_6x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 3, 6])).drop 0).take 18).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_3_6x1 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 3, 6])).drop 18).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_3_6 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 3, 6]) = false :=
  node_of_kids (spec1) [0, 3, 6] 8
    (any_drop_split _ _ 0 18 c_0_3_6x0
      (c_0_3_6x1))

theorem c_0_4_1x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 4, 1])).drop 0).take 3).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_4_1x2 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 4, 1])).drop 4).take 2).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_4_1x3 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 4, 1])).drop 6).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_4_1 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 4, 1]) = false :=
  node_of_kids (spec1) [0, 4, 1] 8
    (any_drop_split _ _ 0 3 c_0_4_1x0
      (any_drop_split _ _ 3 1 (heavy_step (spec1) [0, 4, 1] 3 8 n_0_4_1_3)
      (any_drop_split _ _ 4 2 c_0_4_1x2
      (c_0_4_1x3))))

theorem c_0_4_2x0 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 4, 2])).drop 0).take 4).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_4_2x1 :
    (((expand (spec1) 3 (nodeAt (spec1) [0, 4, 2])).drop 4).take 3).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem c_0_4_2x2 :
    ((expand (spec1) 3 (nodeAt (spec1) [0, 4, 2])).drop 7).any (dfsOpt (spec1) 8 4) = false := by
  decide +kernel

theorem n_0_4_2 :
    dfsOpt (spec1) 9 3 (nodeAt (spec1) [0, 4, 2]) = false :=
  node_of_kids (spec1) [0, 4, 2] 8
    (any_drop_split _ _ 0 4 c_0_4_2x0
      (any_drop_split _ _ 4 3 c_0_4_2x1
      (c_0_4_2x2)))

theorem c_0_1x0 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 1])).drop 0).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_1x8 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 1])).drop 8).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_1x11 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 1])).drop 11).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem t_0_1 :
    ((expand (spec1) 2 (nodeAt (spec1) [0, 1])).drop 13).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec1) 10 2 (nodeAt (spec1) [0, 1]) = false :=
  node_of_kids (spec1) [0, 1] 9
    (any_drop_split _ _ 0 1 c_0_1x0
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 1] 1 9 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0, 1] 2 9 n_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec1) [0, 1] 3 9 n_0_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec1) [0, 1] 4 9 n_0_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec1) [0, 1] 5 9 n_0_1_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec1) [0, 1] 6 9 n_0_1_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec1) [0, 1] 7 9 n_0_1_7)
      (any_drop_split _ _ 8 1 c_0_1x8
      (any_drop_split _ _ 9 1 (heavy_step (spec1) [0, 1] 9 9 n_0_1_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec1) [0, 1] 10 9 n_0_1_10)
      (any_drop_split _ _ 11 1 c_0_1x11
      (any_drop_split _ _ 12 1 (heavy_step (spec1) [0, 1] 12 9 n_0_1_12)
      (t_0_1))))))))))))))

theorem c_0_2x0 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 2])).drop 0).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_2x4 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 2])).drop 4).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_2x11 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 2])).drop 11).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem t_0_2 :
    ((expand (spec1) 2 (nodeAt (spec1) [0, 2])).drop 13).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem n_0_2 :
    dfsOpt (spec1) 10 2 (nodeAt (spec1) [0, 2]) = false :=
  node_of_kids (spec1) [0, 2] 9
    (any_drop_split _ _ 0 1 c_0_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 2] 1 9 n_0_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0, 2] 2 9 n_0_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec1) [0, 2] 3 9 n_0_2_3)
      (any_drop_split _ _ 4 1 c_0_2x4
      (any_drop_split _ _ 5 1 (heavy_step (spec1) [0, 2] 5 9 n_0_2_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec1) [0, 2] 6 9 n_0_2_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec1) [0, 2] 7 9 n_0_2_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec1) [0, 2] 8 9 n_0_2_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec1) [0, 2] 9 9 n_0_2_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec1) [0, 2] 10 9 n_0_2_10)
      (any_drop_split _ _ 11 1 c_0_2x11
      (any_drop_split _ _ 12 1 (heavy_step (spec1) [0, 2] 12 9 n_0_2_12)
      (t_0_2))))))))))))))

theorem c_0_3x0 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 3])).drop 0).take 2).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_3x3 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 3])).drop 4).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_3x6 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 3])).drop 7).take 2).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_3x7 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 3])).drop 9).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_3x8 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 3])).drop 10).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_3x9 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 3])).drop 11).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_3x10 :
    ((expand (spec1) 2 (nodeAt (spec1) [0, 3])).drop 12).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem n_0_3 :
    dfsOpt (spec1) 10 2 (nodeAt (spec1) [0, 3]) = false :=
  node_of_kids (spec1) [0, 3] 9
    (any_drop_split _ _ 0 2 c_0_3x0
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0, 3] 2 9 n_0_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec1) [0, 3] 3 9 n_0_3_3)
      (any_drop_split _ _ 4 1 c_0_3x3
      (any_drop_split _ _ 5 1 (heavy_step (spec1) [0, 3] 5 9 n_0_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec1) [0, 3] 6 9 n_0_3_6)
      (any_drop_split _ _ 7 2 c_0_3x6
      (any_drop_split _ _ 9 1 c_0_3x7
      (any_drop_split _ _ 10 1 c_0_3x8
      (any_drop_split _ _ 11 1 c_0_3x9
      (c_0_3x10)))))))))))

theorem c_0_4x0 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 4])).drop 0).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_4x3 :
    (((expand (spec1) 2 (nodeAt (spec1) [0, 4])).drop 3).take 1).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem c_0_4x4 :
    ((expand (spec1) 2 (nodeAt (spec1) [0, 4])).drop 4).any (dfsOpt (spec1) 9 3) = false := by
  decide +kernel

theorem n_0_4 :
    dfsOpt (spec1) 10 2 (nodeAt (spec1) [0, 4]) = false :=
  node_of_kids (spec1) [0, 4] 9
    (any_drop_split _ _ 0 1 c_0_4x0
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0, 4] 1 9 n_0_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0, 4] 2 9 n_0_4_2)
      (any_drop_split _ _ 3 1 c_0_4x3
      (c_0_4x4)))))

theorem c_0x0 :
    (((expand (spec1) 1 (nodeAt (spec1) [0])).drop 0).take 1).any (dfsOpt (spec1) 10 2) = false := by
  decide +kernel

theorem t_0 :
    ((expand (spec1) 1 (nodeAt (spec1) [0])).drop 5).any (dfsOpt (spec1) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec1) 11 1 (nodeAt (spec1) [0]) = false :=
  node_of_kids (spec1) [0] 10
    (any_drop_split _ _ 0 1 c_0x0
      (any_drop_split _ _ 1 1 (heavy_step (spec1) [0] 1 10 n_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec1) [0] 2 10 n_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec1) [0] 3 10 n_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec1) [0] 4 10 n_0_4)
      (t_0))))))

theorem t :
    ((expand (spec1) 0 (nodeAt (spec1) [])).drop 1).any (dfsOpt (spec1) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec1) 12 0 (nodeAt (spec1) []) = false :=
  node_of_kids (spec1) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec1) [] 0 11 n_0)
      (t))

theorem search : dfs (spec1) 12 0 init = false :=
  dfs_of_root _ _ n

end Traceless

end SevenGram

end Conway99
