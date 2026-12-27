module

public import Conway99.LineSpec

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1Second

open GramSearch

theorem c_0_1_5_16x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 16])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_16x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 16])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_16 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 1, 5, 16]) = false :=
  node_of_kids (specL 1 2) [0, 1, 5, 16] 5
    (any_drop_split _ _ 0 2 c_0_1_5_16x0
      (c_0_1_5_16x1))

theorem c_0_1_5_25x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 25])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_25x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 25])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_25 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 1, 5, 25]) = false :=
  node_of_kids (specL 1 2) [0, 1, 5, 25] 5
    (any_drop_split _ _ 0 2 c_0_1_5_25x0
      (c_0_1_5_25x1))

theorem c_0_1_5_37x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 37])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_37x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 37])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_37 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 1, 5, 37]) = false :=
  node_of_kids (specL 1 2) [0, 1, 5, 37] 5
    (any_drop_split _ _ 0 2 c_0_1_5_37x0
      (c_0_1_5_37x1))

theorem c_0_1_5_65x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 65])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_65x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 65])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_65 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 1, 5, 65]) = false :=
  node_of_kids (specL 1 2) [0, 1, 5, 65] 5
    (any_drop_split _ _ 0 2 c_0_1_5_65x0
      (c_0_1_5_65x1))

theorem c_0_1_5_68x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 68])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_68x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 68])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_68 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 1, 5, 68]) = false :=
  node_of_kids (specL 1 2) [0, 1, 5, 68] 5
    (any_drop_split _ _ 0 2 c_0_1_5_68x0
      (c_0_1_5_68x1))

theorem c_0_1_5_8x0 :
    (((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 8])).drop 0).take 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem c_0_1_5_8x1 :
    ((expand (specL 1 2) 4 (nodeAt (specL 1 2) [0, 1, 5, 8])).drop 2).any (dfsOpt (specL 1 2) 5 5) = false := by
  decide +kernel

theorem n_0_1_5_8 :
    dfsOpt (specL 1 2) 6 4 (nodeAt (specL 1 2) [0, 1, 5, 8]) = false :=
  node_of_kids (specL 1 2) [0, 1, 5, 8] 5
    (any_drop_split _ _ 0 2 c_0_1_5_8x0
      (c_0_1_5_8x1))

theorem c_0_0_0x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 0])).drop 0).take 22).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 0])).drop 22).take 38).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 0])).drop 60).take 28).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 0])).drop 88).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 0]) = false :=
  node_of_kids (specL 1 2) [0, 0, 0] 6
    (any_drop_split _ _ 0 22 c_0_0_0x0
      (any_drop_split _ _ 22 38 c_0_0_0x1
      (any_drop_split _ _ 60 28 c_0_0_0x2
      (c_0_0_0x3))))

theorem c_0_0_12x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 12])).drop 0).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 12])).drop 17).take 25).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 12])).drop 42).take 13).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_12x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 12])).drop 55).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_12 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 12]) = false :=
  node_of_kids (specL 1 2) [0, 0, 12] 6
    (any_drop_split _ _ 0 17 c_0_0_12x0
      (any_drop_split _ _ 17 25 c_0_0_12x1
      (any_drop_split _ _ 42 13 c_0_0_12x2
      (c_0_0_12x3))))

theorem c_0_0_2x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 2])).drop 0).take 44).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_2x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 2])).drop 44).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 2]) = false :=
  node_of_kids (specL 1 2) [0, 0, 2] 6
    (any_drop_split _ _ 0 44 c_0_0_2x0
      (c_0_0_2x1))

theorem c_0_0_5x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 5])).drop 0).take 32).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 5])).drop 32).take 18).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 5])).drop 50).take 18).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 5])).drop 68).take 10).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_0_5x4 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 0, 5])).drop 78).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_0_5 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 0, 5]) = false :=
  node_of_kids (specL 1 2) [0, 0, 5] 6
    (any_drop_split _ _ 0 32 c_0_0_5x0
      (any_drop_split _ _ 32 18 c_0_0_5x1
      (any_drop_split _ _ 50 18 c_0_0_5x2
      (any_drop_split _ _ 68 10 c_0_0_5x3
      (c_0_0_5x4)))))

theorem c_0_1_1x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 1])).drop 0).take 31).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 1])).drop 31).take 18).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 1])).drop 49).take 25).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x3 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 1])).drop 74).take 9).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_1x4 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 1])).drop 83).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 1]) = false :=
  node_of_kids (specL 1 2) [0, 1, 1] 6
    (any_drop_split _ _ 0 31 c_0_1_1x0
      (any_drop_split _ _ 31 18 c_0_1_1x1
      (any_drop_split _ _ 49 25 c_0_1_1x2
      (any_drop_split _ _ 74 9 c_0_1_1x3
      (c_0_1_1x4)))))

theorem c_0_1_2x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 2])).drop 0).take 27).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 2])).drop 27).take 27).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 2])).drop 54).take 16).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 2])).drop 70).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 2]) = false :=
  node_of_kids (specL 1 2) [0, 1, 2] 6
    (any_drop_split _ _ 0 27 c_0_1_2x0
      (any_drop_split _ _ 27 27 c_0_1_2x1
      (any_drop_split _ _ 54 16 c_0_1_2x2
      (c_0_1_2x3))))

theorem c_0_1_3x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 3])).drop 0).take 31).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 3])).drop 31).take 20).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 3])).drop 51).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 3]) = false :=
  node_of_kids (specL 1 2) [0, 1, 3] 6
    (any_drop_split _ _ 0 31 c_0_1_3x0
      (any_drop_split _ _ 31 20 c_0_1_3x1
      (c_0_1_3x2)))

theorem c_0_1_5x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 0).take 8).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 9).take 7).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x4 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 17).take 8).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x6 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 26).take 11).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x8 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 38).take 11).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x9 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 49).take 14).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x10 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 63).take 2).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x12 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 66).take 2).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x14 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 69).take 13).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x15 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 82).take 4).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_1_5x16 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 1, 5])).drop 86).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_1_5 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 1, 5]) = false :=
  node_of_kids (specL 1 2) [0, 1, 5] 6
    (any_drop_split _ _ 0 8 c_0_1_5x0
      (any_drop_split _ _ 8 1 (heavy_step (specL 1 2) [0, 1, 5] 8 6 n_0_1_5_8)
      (any_drop_split _ _ 9 7 c_0_1_5x2
      (any_drop_split _ _ 16 1 (heavy_step (specL 1 2) [0, 1, 5] 16 6 n_0_1_5_16)
      (any_drop_split _ _ 17 8 c_0_1_5x4
      (any_drop_split _ _ 25 1 (heavy_step (specL 1 2) [0, 1, 5] 25 6 n_0_1_5_25)
      (any_drop_split _ _ 26 11 c_0_1_5x6
      (any_drop_split _ _ 37 1 (heavy_step (specL 1 2) [0, 1, 5] 37 6 n_0_1_5_37)
      (any_drop_split _ _ 38 11 c_0_1_5x8
      (any_drop_split _ _ 49 14 c_0_1_5x9
      (any_drop_split _ _ 63 2 c_0_1_5x10
      (any_drop_split _ _ 65 1 (heavy_step (specL 1 2) [0, 1, 5] 65 6 n_0_1_5_65)
      (any_drop_split _ _ 66 2 c_0_1_5x12
      (any_drop_split _ _ 68 1 (heavy_step (specL 1 2) [0, 1, 5] 68 6 n_0_1_5_68)
      (any_drop_split _ _ 69 13 c_0_1_5x14
      (any_drop_split _ _ 82 4 c_0_1_5x15
      (c_0_1_5x16)))))))))))))))))

theorem c_0_2_0x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 0])).drop 0).take 45).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_0x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 0])).drop 45).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_0 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 0]) = false :=
  node_of_kids (specL 1 2) [0, 2, 0] 6
    (any_drop_split _ _ 0 45 c_0_2_0x0
      (c_0_2_0x1))

theorem c_0_2_11x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 11])).drop 0).take 16).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 11])).drop 16).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x2 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 11])).drop 33).take 12).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_11x3 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 11])).drop 45).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_11 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 11]) = false :=
  node_of_kids (specL 1 2) [0, 2, 11] 6
    (any_drop_split _ _ 0 16 c_0_2_11x0
      (any_drop_split _ _ 16 17 c_0_2_11x1
      (any_drop_split _ _ 33 12 c_0_2_11x2
      (c_0_2_11x3))))

theorem c_0_2_8x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 8])).drop 0).take 43).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_2_8x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 2, 8])).drop 43).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_2_8 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 2, 8]) = false :=
  node_of_kids (specL 1 2) [0, 2, 8] 6
    (any_drop_split _ _ 0 43 c_0_2_8x0
      (c_0_2_8x1))

theorem c_0_3_4x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 4])).drop 0).take 17).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x1 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 4])).drop 17).take 28).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_4x2 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 4])).drop 45).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_4 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 3, 4]) = false :=
  node_of_kids (specL 1 2) [0, 3, 4] 6
    (any_drop_split _ _ 0 17 c_0_3_4x0
      (any_drop_split _ _ 17 28 c_0_3_4x1
      (c_0_3_4x2)))

theorem c_0_3_7x0 :
    (((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 7])).drop 0).take 25).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem c_0_3_7x1 :
    ((expand (specL 1 2) 3 (nodeAt (specL 1 2) [0, 3, 7])).drop 25).any (dfsOpt (specL 1 2) 6 4) = false := by
  decide +kernel

theorem n_0_3_7 :
    dfsOpt (specL 1 2) 7 3 (nodeAt (specL 1 2) [0, 3, 7]) = false :=
  node_of_kids (specL 1 2) [0, 3, 7] 6
    (any_drop_split _ _ 0 25 c_0_3_7x0
      (c_0_3_7x1))

end Triple1Second

end LineGram

end Conway99
