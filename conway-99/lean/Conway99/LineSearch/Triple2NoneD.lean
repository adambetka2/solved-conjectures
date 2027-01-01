module

public import Conway99.LineSearch.Triple2NoneB

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2None

open GramSearch

theorem c_0_0_0x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 0])).drop 0).take 22).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 0])).drop 22).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 0])).drop 34).take 13).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x3 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 0])).drop 47).take 12).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_0x4 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 0])).drop 59).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 0]) = false :=
  node_of_kids (specL 2 0) [0, 0, 0] 6
    (any_drop_split _ _ 0 22 c_0_0_0x0
      (any_drop_split _ _ 22 12 c_0_0_0x1
      (any_drop_split _ _ 34 13 c_0_0_0x2
      (any_drop_split _ _ 47 12 c_0_0_0x3
      (c_0_0_0x4)))))

theorem c_0_0_10x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 10])).drop 0).take 17).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_10x1 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 10])).drop 17).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_10 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 10]) = false :=
  node_of_kids (specL 2 0) [0, 0, 10] 6
    (any_drop_split _ _ 0 17 c_0_0_10x0
      (c_0_0_10x1))

theorem c_0_0_4x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 4])).drop 0).take 21).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 4])).drop 21).take 18).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x2 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 4])).drop 39).take 11).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_0_4x3 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 0, 4])).drop 50).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 0, 4]) = false :=
  node_of_kids (specL 2 0) [0, 0, 4] 6
    (any_drop_split _ _ 0 21 c_0_0_4x0
      (any_drop_split _ _ 21 18 c_0_0_4x1
      (any_drop_split _ _ 39 11 c_0_0_4x2
      (c_0_0_4x3))))

theorem c_0_1_12x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 12])).drop 0).take 7).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 12])).drop 7).take 6).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_12x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 12])).drop 13).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_12 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 12]) = false :=
  node_of_kids (specL 2 0) [0, 1, 12] 6
    (any_drop_split _ _ 0 7 c_0_1_12x0
      (any_drop_split _ _ 7 6 c_0_1_12x1
      (c_0_1_12x2)))

theorem c_0_1_2x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 2])).drop 0).take 20).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 2])).drop 20).take 15).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_2x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 2])).drop 35).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_2 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 2]) = false :=
  node_of_kids (specL 2 0) [0, 1, 2] 6
    (any_drop_split _ _ 0 20 c_0_1_2x0
      (any_drop_split _ _ 20 15 c_0_1_2x1
      (c_0_1_2x2)))

theorem c_0_1_3x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 3])).drop 0).take 8).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_3x1 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 3])).drop 8).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 3]) = false :=
  node_of_kids (specL 2 0) [0, 1, 3] 6
    (any_drop_split _ _ 0 8 c_0_1_3x0
      (c_0_1_3x1))

theorem c_0_1_8x0 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 8])).drop 0).take 19).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x1 :
    (((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 8])).drop 19).take 11).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem c_0_1_8x2 :
    ((expand (specL 2 0) 3 (nodeAt (specL 2 0) [0, 1, 8])).drop 30).any (dfsOpt (specL 2 0) 6 4) = false := by
  decide +kernel

theorem n_0_1_8 :
    dfsOpt (specL 2 0) 7 3 (nodeAt (specL 2 0) [0, 1, 8]) = false :=
  node_of_kids (specL 2 0) [0, 1, 8] 6
    (any_drop_split _ _ 0 19 c_0_1_8x0
      (any_drop_split _ _ 19 11 c_0_1_8x1
      (c_0_1_8x2)))

end Triple2None

end LineGram

end Conway99
