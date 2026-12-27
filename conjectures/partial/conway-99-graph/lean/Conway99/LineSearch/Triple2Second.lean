module

public import Conway99.LineSearch.Triple2SecondC
public import Conway99.LineSearch.Triple2SecondD

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2Second

open GramSearch

theorem c_0_0x4 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 0])).drop 4).take 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_0x9 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 0])).drop 9).take 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_0x13 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 0])).drop 13).take 2).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_0x16 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 0])).drop 17).take 3).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_0x17 :
    ((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 0])).drop 20).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (specL 2 2) 8 2 (nodeAt (specL 2 2) [0, 0]) = false :=
  node_of_kids (specL 2 2) [0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 2) [0, 0] 0 7 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 2) [0, 0] 1 7 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 2) [0, 0] 2 7 n_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 2 2) [0, 0] 3 7 n_0_0_3)
      (any_drop_split _ _ 4 1 c_0_0x4
      (any_drop_split _ _ 5 1 (heavy_step (specL 2 2) [0, 0] 5 7 n_0_0_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 2 2) [0, 0] 6 7 n_0_0_6)
      (any_drop_split _ _ 7 1 (heavy_step (specL 2 2) [0, 0] 7 7 n_0_0_7)
      (any_drop_split _ _ 8 1 (heavy_step (specL 2 2) [0, 0] 8 7 n_0_0_8)
      (any_drop_split _ _ 9 1 c_0_0x9
      (any_drop_split _ _ 10 1 (heavy_step (specL 2 2) [0, 0] 10 7 n_0_0_10)
      (any_drop_split _ _ 11 1 (heavy_step (specL 2 2) [0, 0] 11 7 n_0_0_11)
      (any_drop_split _ _ 12 1 (heavy_step (specL 2 2) [0, 0] 12 7 n_0_0_12)
      (any_drop_split _ _ 13 2 c_0_0x13
      (any_drop_split _ _ 15 1 (heavy_step (specL 2 2) [0, 0] 15 7 n_0_0_15)
      (any_drop_split _ _ 16 1 (heavy_step (specL 2 2) [0, 0] 16 7 n_0_0_16)
      (any_drop_split _ _ 17 3 c_0_0x16
      (c_0_0x17))))))))))))))))))

theorem c_0_1x4 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 1])).drop 4).take 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_1x9 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 1])).drop 9).take 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_1x13 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 1])).drop 13).take 2).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_1x16 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 1])).drop 17).take 2).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_1x17 :
    ((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 1])).drop 19).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (specL 2 2) 8 2 (nodeAt (specL 2 2) [0, 1]) = false :=
  node_of_kids (specL 2 2) [0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 2) [0, 1] 0 7 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 2) [0, 1] 1 7 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 2) [0, 1] 2 7 n_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 2 2) [0, 1] 3 7 n_0_1_3)
      (any_drop_split _ _ 4 1 c_0_1x4
      (any_drop_split _ _ 5 1 (heavy_step (specL 2 2) [0, 1] 5 7 n_0_1_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 2 2) [0, 1] 6 7 n_0_1_6)
      (any_drop_split _ _ 7 1 (heavy_step (specL 2 2) [0, 1] 7 7 n_0_1_7)
      (any_drop_split _ _ 8 1 (heavy_step (specL 2 2) [0, 1] 8 7 n_0_1_8)
      (any_drop_split _ _ 9 1 c_0_1x9
      (any_drop_split _ _ 10 1 (heavy_step (specL 2 2) [0, 1] 10 7 n_0_1_10)
      (any_drop_split _ _ 11 1 (heavy_step (specL 2 2) [0, 1] 11 7 n_0_1_11)
      (any_drop_split _ _ 12 1 (heavy_step (specL 2 2) [0, 1] 12 7 n_0_1_12)
      (any_drop_split _ _ 13 2 c_0_1x13
      (any_drop_split _ _ 15 1 (heavy_step (specL 2 2) [0, 1] 15 7 n_0_1_15)
      (any_drop_split _ _ 16 1 (heavy_step (specL 2 2) [0, 1] 16 7 n_0_1_16)
      (any_drop_split _ _ 17 2 c_0_1x16
      (c_0_1x17))))))))))))))))))

theorem c_0_2x4 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 2])).drop 4).take 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_2x8 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 2])).drop 8).take 2).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_2x12 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 2])).drop 13).take 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_2x14 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 2])).drop 15).take 2).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_2x15 :
    ((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 2])).drop 17).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem n_0_2 :
    dfsOpt (specL 2 2) 8 2 (nodeAt (specL 2 2) [0, 2]) = false :=
  node_of_kids (specL 2 2) [0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 2) [0, 2] 0 7 n_0_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 2) [0, 2] 1 7 n_0_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 2) [0, 2] 2 7 n_0_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 2 2) [0, 2] 3 7 n_0_2_3)
      (any_drop_split _ _ 4 1 c_0_2x4
      (any_drop_split _ _ 5 1 (heavy_step (specL 2 2) [0, 2] 5 7 n_0_2_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 2 2) [0, 2] 6 7 n_0_2_6)
      (any_drop_split _ _ 7 1 (heavy_step (specL 2 2) [0, 2] 7 7 n_0_2_7)
      (any_drop_split _ _ 8 2 c_0_2x8
      (any_drop_split _ _ 10 1 (heavy_step (specL 2 2) [0, 2] 10 7 n_0_2_10)
      (any_drop_split _ _ 11 1 (heavy_step (specL 2 2) [0, 2] 11 7 n_0_2_11)
      (any_drop_split _ _ 12 1 (heavy_step (specL 2 2) [0, 2] 12 7 n_0_2_12)
      (any_drop_split _ _ 13 1 c_0_2x12
      (any_drop_split _ _ 14 1 (heavy_step (specL 2 2) [0, 2] 14 7 n_0_2_14)
      (any_drop_split _ _ 15 2 c_0_2x14
      (c_0_2x15))))))))))))))))

theorem c_0_3x3 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 3])).drop 3).take 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_3x7 :
    (((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 3])).drop 7).take 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem c_0_3x10 :
    ((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 3])).drop 10).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem n_0_3 :
    dfsOpt (specL 2 2) 8 2 (nodeAt (specL 2 2) [0, 3]) = false :=
  node_of_kids (specL 2 2) [0, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 2) [0, 3] 0 7 n_0_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 2) [0, 3] 1 7 n_0_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 2) [0, 3] 2 7 n_0_3_2)
      (any_drop_split _ _ 3 1 c_0_3x3
      (any_drop_split _ _ 4 1 (heavy_step (specL 2 2) [0, 3] 4 7 n_0_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 2 2) [0, 3] 5 7 n_0_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 2 2) [0, 3] 6 7 n_0_3_6)
      (any_drop_split _ _ 7 1 c_0_3x7
      (any_drop_split _ _ 8 1 (heavy_step (specL 2 2) [0, 3] 8 7 n_0_3_8)
      (any_drop_split _ _ 9 1 (heavy_step (specL 2 2) [0, 3] 9 7 n_0_3_9)
      (c_0_3x10)))))))))))

theorem t_0_4 :
    ((expand (specL 2 2) 2 (nodeAt (specL 2 2) [0, 4])).drop 1).any (dfsOpt (specL 2 2) 7 3) = false := by
  decide +kernel

theorem n_0_4 :
    dfsOpt (specL 2 2) 8 2 (nodeAt (specL 2 2) [0, 4]) = false :=
  node_of_kids (specL 2 2) [0, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 2) [0, 4] 0 7 n_0_4_0)
      (t_0_4))

theorem t_0 :
    ((expand (specL 2 2) 1 (nodeAt (specL 2 2) [0])).drop 5).any (dfsOpt (specL 2 2) 8 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (specL 2 2) 9 1 (nodeAt (specL 2 2) [0]) = false :=
  node_of_kids (specL 2 2) [0] 8
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 2) [0] 0 8 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 2) [0] 1 8 n_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 2) [0] 2 8 n_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 2 2) [0] 3 8 n_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (specL 2 2) [0] 4 8 n_0_4)
      (t_0))))))

theorem t :
    ((expand (specL 2 2) 0 (nodeAt (specL 2 2) [])).drop 1).any (dfsOpt (specL 2 2) 9 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (specL 2 2) 10 0 (nodeAt (specL 2 2) []) = false :=
  node_of_kids (specL 2 2) [] 9
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 2) [] 0 9 n_0)
      (t))

theorem search : dfs (specL 2 2) 10 0 init = false :=
  dfs_of_root _ _ n

end Triple2Second

end LineGram

end Conway99
