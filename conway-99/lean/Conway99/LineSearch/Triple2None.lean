module

public import Conway99.LineSearch.Triple2NoneC
public import Conway99.LineSearch.Triple2NoneD

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple2None

open GramSearch

theorem c_0_0x3 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 0])).drop 3).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_0x7 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 0])).drop 7).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_0x11 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 0])).drop 11).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_0x12 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 0])).drop 12).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_0x13 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 0])).drop 13).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_0x14 :
    ((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 0])).drop 14).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (specL 2 0) 8 2 (nodeAt (specL 2 0) [0, 0]) = false :=
  node_of_kids (specL 2 0) [0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 0) [0, 0] 0 7 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 0) [0, 0] 1 7 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 0) [0, 0] 2 7 n_0_0_2)
      (any_drop_split _ _ 3 1 c_0_0x3
      (any_drop_split _ _ 4 1 (heavy_step (specL 2 0) [0, 0] 4 7 n_0_0_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 2 0) [0, 0] 5 7 n_0_0_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 2 0) [0, 0] 6 7 n_0_0_6)
      (any_drop_split _ _ 7 1 c_0_0x7
      (any_drop_split _ _ 8 1 (heavy_step (specL 2 0) [0, 0] 8 7 n_0_0_8)
      (any_drop_split _ _ 9 1 (heavy_step (specL 2 0) [0, 0] 9 7 n_0_0_9)
      (any_drop_split _ _ 10 1 (heavy_step (specL 2 0) [0, 0] 10 7 n_0_0_10)
      (any_drop_split _ _ 11 1 c_0_0x11
      (any_drop_split _ _ 12 1 c_0_0x12
      (any_drop_split _ _ 13 1 c_0_0x13
      (c_0_0x14)))))))))))))))

theorem c_0_1x7 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 1])).drop 7).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_1x10 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 1])).drop 10).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_1x11 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 1])).drop 11).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_1x13 :
    ((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 1])).drop 13).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (specL 2 0) 8 2 (nodeAt (specL 2 0) [0, 1]) = false :=
  node_of_kids (specL 2 0) [0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 0) [0, 1] 0 7 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 0) [0, 1] 1 7 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 0) [0, 1] 2 7 n_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 2 0) [0, 1] 3 7 n_0_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (specL 2 0) [0, 1] 4 7 n_0_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 2 0) [0, 1] 5 7 n_0_1_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 2 0) [0, 1] 6 7 n_0_1_6)
      (any_drop_split _ _ 7 1 c_0_1x7
      (any_drop_split _ _ 8 1 (heavy_step (specL 2 0) [0, 1] 8 7 n_0_1_8)
      (any_drop_split _ _ 9 1 (heavy_step (specL 2 0) [0, 1] 9 7 n_0_1_9)
      (any_drop_split _ _ 10 1 c_0_1x10
      (any_drop_split _ _ 11 1 c_0_1x11
      (any_drop_split _ _ 12 1 (heavy_step (specL 2 0) [0, 1] 12 7 n_0_1_12)
      (c_0_1x13))))))))))))))

theorem c_0_2x3 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 2])).drop 3).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_2x6 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 2])).drop 6).take 1).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_2x9 :
    (((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 2])).drop 9).take 3).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem c_0_2x10 :
    ((expand (specL 2 0) 2 (nodeAt (specL 2 0) [0, 2])).drop 12).any (dfsOpt (specL 2 0) 7 3) = false := by
  decide +kernel

theorem n_0_2 :
    dfsOpt (specL 2 0) 8 2 (nodeAt (specL 2 0) [0, 2]) = false :=
  node_of_kids (specL 2 0) [0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 0) [0, 2] 0 7 n_0_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 0) [0, 2] 1 7 n_0_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 0) [0, 2] 2 7 n_0_2_2)
      (any_drop_split _ _ 3 1 c_0_2x3
      (any_drop_split _ _ 4 1 (heavy_step (specL 2 0) [0, 2] 4 7 n_0_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 2 0) [0, 2] 5 7 n_0_2_5)
      (any_drop_split _ _ 6 1 c_0_2x6
      (any_drop_split _ _ 7 1 (heavy_step (specL 2 0) [0, 2] 7 7 n_0_2_7)
      (any_drop_split _ _ 8 1 (heavy_step (specL 2 0) [0, 2] 8 7 n_0_2_8)
      (any_drop_split _ _ 9 3 c_0_2x9
      (c_0_2x10)))))))))))

theorem t_0 :
    ((expand (specL 2 0) 1 (nodeAt (specL 2 0) [0])).drop 3).any (dfsOpt (specL 2 0) 8 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (specL 2 0) 9 1 (nodeAt (specL 2 0) [0]) = false :=
  node_of_kids (specL 2 0) [0] 8
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 0) [0] 0 8 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 2 0) [0] 1 8 n_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 2 0) [0] 2 8 n_0_2)
      (t_0))))

theorem t :
    ((expand (specL 2 0) 0 (nodeAt (specL 2 0) [])).drop 1).any (dfsOpt (specL 2 0) 9 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (specL 2 0) 10 0 (nodeAt (specL 2 0) []) = false :=
  node_of_kids (specL 2 0) [] 9
    (any_drop_split _ _ 0 1 (heavy_step (specL 2 0) [] 0 9 n_0)
      (t))

theorem search : dfs (specL 2 0) 10 0 init = false :=
  dfs_of_root _ _ n

end Triple2None

end LineGram

end Conway99
