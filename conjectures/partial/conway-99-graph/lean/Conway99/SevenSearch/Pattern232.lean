module

public import Conway99.SevenSearch.Pattern025

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace SevenGram

namespace Pattern232

open GramSearch

theorem c_0_1_0_0_2x0 :
    (((expand (spec2 2 3 2) 5 (nodeAt (spec2 2 3 2) [0, 1, 0, 0, 2])).drop 0).take 6).any (dfsOpt (spec2 2 3 2) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_0_2x1 :
    ((expand (spec2 2 3 2) 5 (nodeAt (spec2 2 3 2) [0, 1, 0, 0, 2])).drop 6).any (dfsOpt (spec2 2 3 2) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_0_2 :
    dfsOpt (spec2 2 3 2) 7 5 (nodeAt (spec2 2 3 2) [0, 1, 0, 0, 2]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 0, 0, 2] 6
    (any_drop_split _ _ 0 6 c_0_1_0_0_2x0
      (c_0_1_0_0_2x1))

theorem c_0_1_0_2_1x0 :
    (((expand (spec2 2 3 2) 5 (nodeAt (spec2 2 3 2) [0, 1, 0, 2, 1])).drop 0).take 6).any (dfsOpt (spec2 2 3 2) 6 6) = false := by
  decide +kernel

theorem c_0_1_0_2_1x1 :
    ((expand (spec2 2 3 2) 5 (nodeAt (spec2 2 3 2) [0, 1, 0, 2, 1])).drop 6).any (dfsOpt (spec2 2 3 2) 6 6) = false := by
  decide +kernel

theorem n_0_1_0_2_1 :
    dfsOpt (spec2 2 3 2) 7 5 (nodeAt (spec2 2 3 2) [0, 1, 0, 2, 1]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 0, 2, 1] 6
    (any_drop_split _ _ 0 6 c_0_1_0_2_1x0
      (c_0_1_0_2_1x1))

theorem c_0_1_3_1_2x0 :
    (((expand (spec2 2 3 2) 5 (nodeAt (spec2 2 3 2) [0, 1, 3, 1, 2])).drop 0).take 7).any (dfsOpt (spec2 2 3 2) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_1_2x1 :
    ((expand (spec2 2 3 2) 5 (nodeAt (spec2 2 3 2) [0, 1, 3, 1, 2])).drop 7).any (dfsOpt (spec2 2 3 2) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_1_2 :
    dfsOpt (spec2 2 3 2) 7 5 (nodeAt (spec2 2 3 2) [0, 1, 3, 1, 2]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 3, 1, 2] 6
    (any_drop_split _ _ 0 7 c_0_1_3_1_2x0
      (c_0_1_3_1_2x1))

theorem c_0_1_3_2_1x0 :
    (((expand (spec2 2 3 2) 5 (nodeAt (spec2 2 3 2) [0, 1, 3, 2, 1])).drop 0).take 7).any (dfsOpt (spec2 2 3 2) 6 6) = false := by
  decide +kernel

theorem c_0_1_3_2_1x1 :
    ((expand (spec2 2 3 2) 5 (nodeAt (spec2 2 3 2) [0, 1, 3, 2, 1])).drop 7).any (dfsOpt (spec2 2 3 2) 6 6) = false := by
  decide +kernel

theorem n_0_1_3_2_1 :
    dfsOpt (spec2 2 3 2) 7 5 (nodeAt (spec2 2 3 2) [0, 1, 3, 2, 1]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 3, 2, 1] 6
    (any_drop_split _ _ 0 7 c_0_1_3_2_1x0
      (c_0_1_3_2_1x1))

theorem c_0_0_0_0x0 :
    (((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 0, 0, 0])).drop 0).take 2).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem c_0_0_0_0x1 :
    ((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 0, 0, 0])).drop 2).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem n_0_0_0_0 :
    dfsOpt (spec2 2 3 2) 8 4 (nodeAt (spec2 2 3 2) [0, 0, 0, 0]) = false :=
  node_of_kids (spec2 2 3 2) [0, 0, 0, 0] 7
    (any_drop_split _ _ 0 2 c_0_0_0_0x0
      (c_0_0_0_0x1))

theorem c_0_0_1_0x0 :
    (((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 0, 1, 0])).drop 0).take 2).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem c_0_0_1_0x1 :
    ((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 0, 1, 0])).drop 2).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem n_0_0_1_0 :
    dfsOpt (spec2 2 3 2) 8 4 (nodeAt (spec2 2 3 2) [0, 0, 1, 0]) = false :=
  node_of_kids (spec2 2 3 2) [0, 0, 1, 0] 7
    (any_drop_split _ _ 0 2 c_0_0_1_0x0
      (c_0_0_1_0x1))

theorem c_0_1_0_0x0 :
    (((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 0, 0])).drop 0).take 2).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem t_0_1_0_0 :
    ((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 0, 0])).drop 3).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_0 :
    dfsOpt (spec2 2 3 2) 8 4 (nodeAt (spec2 2 3 2) [0, 1, 0, 0]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 0, 0] 7
    (any_drop_split _ _ 0 2 c_0_1_0_0x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 3 2) [0, 1, 0, 0] 2 7 n_0_1_0_0_2)
      (t_0_1_0_0)))

theorem c_0_1_0_2x0 :
    (((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 0, 2])).drop 0).take 1).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem c_0_1_0_2x2 :
    ((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 0, 2])).drop 2).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem n_0_1_0_2 :
    dfsOpt (spec2 2 3 2) 8 4 (nodeAt (spec2 2 3 2) [0, 1, 0, 2]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 0, 2] 7
    (any_drop_split _ _ 0 1 c_0_1_0_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 3 2) [0, 1, 0, 2] 1 7 n_0_1_0_2_1)
      (c_0_1_0_2x2)))

theorem c_0_1_1_2x0 :
    (((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 1, 2])).drop 0).take 5).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem c_0_1_1_2x1 :
    ((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 1, 2])).drop 5).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem n_0_1_1_2 :
    dfsOpt (spec2 2 3 2) 8 4 (nodeAt (spec2 2 3 2) [0, 1, 1, 2]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 1, 2] 7
    (any_drop_split _ _ 0 5 c_0_1_1_2x0
      (c_0_1_1_2x1))

theorem c_0_1_3_1x0 :
    (((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 3, 1])).drop 0).take 2).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem t_0_1_3_1 :
    ((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 3, 1])).drop 3).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_1 :
    dfsOpt (spec2 2 3 2) 8 4 (nodeAt (spec2 2 3 2) [0, 1, 3, 1]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 3, 1] 7
    (any_drop_split _ _ 0 2 c_0_1_3_1x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 3 2) [0, 1, 3, 1] 2 7 n_0_1_3_1_2)
      (t_0_1_3_1)))

theorem c_0_1_3_2x0 :
    (((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 3, 2])).drop 0).take 1).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem c_0_1_3_2x2 :
    ((expand (spec2 2 3 2) 4 (nodeAt (spec2 2 3 2) [0, 1, 3, 2])).drop 2).any (dfsOpt (spec2 2 3 2) 7 5) = false := by
  decide +kernel

theorem n_0_1_3_2 :
    dfsOpt (spec2 2 3 2) 8 4 (nodeAt (spec2 2 3 2) [0, 1, 3, 2]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 3, 2] 7
    (any_drop_split _ _ 0 1 c_0_1_3_2x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 3 2) [0, 1, 3, 2] 1 7 n_0_1_3_2_1)
      (c_0_1_3_2x2)))

theorem c_0_0_0x1 :
    (((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 0, 0])).drop 1).take 2).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem c_0_0_0x2 :
    ((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 0, 0])).drop 3).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (spec2 2 3 2) 9 3 (nodeAt (spec2 2 3 2) [0, 0, 0]) = false :=
  node_of_kids (spec2 2 3 2) [0, 0, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 3 2) [0, 0, 0] 0 8 n_0_0_0_0)
      (any_drop_split _ _ 1 2 c_0_0_0x1
      (c_0_0_0x2)))

theorem c_0_0_1x1 :
    (((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 0, 1])).drop 1).take 2).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem c_0_0_1x2 :
    ((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 0, 1])).drop 3).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (spec2 2 3 2) 9 3 (nodeAt (spec2 2 3 2) [0, 0, 1]) = false :=
  node_of_kids (spec2 2 3 2) [0, 0, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 3 2) [0, 0, 1] 0 8 n_0_0_1_0)
      (any_drop_split _ _ 1 2 c_0_0_1x1
      (c_0_0_1x2)))

theorem c_0_1_0x1 :
    (((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 1, 0])).drop 1).take 1).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem t_0_1_0 :
    ((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 1, 0])).drop 3).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem n_0_1_0 :
    dfsOpt (spec2 2 3 2) 9 3 (nodeAt (spec2 2 3 2) [0, 1, 0]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 3 2) [0, 1, 0] 0 8 n_0_1_0_0)
      (any_drop_split _ _ 1 1 c_0_1_0x1
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 3 2) [0, 1, 0] 2 8 n_0_1_0_2)
      (t_0_1_0))))

theorem c_0_1_1x0 :
    (((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 1, 1])).drop 0).take 2).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem c_0_1_1x2 :
    ((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 1, 1])).drop 3).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem n_0_1_1 :
    dfsOpt (spec2 2 3 2) 9 3 (nodeAt (spec2 2 3 2) [0, 1, 1]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 1] 8
    (any_drop_split _ _ 0 2 c_0_1_1x0
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 3 2) [0, 1, 1] 2 8 n_0_1_1_2)
      (c_0_1_1x2)))

theorem c_0_1_3x0 :
    (((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 1, 3])).drop 0).take 1).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem t_0_1_3 :
    ((expand (spec2 2 3 2) 3 (nodeAt (spec2 2 3 2) [0, 1, 3])).drop 3).any (dfsOpt (spec2 2 3 2) 8 4) = false := by
  decide +kernel

theorem n_0_1_3 :
    dfsOpt (spec2 2 3 2) 9 3 (nodeAt (spec2 2 3 2) [0, 1, 3]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1, 3] 8
    (any_drop_split _ _ 0 1 c_0_1_3x0
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 3 2) [0, 1, 3] 1 8 n_0_1_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec2 2 3 2) [0, 1, 3] 2 8 n_0_1_3_2)
      (t_0_1_3))))

theorem c_0_0x2 :
    ((expand (spec2 2 3 2) 2 (nodeAt (spec2 2 3 2) [0, 0])).drop 2).any (dfsOpt (spec2 2 3 2) 9 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec2 2 3 2) 10 2 (nodeAt (spec2 2 3 2) [0, 0]) = false :=
  node_of_kids (spec2 2 3 2) [0, 0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 3 2) [0, 0] 0 9 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 3 2) [0, 0] 1 9 n_0_0_1)
      (c_0_0x2)))

theorem c_0_1x2 :
    (((expand (spec2 2 3 2) 2 (nodeAt (spec2 2 3 2) [0, 1])).drop 2).take 1).any (dfsOpt (spec2 2 3 2) 9 3) = false := by
  decide +kernel

theorem c_0_1x4 :
    ((expand (spec2 2 3 2) 2 (nodeAt (spec2 2 3 2) [0, 1])).drop 4).any (dfsOpt (spec2 2 3 2) 9 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec2 2 3 2) 10 2 (nodeAt (spec2 2 3 2) [0, 1]) = false :=
  node_of_kids (spec2 2 3 2) [0, 1] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 3 2) [0, 1] 0 9 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 3 2) [0, 1] 1 9 n_0_1_1)
      (any_drop_split _ _ 2 1 c_0_1x2
      (any_drop_split _ _ 3 1 (heavy_step (spec2 2 3 2) [0, 1] 3 9 n_0_1_3)
      (c_0_1x4)))))

theorem t_0 :
    ((expand (spec2 2 3 2) 1 (nodeAt (spec2 2 3 2) [0])).drop 2).any (dfsOpt (spec2 2 3 2) 10 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec2 2 3 2) 11 1 (nodeAt (spec2 2 3 2) [0]) = false :=
  node_of_kids (spec2 2 3 2) [0] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 3 2) [0] 0 10 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec2 2 3 2) [0] 1 10 n_0_1)
      (t_0)))

theorem t :
    ((expand (spec2 2 3 2) 0 (nodeAt (spec2 2 3 2) [])).drop 1).any (dfsOpt (spec2 2 3 2) 11 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec2 2 3 2) 12 0 (nodeAt (spec2 2 3 2) []) = false :=
  node_of_kids (spec2 2 3 2) [] 11
    (any_drop_split _ _ 0 1 (heavy_step (spec2 2 3 2) [] 0 11 n_0)
      (t))

theorem search : dfs (spec2 2 3 2) 12 0 init = false :=
  dfs_of_root _ _ n

end Pattern232

end SevenGram

end Conway99
