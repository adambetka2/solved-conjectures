module

public import Conway99.LineSearch.Triple1SecondC
public import Conway99.LineSearch.Triple1SecondD

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace LineGram

namespace Triple1Second

open GramSearch

theorem t_0_0 :
    ((expand (specL 1 2) 2 (nodeAt (specL 1 2) [0, 0])).drop 15).any (dfsOpt (specL 1 2) 7 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (specL 1 2) 8 2 (nodeAt (specL 1 2) [0, 0]) = false :=
  node_of_kids (specL 1 2) [0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 1 2) [0, 0] 0 7 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 1 2) [0, 0] 1 7 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 1 2) [0, 0] 2 7 n_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 1 2) [0, 0] 3 7 n_0_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (specL 1 2) [0, 0] 4 7 n_0_0_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 1 2) [0, 0] 5 7 n_0_0_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 1 2) [0, 0] 6 7 n_0_0_6)
      (any_drop_split _ _ 7 1 (heavy_step (specL 1 2) [0, 0] 7 7 n_0_0_7)
      (any_drop_split _ _ 8 1 (heavy_step (specL 1 2) [0, 0] 8 7 n_0_0_8)
      (any_drop_split _ _ 9 1 (heavy_step (specL 1 2) [0, 0] 9 7 n_0_0_9)
      (any_drop_split _ _ 10 1 (heavy_step (specL 1 2) [0, 0] 10 7 n_0_0_10)
      (any_drop_split _ _ 11 1 (heavy_step (specL 1 2) [0, 0] 11 7 n_0_0_11)
      (any_drop_split _ _ 12 1 (heavy_step (specL 1 2) [0, 0] 12 7 n_0_0_12)
      (any_drop_split _ _ 13 1 (heavy_step (specL 1 2) [0, 0] 13 7 n_0_0_13)
      (any_drop_split _ _ 14 1 (heavy_step (specL 1 2) [0, 0] 14 7 n_0_0_14)
      (t_0_0))))))))))))))))

theorem t_0_1 :
    ((expand (specL 1 2) 2 (nodeAt (specL 1 2) [0, 1])).drop 15).any (dfsOpt (specL 1 2) 7 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (specL 1 2) 8 2 (nodeAt (specL 1 2) [0, 1]) = false :=
  node_of_kids (specL 1 2) [0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 1 2) [0, 1] 0 7 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 1 2) [0, 1] 1 7 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 1 2) [0, 1] 2 7 n_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 1 2) [0, 1] 3 7 n_0_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (specL 1 2) [0, 1] 4 7 n_0_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 1 2) [0, 1] 5 7 n_0_1_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 1 2) [0, 1] 6 7 n_0_1_6)
      (any_drop_split _ _ 7 1 (heavy_step (specL 1 2) [0, 1] 7 7 n_0_1_7)
      (any_drop_split _ _ 8 1 (heavy_step (specL 1 2) [0, 1] 8 7 n_0_1_8)
      (any_drop_split _ _ 9 1 (heavy_step (specL 1 2) [0, 1] 9 7 n_0_1_9)
      (any_drop_split _ _ 10 1 (heavy_step (specL 1 2) [0, 1] 10 7 n_0_1_10)
      (any_drop_split _ _ 11 1 (heavy_step (specL 1 2) [0, 1] 11 7 n_0_1_11)
      (any_drop_split _ _ 12 1 (heavy_step (specL 1 2) [0, 1] 12 7 n_0_1_12)
      (any_drop_split _ _ 13 1 (heavy_step (specL 1 2) [0, 1] 13 7 n_0_1_13)
      (any_drop_split _ _ 14 1 (heavy_step (specL 1 2) [0, 1] 14 7 n_0_1_14)
      (t_0_1))))))))))))))))

theorem t_0_2 :
    ((expand (specL 1 2) 2 (nodeAt (specL 1 2) [0, 2])).drop 13).any (dfsOpt (specL 1 2) 7 3) = false := by
  decide +kernel

theorem n_0_2 :
    dfsOpt (specL 1 2) 8 2 (nodeAt (specL 1 2) [0, 2]) = false :=
  node_of_kids (specL 1 2) [0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 1 2) [0, 2] 0 7 n_0_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 1 2) [0, 2] 1 7 n_0_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 1 2) [0, 2] 2 7 n_0_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 1 2) [0, 2] 3 7 n_0_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (specL 1 2) [0, 2] 4 7 n_0_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 1 2) [0, 2] 5 7 n_0_2_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 1 2) [0, 2] 6 7 n_0_2_6)
      (any_drop_split _ _ 7 1 (heavy_step (specL 1 2) [0, 2] 7 7 n_0_2_7)
      (any_drop_split _ _ 8 1 (heavy_step (specL 1 2) [0, 2] 8 7 n_0_2_8)
      (any_drop_split _ _ 9 1 (heavy_step (specL 1 2) [0, 2] 9 7 n_0_2_9)
      (any_drop_split _ _ 10 1 (heavy_step (specL 1 2) [0, 2] 10 7 n_0_2_10)
      (any_drop_split _ _ 11 1 (heavy_step (specL 1 2) [0, 2] 11 7 n_0_2_11)
      (any_drop_split _ _ 12 1 (heavy_step (specL 1 2) [0, 2] 12 7 n_0_2_12)
      (t_0_2))))))))))))))

theorem t_0_3 :
    ((expand (specL 1 2) 2 (nodeAt (specL 1 2) [0, 3])).drop 8).any (dfsOpt (specL 1 2) 7 3) = false := by
  decide +kernel

theorem n_0_3 :
    dfsOpt (specL 1 2) 8 2 (nodeAt (specL 1 2) [0, 3]) = false :=
  node_of_kids (specL 1 2) [0, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (specL 1 2) [0, 3] 0 7 n_0_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 1 2) [0, 3] 1 7 n_0_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 1 2) [0, 3] 2 7 n_0_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 1 2) [0, 3] 3 7 n_0_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (specL 1 2) [0, 3] 4 7 n_0_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (specL 1 2) [0, 3] 5 7 n_0_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (specL 1 2) [0, 3] 6 7 n_0_3_6)
      (any_drop_split _ _ 7 1 (heavy_step (specL 1 2) [0, 3] 7 7 n_0_3_7)
      (t_0_3)))))))))

theorem c_0x4 :
    ((expand (specL 1 2) 1 (nodeAt (specL 1 2) [0])).drop 4).any (dfsOpt (specL 1 2) 8 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (specL 1 2) 9 1 (nodeAt (specL 1 2) [0]) = false :=
  node_of_kids (specL 1 2) [0] 8
    (any_drop_split _ _ 0 1 (heavy_step (specL 1 2) [0] 0 8 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specL 1 2) [0] 1 8 n_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specL 1 2) [0] 2 8 n_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (specL 1 2) [0] 3 8 n_0_3)
      (c_0x4)))))

theorem t :
    ((expand (specL 1 2) 0 (nodeAt (specL 1 2) [])).drop 1).any (dfsOpt (specL 1 2) 9 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (specL 1 2) 10 0 (nodeAt (specL 1 2) []) = false :=
  node_of_kids (specL 1 2) [] 9
    (any_drop_split _ _ 0 1 (heavy_step (specL 1 2) [] 0 9 n_0)
      (t))

theorem search : dfs (specL 1 2) 10 0 init = false :=
  dfs_of_root _ _ n

end Triple1Second

end LineGram

end Conway99
