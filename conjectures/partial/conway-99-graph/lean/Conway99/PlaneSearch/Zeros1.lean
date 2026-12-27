module

public import Conway99.PlaneSearch.Zeros1G
public import Conway99.PlaneSearch.Zeros1H

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace PlaneGram

namespace Zeros1

open GramSearch

theorem t_0_0_0 :
    ((expand (specP 1 4) 3 (nodeAt (specP 1 4) [0, 0, 0])).drop 22).any (dfsOpt (specP 1 4) 7 4) = false := by
  decide +kernel

theorem n_0_0_0 :
    dfsOpt (specP 1 4) 8 3 (nodeAt (specP 1 4) [0, 0, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0, 0] 7
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 0] 0 7 n_0_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 0] 1 7 n_0_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 0] 2 7 n_0_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 0] 3 7 n_0_0_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 0] 4 7 n_0_0_0_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 0] 5 7 n_0_0_0_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 1 4) [0, 0, 0] 6 7 n_0_0_0_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 0] 7 7 n_0_0_0_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 0] 8 7 n_0_0_0_8)
      (any_drop_split _ _ 9 1 (heavy_step (specP 1 4) [0, 0, 0] 9 7 n_0_0_0_9)
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 0] 10 7 n_0_0_0_10)
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 0] 11 7 n_0_0_0_11)
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 0] 12 7 n_0_0_0_12)
      (any_drop_split _ _ 13 1 (heavy_step (specP 1 4) [0, 0, 0] 13 7 n_0_0_0_13)
      (any_drop_split _ _ 14 1 (heavy_step (specP 1 4) [0, 0, 0] 14 7 n_0_0_0_14)
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 0] 15 7 n_0_0_0_15)
      (any_drop_split _ _ 16 1 (heavy_step (specP 1 4) [0, 0, 0] 16 7 n_0_0_0_16)
      (any_drop_split _ _ 17 1 (heavy_step (specP 1 4) [0, 0, 0] 17 7 n_0_0_0_17)
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 0] 18 7 n_0_0_0_18)
      (any_drop_split _ _ 19 1 (heavy_step (specP 1 4) [0, 0, 0] 19 7 n_0_0_0_19)
      (any_drop_split _ _ 20 1 (heavy_step (specP 1 4) [0, 0, 0] 20 7 n_0_0_0_20)
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 0] 21 7 n_0_0_0_21)
      (t_0_0_0)))))))))))))))))))))))

theorem t_0_0_1 :
    ((expand (specP 1 4) 3 (nodeAt (specP 1 4) [0, 0, 1])).drop 22).any (dfsOpt (specP 1 4) 7 4) = false := by
  decide +kernel

theorem n_0_0_1 :
    dfsOpt (specP 1 4) 8 3 (nodeAt (specP 1 4) [0, 0, 1]) = false :=
  node_of_kids (specP 1 4) [0, 0, 1] 7
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 1] 0 7 n_0_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 1] 1 7 n_0_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 1] 2 7 n_0_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 1] 3 7 n_0_0_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 1] 4 7 n_0_0_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 1] 5 7 n_0_0_1_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 1 4) [0, 0, 1] 6 7 n_0_0_1_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 1] 7 7 n_0_0_1_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 1] 8 7 n_0_0_1_8)
      (any_drop_split _ _ 9 1 (heavy_step (specP 1 4) [0, 0, 1] 9 7 n_0_0_1_9)
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 1] 10 7 n_0_0_1_10)
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 1] 11 7 n_0_0_1_11)
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 1] 12 7 n_0_0_1_12)
      (any_drop_split _ _ 13 1 (heavy_step (specP 1 4) [0, 0, 1] 13 7 n_0_0_1_13)
      (any_drop_split _ _ 14 1 (heavy_step (specP 1 4) [0, 0, 1] 14 7 n_0_0_1_14)
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 1] 15 7 n_0_0_1_15)
      (any_drop_split _ _ 16 1 (heavy_step (specP 1 4) [0, 0, 1] 16 7 n_0_0_1_16)
      (any_drop_split _ _ 17 1 (heavy_step (specP 1 4) [0, 0, 1] 17 7 n_0_0_1_17)
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 1] 18 7 n_0_0_1_18)
      (any_drop_split _ _ 19 1 (heavy_step (specP 1 4) [0, 0, 1] 19 7 n_0_0_1_19)
      (any_drop_split _ _ 20 1 (heavy_step (specP 1 4) [0, 0, 1] 20 7 n_0_0_1_20)
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 1] 21 7 n_0_0_1_21)
      (t_0_0_1)))))))))))))))))))))))

theorem t_0_0_2 :
    ((expand (specP 1 4) 3 (nodeAt (specP 1 4) [0, 0, 2])).drop 22).any (dfsOpt (specP 1 4) 7 4) = false := by
  decide +kernel

theorem n_0_0_2 :
    dfsOpt (specP 1 4) 8 3 (nodeAt (specP 1 4) [0, 0, 2]) = false :=
  node_of_kids (specP 1 4) [0, 0, 2] 7
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 2] 0 7 n_0_0_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 2] 1 7 n_0_0_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 2] 2 7 n_0_0_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 2] 3 7 n_0_0_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 2] 4 7 n_0_0_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 2] 5 7 n_0_0_2_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 1 4) [0, 0, 2] 6 7 n_0_0_2_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 2] 7 7 n_0_0_2_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 2] 8 7 n_0_0_2_8)
      (any_drop_split _ _ 9 1 (heavy_step (specP 1 4) [0, 0, 2] 9 7 n_0_0_2_9)
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 2] 10 7 n_0_0_2_10)
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 2] 11 7 n_0_0_2_11)
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 2] 12 7 n_0_0_2_12)
      (any_drop_split _ _ 13 1 (heavy_step (specP 1 4) [0, 0, 2] 13 7 n_0_0_2_13)
      (any_drop_split _ _ 14 1 (heavy_step (specP 1 4) [0, 0, 2] 14 7 n_0_0_2_14)
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 2] 15 7 n_0_0_2_15)
      (any_drop_split _ _ 16 1 (heavy_step (specP 1 4) [0, 0, 2] 16 7 n_0_0_2_16)
      (any_drop_split _ _ 17 1 (heavy_step (specP 1 4) [0, 0, 2] 17 7 n_0_0_2_17)
      (any_drop_split _ _ 18 1 (heavy_step (specP 1 4) [0, 0, 2] 18 7 n_0_0_2_18)
      (any_drop_split _ _ 19 1 (heavy_step (specP 1 4) [0, 0, 2] 19 7 n_0_0_2_19)
      (any_drop_split _ _ 20 1 (heavy_step (specP 1 4) [0, 0, 2] 20 7 n_0_0_2_20)
      (any_drop_split _ _ 21 1 (heavy_step (specP 1 4) [0, 0, 2] 21 7 n_0_0_2_21)
      (t_0_0_2)))))))))))))))))))))))

theorem t_0_0_3 :
    ((expand (specP 1 4) 3 (nodeAt (specP 1 4) [0, 0, 3])).drop 16).any (dfsOpt (specP 1 4) 7 4) = false := by
  decide +kernel

theorem n_0_0_3 :
    dfsOpt (specP 1 4) 8 3 (nodeAt (specP 1 4) [0, 0, 3]) = false :=
  node_of_kids (specP 1 4) [0, 0, 3] 7
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 3] 0 7 n_0_0_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 3] 1 7 n_0_0_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 3] 2 7 n_0_0_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 3] 3 7 n_0_0_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 3] 4 7 n_0_0_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 3] 5 7 n_0_0_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 1 4) [0, 0, 3] 6 7 n_0_0_3_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 3] 7 7 n_0_0_3_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 3] 8 7 n_0_0_3_8)
      (any_drop_split _ _ 9 1 (heavy_step (specP 1 4) [0, 0, 3] 9 7 n_0_0_3_9)
      (any_drop_split _ _ 10 1 (heavy_step (specP 1 4) [0, 0, 3] 10 7 n_0_0_3_10)
      (any_drop_split _ _ 11 1 (heavy_step (specP 1 4) [0, 0, 3] 11 7 n_0_0_3_11)
      (any_drop_split _ _ 12 1 (heavy_step (specP 1 4) [0, 0, 3] 12 7 n_0_0_3_12)
      (any_drop_split _ _ 13 1 (heavy_step (specP 1 4) [0, 0, 3] 13 7 n_0_0_3_13)
      (any_drop_split _ _ 14 1 (heavy_step (specP 1 4) [0, 0, 3] 14 7 n_0_0_3_14)
      (any_drop_split _ _ 15 1 (heavy_step (specP 1 4) [0, 0, 3] 15 7 n_0_0_3_15)
      (t_0_0_3)))))))))))))))))

theorem t_0_0_4 :
    ((expand (specP 1 4) 3 (nodeAt (specP 1 4) [0, 0, 4])).drop 9).any (dfsOpt (specP 1 4) 7 4) = false := by
  decide +kernel

theorem n_0_0_4 :
    dfsOpt (specP 1 4) 8 3 (nodeAt (specP 1 4) [0, 0, 4]) = false :=
  node_of_kids (specP 1 4) [0, 0, 4] 7
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0, 4] 0 7 n_0_0_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0, 4] 1 7 n_0_0_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0, 4] 2 7 n_0_0_4_2)
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0, 4] 3 7 n_0_0_4_3)
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0, 4] 4 7 n_0_0_4_4)
      (any_drop_split _ _ 5 1 (heavy_step (specP 1 4) [0, 0, 4] 5 7 n_0_0_4_5)
      (any_drop_split _ _ 6 1 (heavy_step (specP 1 4) [0, 0, 4] 6 7 n_0_0_4_6)
      (any_drop_split _ _ 7 1 (heavy_step (specP 1 4) [0, 0, 4] 7 7 n_0_0_4_7)
      (any_drop_split _ _ 8 1 (heavy_step (specP 1 4) [0, 0, 4] 8 7 n_0_0_4_8)
      (t_0_0_4))))))))))

theorem t_0_0 :
    ((expand (specP 1 4) 2 (nodeAt (specP 1 4) [0, 0])).drop 5).any (dfsOpt (specP 1 4) 8 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (specP 1 4) 9 2 (nodeAt (specP 1 4) [0, 0]) = false :=
  node_of_kids (specP 1 4) [0, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0, 0] 0 8 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (specP 1 4) [0, 0] 1 8 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (specP 1 4) [0, 0] 2 8 n_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (specP 1 4) [0, 0] 3 8 n_0_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (specP 1 4) [0, 0] 4 8 n_0_0_4)
      (t_0_0))))))

theorem t_0 :
    ((expand (specP 1 4) 1 (nodeAt (specP 1 4) [0])).drop 1).any (dfsOpt (specP 1 4) 9 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (specP 1 4) 10 1 (nodeAt (specP 1 4) [0]) = false :=
  node_of_kids (specP 1 4) [0] 9
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [0] 0 9 n_0_0)
      (t_0))

theorem t :
    ((expand (specP 1 4) 0 (nodeAt (specP 1 4) [])).drop 1).any (dfsOpt (specP 1 4) 10 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (specP 1 4) 11 0 (nodeAt (specP 1 4) []) = false :=
  node_of_kids (specP 1 4) [] 10
    (any_drop_split _ _ 0 1 (heavy_step (specP 1 4) [] 0 10 n_0)
      (t))

theorem search : dfs (specP 1 4) 11 0 init = false :=
  dfs_of_root _ _ n

end Zeros1

end PlaneGram

end Conway99
