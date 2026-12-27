module

public import Conway99.NineSearch.CyclicG
public import Conway99.NineSearch.CyclicH

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Conway99

namespace NineGram

namespace Cyclic

open GramSearch

theorem t_0_0 :
    ((expand (spec9) 2 (nodeAt (spec9) [0, 0])).drop 22).any (dfsOpt (spec9) 8 3) = false := by
  decide +kernel

theorem n_0_0 :
    dfsOpt (spec9) 9 2 (nodeAt (spec9) [0, 0]) = false :=
  node_of_kids (spec9) [0, 0] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 0] 0 8 n_0_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 0] 1 8 n_0_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 0] 2 8 n_0_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 0] 3 8 n_0_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 0] 4 8 n_0_0_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 0] 5 8 n_0_0_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 0] 6 8 n_0_0_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 0] 7 8 n_0_0_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 0] 8 8 n_0_0_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 0] 9 8 n_0_0_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 0] 10 8 n_0_0_10)
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 0] 11 8 n_0_0_11)
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 0] 12 8 n_0_0_12)
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 0] 13 8 n_0_0_13)
      (any_drop_split _ _ 14 1 (heavy_step (spec9) [0, 0] 14 8 n_0_0_14)
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 0] 15 8 n_0_0_15)
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 0] 16 8 n_0_0_16)
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 0] 17 8 n_0_0_17)
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 0] 18 8 n_0_0_18)
      (any_drop_split _ _ 19 1 (heavy_step (spec9) [0, 0] 19 8 n_0_0_19)
      (any_drop_split _ _ 20 1 (heavy_step (spec9) [0, 0] 20 8 n_0_0_20)
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 0] 21 8 n_0_0_21)
      (t_0_0)))))))))))))))))))))))

theorem t_0_1 :
    ((expand (spec9) 2 (nodeAt (spec9) [0, 1])).drop 22).any (dfsOpt (spec9) 8 3) = false := by
  decide +kernel

theorem n_0_1 :
    dfsOpt (spec9) 9 2 (nodeAt (spec9) [0, 1]) = false :=
  node_of_kids (spec9) [0, 1] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 1] 0 8 n_0_1_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 1] 1 8 n_0_1_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 1] 2 8 n_0_1_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 1] 3 8 n_0_1_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 1] 4 8 n_0_1_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 1] 5 8 n_0_1_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 1] 6 8 n_0_1_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 1] 7 8 n_0_1_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 1] 8 8 n_0_1_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 1] 9 8 n_0_1_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 1] 10 8 n_0_1_10)
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 1] 11 8 n_0_1_11)
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 1] 12 8 n_0_1_12)
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 1] 13 8 n_0_1_13)
      (any_drop_split _ _ 14 1 (heavy_step (spec9) [0, 1] 14 8 n_0_1_14)
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 1] 15 8 n_0_1_15)
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 1] 16 8 n_0_1_16)
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 1] 17 8 n_0_1_17)
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 1] 18 8 n_0_1_18)
      (any_drop_split _ _ 19 1 (heavy_step (spec9) [0, 1] 19 8 n_0_1_19)
      (any_drop_split _ _ 20 1 (heavy_step (spec9) [0, 1] 20 8 n_0_1_20)
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 1] 21 8 n_0_1_21)
      (t_0_1)))))))))))))))))))))))

theorem t_0_2 :
    ((expand (spec9) 2 (nodeAt (spec9) [0, 2])).drop 22).any (dfsOpt (spec9) 8 3) = false := by
  decide +kernel

theorem n_0_2 :
    dfsOpt (spec9) 9 2 (nodeAt (spec9) [0, 2]) = false :=
  node_of_kids (spec9) [0, 2] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 2] 0 8 n_0_2_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 2] 1 8 n_0_2_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 2] 2 8 n_0_2_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 2] 3 8 n_0_2_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 2] 4 8 n_0_2_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 2] 5 8 n_0_2_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 2] 6 8 n_0_2_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 2] 7 8 n_0_2_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 2] 8 8 n_0_2_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 2] 9 8 n_0_2_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 2] 10 8 n_0_2_10)
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 2] 11 8 n_0_2_11)
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 2] 12 8 n_0_2_12)
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 2] 13 8 n_0_2_13)
      (any_drop_split _ _ 14 1 (heavy_step (spec9) [0, 2] 14 8 n_0_2_14)
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 2] 15 8 n_0_2_15)
      (any_drop_split _ _ 16 1 (heavy_step (spec9) [0, 2] 16 8 n_0_2_16)
      (any_drop_split _ _ 17 1 (heavy_step (spec9) [0, 2] 17 8 n_0_2_17)
      (any_drop_split _ _ 18 1 (heavy_step (spec9) [0, 2] 18 8 n_0_2_18)
      (any_drop_split _ _ 19 1 (heavy_step (spec9) [0, 2] 19 8 n_0_2_19)
      (any_drop_split _ _ 20 1 (heavy_step (spec9) [0, 2] 20 8 n_0_2_20)
      (any_drop_split _ _ 21 1 (heavy_step (spec9) [0, 2] 21 8 n_0_2_21)
      (t_0_2)))))))))))))))))))))))

theorem t_0_3 :
    ((expand (spec9) 2 (nodeAt (spec9) [0, 3])).drop 16).any (dfsOpt (spec9) 8 3) = false := by
  decide +kernel

theorem n_0_3 :
    dfsOpt (spec9) 9 2 (nodeAt (spec9) [0, 3]) = false :=
  node_of_kids (spec9) [0, 3] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 3] 0 8 n_0_3_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 3] 1 8 n_0_3_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 3] 2 8 n_0_3_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 3] 3 8 n_0_3_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 3] 4 8 n_0_3_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 3] 5 8 n_0_3_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 3] 6 8 n_0_3_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 3] 7 8 n_0_3_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 3] 8 8 n_0_3_8)
      (any_drop_split _ _ 9 1 (heavy_step (spec9) [0, 3] 9 8 n_0_3_9)
      (any_drop_split _ _ 10 1 (heavy_step (spec9) [0, 3] 10 8 n_0_3_10)
      (any_drop_split _ _ 11 1 (heavy_step (spec9) [0, 3] 11 8 n_0_3_11)
      (any_drop_split _ _ 12 1 (heavy_step (spec9) [0, 3] 12 8 n_0_3_12)
      (any_drop_split _ _ 13 1 (heavy_step (spec9) [0, 3] 13 8 n_0_3_13)
      (any_drop_split _ _ 14 1 (heavy_step (spec9) [0, 3] 14 8 n_0_3_14)
      (any_drop_split _ _ 15 1 (heavy_step (spec9) [0, 3] 15 8 n_0_3_15)
      (t_0_3)))))))))))))))))

theorem t_0_4 :
    ((expand (spec9) 2 (nodeAt (spec9) [0, 4])).drop 9).any (dfsOpt (spec9) 8 3) = false := by
  decide +kernel

theorem n_0_4 :
    dfsOpt (spec9) 9 2 (nodeAt (spec9) [0, 4]) = false :=
  node_of_kids (spec9) [0, 4] 8
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0, 4] 0 8 n_0_4_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0, 4] 1 8 n_0_4_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0, 4] 2 8 n_0_4_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0, 4] 3 8 n_0_4_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0, 4] 4 8 n_0_4_4)
      (any_drop_split _ _ 5 1 (heavy_step (spec9) [0, 4] 5 8 n_0_4_5)
      (any_drop_split _ _ 6 1 (heavy_step (spec9) [0, 4] 6 8 n_0_4_6)
      (any_drop_split _ _ 7 1 (heavy_step (spec9) [0, 4] 7 8 n_0_4_7)
      (any_drop_split _ _ 8 1 (heavy_step (spec9) [0, 4] 8 8 n_0_4_8)
      (t_0_4))))))))))

theorem t_0 :
    ((expand (spec9) 1 (nodeAt (spec9) [0])).drop 5).any (dfsOpt (spec9) 9 2) = false := by
  decide +kernel

theorem n_0 :
    dfsOpt (spec9) 10 1 (nodeAt (spec9) [0]) = false :=
  node_of_kids (spec9) [0] 9
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [0] 0 9 n_0_0)
      (any_drop_split _ _ 1 1 (heavy_step (spec9) [0] 1 9 n_0_1)
      (any_drop_split _ _ 2 1 (heavy_step (spec9) [0] 2 9 n_0_2)
      (any_drop_split _ _ 3 1 (heavy_step (spec9) [0] 3 9 n_0_3)
      (any_drop_split _ _ 4 1 (heavy_step (spec9) [0] 4 9 n_0_4)
      (t_0))))))

theorem t :
    ((expand (spec9) 0 (nodeAt (spec9) [])).drop 1).any (dfsOpt (spec9) 10 1) = false := by
  decide +kernel

theorem n :
    dfsOpt (spec9) 11 0 (nodeAt (spec9) []) = false :=
  node_of_kids (spec9) [] 10
    (any_drop_split _ _ 0 1 (heavy_step (spec9) [] 0 10 n_0)
      (t))

theorem search : dfs (spec9) 11 0 init = false :=
  dfs_of_root _ _ n

end Cyclic

end NineGram

end Conway99
