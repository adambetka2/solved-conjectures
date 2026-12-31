module

public import Conway99.DoubleCubes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem run_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 728 := by
  have t := full_rank_test h (thin_met h) (joint_corner h) (hub_edge_square h) (f := 2) (g := 1)
    (l := 81) (p := -6) (t := 53/50) (by norm_num) (by norm_num) (by norm_num) 41
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (729 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  linarith only [t,k,p,moment_corner h,moment_limit h,corner_met h,met_total h,met_flat h,
    double_nonneg (G := G)]

end Conway99.Correspondence
