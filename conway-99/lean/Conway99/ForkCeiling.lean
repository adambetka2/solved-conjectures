module

public import Conway99.GapCount

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem fork_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 724 := by
  have t := full_rank_test h (thin_met h) (joint_corner h) (hub_edge_square h) (f := 2) (g := 1)
    (l := 80) (p := -7) (t := 26/25) (by norm_num) (by norm_num) (by norm_num) 41
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (725 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  obtain ⟨g,m,d,u⟩ := gap_signs h
  linarith only [t,k,p,g,m,d,u,moment_capped h,corner_met h,link_total h,(fork_total h).1,
    (fork_total h).2.1,(fork_total h).2.2,flat_gaps h,own_flats h,(skew_gaps h).1,
    (skew_gaps h).2,flat_total h,double_nonneg (G := G)]

end Conway99.Correspondence
