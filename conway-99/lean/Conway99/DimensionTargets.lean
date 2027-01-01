module

public import Conway99.RankLimits
public import Conway99.BalancedPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

theorem lower_window (h : G.IsSRGWith 99 14 1 2) :
    45 + Module.finrank ℚ (periodSpace G) + Module.finrank ℚ (periodRadical G) +
      Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (balancedSpace G) ∧
    (50 + Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (balancedSpace G) ↔
      2 * Module.finrank ℚ (edgeKernel G) ≤
        17 + Module.finrank ℚ (periodSpace G) + Module.finrank ℚ (periodRadical G)) := by
  have t := balanced_periods h
  have k := turned_kernel h
  omega

theorem upper_window (h : G.IsSRGWith 99 14 1 2) :
    (Module.finrank ℚ (balancedSpace G) ≤ 150 ↔
      1236 + Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (LinearMap.range (reduced G))) ∧
    (Module.finrank ℚ (balancedSpace G) ≤ 150 ↔
      Module.finrank ℚ (periodSpace G) + Module.finrank ℚ (periodRadical G) +
        Module.finrank ℚ (silent G) ≤ 83 + 2 * Module.finrank ℚ (edgeKernel G)) ∧
    (Module.finrank ℚ (squareSpace G) ≤ 334 → Module.finrank ℚ (balancedSpace G) ≤ 150) := by
  have t := balanced_periods h
  have r := rank_comparison h
  have a := square_upper h
  have b := boundary_kernel h
  have k := turned_kernel h
  unfold silent at a t r ⊢
  omega

theorem period_window (h : G.IsSRGWith 99 14 1 2)
    (l : 5 ≤ Module.finrank ℚ (periodSpace G))
    (u : Module.finrank ℚ (periodSpace G) ≤ 41) :
    50 ≤ Module.finrank ℚ (balancedSpace G) ∧ Module.finrank ℚ (balancedSpace G) ≤ 149 := by
  have t := balanced_periods h
  have a := Submodule.finrank_mono (period_radical_le h)
  have k := turned_kernel h
  have b := boundary_kernel h
  unfold silent at t
  omega

end Conway99.Correspondence
