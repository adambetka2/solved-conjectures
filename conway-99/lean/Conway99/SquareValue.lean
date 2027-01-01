module

public import Conway99.BalancedWitnesses
public import Conway99.DoubleRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem square_contradiction_iff (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 286 ↔
      Module.finrank ℚ (periodSpace G) + 12 ≤ Module.finrank ℚ (edgeKernel G) := by
  have p := period_rank h
  omega

theorem square_without_periods (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (periodSpace G) = 0) :
    287 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 298 := by
  have q := period_rank h
  have k := turned_kernel h
  omega

theorem square_exact (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (periodSpace G) = 0) (k : Module.finrank ℚ (edgeKernel G) = 0) :
    Module.finrank ℚ (squareSpace G) = 298 ∧
      Module.finrank ℚ (balancedSpace G) = 67 + Module.finrank ℚ (silent G) := by
  have q := period_rank h
  have b := balanced_periods h
  have n := negative_periods h
  omega

theorem square_above_periods (h : G.IsSRGWith 99 14 1 2)
    (m : 299 ≤ Module.finrank ℚ (squareSpace G)) : 1 ≤ Module.finrank ℚ (periodSpace G) := by
  have q := period_rank h
  omega

theorem square_grid_rigid (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (periodSpace G) ≤ (Diagonal.grids G).card) :
    Module.finrank ℚ (squareSpace G) ≤ 298 + (Diagonal.grids G).card := by
  have q := period_rank h
  omega

theorem square_three_hundred (h : G.IsSRGWith 99 14 1 2)
    (m : Module.finrank ℚ (squareSpace G) ≤ 300) : (Diagonal.grids G).card ≤ 14 := by
  have q := period_rank h
  have g := grid_independence h
  have k := turned_kernel h
  omega

end Conway99.Correspondence
