module

public import Conway99.BalancedWitnesses

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem square_target_iff (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 334 ↔
      Module.finrank ℚ (periodSpace G) ≤ 36 + Module.finrank ℚ (edgeKernel G) := by
  have p := period_rank h
  omega

theorem square_target_needs (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (squareSpace G) ≤ 334) :
    (Diagonal.grids G).card + Module.finrank ℚ (screenedNegative G) +
      Module.finrank ℚ (periodRadical G) ≤ 48 := by
  have a := (square_target_iff h).mp p
  have b := grid_independence h
  have k := turned_kernel h
  omega

theorem square_target_grids (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (squareSpace G) ≤ 334) : (Diagonal.grids G).card ≤ 48 := by
  have a := square_target_needs h p
  omega

theorem balanced_target_needs (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (balancedSpace G) ≤ 150) :
    (Diagonal.grids G).card + Module.finrank ℚ (screenedNegative G) +
      2 * Module.finrank ℚ (periodRadical G) + Module.finrank ℚ (silent G) ≤ 106 := by
  have a := balanced_periods h
  have b := grid_independence h
  have k := turned_kernel h
  omega

theorem square_target_of (h : G.IsSRGWith 99 14 1 2)
    (c : Module.finrank ℚ (periodSpace G) ≤ (Diagonal.grids G).card)
    (g : (Diagonal.grids G).card ≤ 36) : Module.finrank ℚ (squareSpace G) ≤ 334 := by
  have p := period_rank h
  omega

end Conway99.Correspondence
