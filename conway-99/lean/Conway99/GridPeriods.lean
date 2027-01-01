module

public import Conway99.GridTests
public import Conway99.BalancedPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem grid_square_lower (h : G.IsSRGWith 99 14 1 2) :
    285 + (Diagonal.grids G).card ≤ Module.finrank ℚ (squareSpace G) := by
  have a := grid_count_bound h
  have k := surplus_kernel h
  omega

theorem grid_period (h : G.IsSRGWith 99 14 1 2) :
    (Diagonal.grids G).card ≤ Module.finrank ℚ (periodSpace G) + 1 := by
  have a := grid_count_bound h
  have p := period_rank h
  omega

theorem grid_balanced (h : G.IsSRGWith 99 14 1 2) :
    42 + (Diagonal.grids G).card + Module.finrank ℚ (silent G) ≤
      Module.finrank ℚ (balancedSpace G) := by
  have a := grid_period h
  have b := balanced_periods h
  have k := surplus_kernel h
  omega

theorem grid_hundred (h : G.IsSRGWith 99 14 1 2)
    (p : 58 ≤ (Diagonal.grids G).card + Module.finrank ℚ (silent G)) :
    100 ≤ Module.finrank ℚ (balancedSpace G) := by
  have a := grid_balanced h
  omega

theorem square_grid_cap (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (squareSpace G) ≤ 307) : (Diagonal.grids G).card ≤ 22 := by
  have a := grid_square_lower h
  omega

end Conway99.Correspondence
