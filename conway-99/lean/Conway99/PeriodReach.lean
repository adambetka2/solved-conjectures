module

public import Conway99.GridPeriods
public import Conway99.GridTrade

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem six_prisms (h : G.IsSRGWith 99 14 1 2) :
    6 * (grids G).card ≤ (prismPairs G).card := by
  have s : 2 * triples G ≤ prisms G := by
    change 2 * (∑ x, ∑ y ∈ across G x, coveredTriples G x y) ≤ ∑ x, ∑ y ∈ across G x, directions G x y
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y m => ?_
    have a := closed_le h m
    have b := direction_bounds h m
    unfold double at a
    split_ifs at a <;> omega
  rw [grid_count h,prism_count h] at s
  omega

theorem grid_limit (h : G.IsSRGWith 99 14 1 2) : (grids G).card ≤ 126 := by
  have a := six_prisms h
  have b := prism_grid_bound h
  omega

theorem prism_reach (h : G.IsSRGWith 99 14 1 2)
    (c : 6 * finrank ℚ (periodSpace G) ≤ (prismPairs G).card) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤ 439 := by
  have a := period_rank h
  have b := Conway99.Cells.prism_cap h
  omega

theorem grid_reach (h : G.IsSRGWith 99 14 1 2)
    (c : finrank ℚ (periodSpace G) ≤ (grids G).card) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤ 424 := by
  have a := period_rank h
  have b := grid_limit h
  omega

theorem grid_reach_exact (h : G.IsSRGWith 99 14 1 2)
    (c : finrank ℚ (periodSpace G) ≤ (grids G).card) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) = 297 + (grids G).card ∨
      finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) = 298 + (grids G).card := by
  have a := period_rank h
  have b := grid_period h
  omega

end Conway99.Correspondence
