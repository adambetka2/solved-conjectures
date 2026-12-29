module

public import Conway99.BalancedSplitting

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

theorem matching_radical (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (pairedModes G) ≤ Module.finrank ℚ (periodRadical G) ∧
    Module.finrank ℚ (periodRadical G) ≤ Module.finrank ℚ (matchingSpace G) := by
  have a := negative_periods h
  have b := matching_periods h
  have c := period_rank h
  have d := commuting_residual h
  have e := balanced_periods h
  rw [paired_rank h]
  omega

theorem matching_interval (h : G.IsSRGWith 99 14 1 2) :
    47 + Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) +
      Module.finrank ℚ (matchingSpace G) + Module.finrank ℚ (pairedModes G) ≤
        Module.finrank ℚ (balancedSpace G) ∧
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (edgeKernel G) ≤
      67 + Module.finrank ℚ (negativeTests G) + 2 * Module.finrank ℚ (matchingSpace G) := by
  refine ⟨matching_lower h,?_⟩
  have b := matching_balance h
  have d := (matching_radical h).2
  have s : Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (edgeKernel G) := boundary_kernel h
  omega

theorem matching_required (h : G.IsSRGWith 99 14 1 2)
    (b : 101 ≤ Module.finrank ℚ (balancedSpace G)) :
    34 + Module.finrank ℚ (edgeKernel G) ≤ Module.finrank ℚ (negativeTests G) +
      2 * Module.finrank ℚ (matchingSpace G) := by
  have a := (matching_interval h).2
  omega

theorem matching_ceiling (h : G.IsSRGWith 99 14 1 2)
    (c : Module.finrank ℚ (negativeTests G) + 2 * Module.finrank ℚ (matchingSpace G) ≤
      32 + Module.finrank ℚ (edgeKernel G)) :
    Module.finrank ℚ (balancedSpace G) ≤ 99 := by
  have a := (matching_interval h).2
  omega

theorem matching_extremal (h : G.IsSRGWith 99 14 1 2)
    (b : 101 ≤ Module.finrank ℚ (balancedSpace G))
    (p : Module.finrank ℚ (periodSpace G) ≤ 17) :
    Module.finrank ℚ (balancedSpace G) = 101 ∧
    Module.finrank ℚ (edgeKernel G) = 0 ∧ Module.finrank ℚ (silent G) = 0 ∧
    Module.finrank ℚ (negativeTests G) = 0 ∧ Module.finrank ℚ (periodSpace G) = 17 ∧
    Module.finrank ℚ (matchingSpace G) = 17 ∧ Module.finrank ℚ (periodRadical G) = 17 := by
  have a := matching_periods h
  have c := matching_balance h
  have d := (matching_radical h).2
  have s : Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (edgeKernel G) := boundary_kernel h
  omega

end Conway99.Correspondence
