module

public import Conway99.SpectralRelations
public import Conway99.EdgeNine

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem threshold_periods (h : G.IsSRGWith 99 14 1 2) :
    330 ≤ Module.finrank ℚ (squareSpace G) ↔
      32 + Module.finrank ℚ (edgeKernel G) ≤ Module.finrank ℚ (periodSpace G) := by
  have a := period_rank h
  omega

theorem threshold_lower (h : G.IsSRGWith 99 14 1 2) :
    288 + (Diagonal.grids G).card ≤ Module.finrank ℚ (squareSpace G) := by
  have a := period_rank h
  have b := grid_period h
  have c := edge_nine h
  omega

theorem threshold_upper (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (periodSpace G) ≤ (Diagonal.grids G).card) :
    Module.finrank ℚ (squareSpace G) ≤ 298 + (Diagonal.grids G).card := by
  have a := period_rank h
  omega

theorem threshold_enough (h : G.IsSRGWith 99 14 1 2) (g : 42 ≤ (Diagonal.grids G).card) :
    330 ≤ Module.finrank ℚ (squareSpace G) := by
  have a := threshold_lower h
  omega

theorem threshold_needed (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (periodSpace G) ≤ (Diagonal.grids G).card)
    (m : 330 ≤ Module.finrank ℚ (squareSpace G)) :
    32 + Module.finrank ℚ (edgeKernel G) ≤ (Diagonal.grids G).card :=
  ((threshold_periods h).mp m).trans p

theorem threshold_excludes.{w} (p : PeriodsFromGrids.{w})
    (m : ∀ {V : Type w} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
      [DecidableRel G.Adj], G.IsSRGWith 99 14 1 2 → (∀ σ : G ≃g G, σ = RelIso.refl G.Adj) →
        330 ≤ Module.finrank ℚ (squareSpace G))
    {V : Type w} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (a : ∀ σ : G ≃g G, σ = RelIso.refl G.Adj) (g : (Diagonal.grids G).card < 32) :
    ¬G.IsSRGWith 99 14 1 2 := by
  intro h
  have b := threshold_needed h (p h a) (m h a)
  omega

end Conway99.Correspondence
