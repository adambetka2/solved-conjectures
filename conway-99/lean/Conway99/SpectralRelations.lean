module

public import Conway99.BalancedSplitting
public import Conway99.PeriodGrids

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

def SpectralRelations : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 →
      52 + Module.finrank ℚ (edgeKernel G) ≤
        Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def spectralMap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (farMode G 3 × negativeBlock G) →ₗ[ℚ] Matrix V V ℚ :=
  ((signProjection G).comp (farMode G 3).subtype).coprod
    (-((signProjection G).comp (negativeBlock G).subtype))

lemma spectral_map_apply (p : farMode G 3 × negativeBlock G) :
    spectralMap G p = signProjection G p.1.val - signProjection G p.2.val :=
  (sub_eq_add_neg _ _).symm

lemma spectral_map_range : LinearMap.range (spectralMap G) = modeImage G := by
  rw [spectralMap,LinearMap.range_coprod,LinearMap.range_neg,LinearMap.range_comp,
    LinearMap.range_comp,Submodule.range_subtype,Submodule.range_subtype]
  rfl

theorem spectral_square_exact (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (edgeKernel G) =
      298 + Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G) := by
  have a := matching_periods h
  have b := period_rank h
  omega

theorem spectral_kernel_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.ker (spectralMap G)) =
      Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G) + 1 := by
  have a := (spectralMap G).finrank_range_add_finrank_ker
  rw [spectral_map_range,Module.finrank_prod,positive_far_rank h,negative_block_rank h] at a
  have b := mode_image_rank h
  have c := spectral_square_exact h
  omega

theorem spectral_excess_iff (h : G.IsSRGWith 99 14 1 2) (c : ℕ) :
    298 + c ≤ Module.finrank ℚ (squareSpace G) ↔
      c + Module.finrank ℚ (edgeKernel G) ≤
        Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G) := by
  have a := spectral_square_exact h
  omega

theorem spectral_equivalents (h : G.IsSRGWith 99 14 1 2) :
    List.TFAE [
      52 + Module.finrank ℚ (edgeKernel G) ≤
        Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G),
      350 ≤ Module.finrank ℚ (squareSpace G),
      Module.finrank ℚ (modeImage G) ≤ 1729,
      53 + Module.finrank ℚ (edgeKernel G) ≤
        Module.finrank ℚ (LinearMap.ker (spectralMap G)),
      52 + Module.finrank ℚ (edgeKernel G) ≤ Module.finrank ℚ (periodSpace G)] := by
  have a := spectral_square_exact h
  have b := mode_image_rank h
  have c := spectral_kernel_rank h
  have d := matching_periods h
  tfae_have 1 ↔ 2 := by omega
  tfae_have 1 ↔ 3 := by omega
  tfae_have 1 ↔ 4 := by omega
  tfae_have 1 ↔ 5 := by omega
  tfae_finish

theorem grids_spectral_relations (h : G.IsSRGWith 99 14 1 2)
    (g : 53 + Module.finrank ℚ (edgeKernel G) ≤ (Diagonal.grids G).card) :
    52 + Module.finrank ℚ (edgeKernel G) ≤
      Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G) := by
  have a := grid_period h
  have b := matching_periods h
  omega

theorem spectral_relations_grids (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (periodSpace G) ≤ (Diagonal.grids G).card)
    (r : 52 + Module.finrank ℚ (edgeKernel G) ≤
      Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G)) :
    52 + Module.finrank ℚ (edgeKernel G) ≤ (Diagonal.grids G).card := by
  have a := matching_periods h
  omega

theorem joint_targets_grids.{w} (r : SpectralRelations.{w}) (p : PeriodsFromGrids.{w})
    {V : Type w} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2) (a : ∀ σ : G ≃g G, σ = RelIso.refl G.Adj) :
    52 ≤ (Diagonal.grids G).card := by
  have b := spectral_relations_grids h (p h a) (r h)
  omega

end Conway99.Correspondence
