module

public import Conway99.PrismProjection
public import Conway99.BalancedWitnesses

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest
open Diagonal (prismPairs grids)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def gridRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (squareTests G ⊓ gridAnnihilator G) ⊓ LinearMap.ker (pairing (tests G))

noncomputable def gridRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  finrank ℚ ((squareTests G).map (gridAnnihilator G).mkQ)

local notation "m₀" => finrank ℚ (squareSpace G)
local notation "k₀" => finrank ℚ (edgeKernel G)
local notation "q₀" => finrank ℚ (gridRemainder G)
local notation "P₀" => Finset.card (prismPairs G)
local notation "g₀" => Finset.card (grids G)

theorem basic_test_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (tests G) + k₀ = 793 := by
  have a := tests_dimension h
  have b := restrict_rank (closeSpace G) (shift G)
  rw [close_dimension h] at b
  have o : TriangleForest.onesMatrix V ≠ 0 := by
    intro e
    apply ones_outside h
    rw [e]
    exact Submodule.zero_mem _
  have f := Submodule.finrank_sup_add_finrank_inf_eq ((closeSpace G).map (shift G))
    (Submodule.span ℚ {TriangleForest.onesMatrix V})
  rw [finrank_span_singleton o] at f
  unfold tests edgeKernel at *
  omega

theorem grid_rank_cap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    gridRank G ≤ (grids G).card := by
  classical
  let T := (grids G).image (witness G)
  let W := Submodule.span ℚ (T : Set (Matrix V V ℚ))
  have w : finrank ℚ W ≤ (grids G).card := by
    have e := finrank_span_le_card (R := ℚ) (T : Set (Matrix V V ℚ))
    rw [Finset.toFinset_coe] at e
    exact e.trans card_image_le
  have a := restrict_rank (squareTests G) (gridAnnihilator G).mkQ
  rw [Submodule.ker_mkQ] at a
  have b := restrict_rank (squareTests G) (pairing W)
  have c := ((squareTests G).map (pairing W)).finrank_le
  rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at c
  have t : gridAnnihilator G = LinearMap.ker (pairing W) := by
    unfold gridAnnihilator W T
    rw [coe_image]
  rw [t] at a
  unfold gridRank
  rw [t]
  omega

theorem grid_decomposition (h : G.IsSRGWith 99 14 1 2) :
    m₀ + k₀ = 298 + q₀ + gridRank G ∧ finrank ℚ (periodSpace G) = q₀ + gridRank G ∧
    gridRank G ≤ g₀ ∧ g₀ ≤ gridRank G + 1 ∧
    finrank ℚ (screenedNegative G) + finrank ℚ (periodRadical G) ≤ q₀ := by
  have st : tests G ≤ squareTests G ⊓ gridAnnihilator G :=
    (show tests G ≤ extendedTests G from le_sup_left).trans
      ((show extendedTests G ≤ screenedNegative G ⊔ extendedTests G from le_sup_right).trans
        (screened_sum h))
  have v := trace_complement_dim st (show squareTests G ⊓ gridAnnihilator G ≤ symSpace V from
    inf_le_left.trans inf_le_left)
  have d := restrict_rank (squareTests G) (gridAnnihilator G).mkQ
  rw [Submodule.ker_mkQ] at d
  have b := trace_complement_dim (square_symm (G := G)) le_rfl
  rw [sym_dimension h] at b
  have f := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  rw [signs_dimension h,mixed_dimension h] at f
  have a := basic_test_rank h
  have r := period_rank h
  have n : screenedNegative G ⊓ extendedTests G = ⊥ := by
    refine bot_unique ?_
    exact le_trans (inf_le_inf_right _ (show screenedNegative G ≤ negativeTests G from inf_le_left))
      (negative_disjoint h).le
  have i := Submodule.finrank_mono (screened_sum h)
  have j := Submodule.finrank_sup_add_finrank_inf_eq (screenedNegative G) (extendedTests G)
  rw [n,finrank_bot,extended_rank h] at j
  change finrank ℚ (squareTests G) + finrank ℚ ↥(signs G ⊔ mixed G) = 4950 at b
  change finrank ℚ ↥(signs G ⊔ mixed G) + m₀ = 2079 + 2376 at f
  change q₀ + finrank ℚ (tests G) = finrank ℚ ↥(squareTests G ⊓ gridAnnihilator G) at v
  change gridRank G + finrank ℚ ↥(squareTests G ⊓ gridAnnihilator G) = finrank ℚ (squareTests G) at d
  exact ⟨by omega,by omega,grid_rank_cap G,grid_detection_rank h,by omega⟩

theorem prism_grid_ranks (h : G.IsSRGWith 99 14 1 2) :
    P₀ ≤ 696 + 3 * gridRank G ∧ 6 * gridRank G ≤ P₀ ∧ 8 * P₀ + 15 * gridRank G ≤ 7623 := by
  obtain ⟨_,_,a,b,_⟩ := grid_decomposition h
  have t := Diagonal.prism_balance h
  have u := Diagonal.prism_grid_bound h
  have v := six_prisms h
  exact ⟨by omega,by omega,by omega⟩

theorem prism_remainder (h : G.IsSRGWith 99 14 1 2) :
    P₀ + 198 + 3 * q₀ ≤ 3 * (m₀ + k₀) ∧
    6 * (m₀ + k₀) ≤ P₀ + 1788 + 6 * q₀ ∧
    8 * P₀ + 15 * (m₀ + k₀) ≤ 12093 + 15 * q₀ := by
  have r := (grid_decomposition h).1
  have t := prism_grid_ranks h
  exact ⟨by omega,by omega,by omega⟩

theorem crossing_rank (h : G.IsSRGWith 99 14 1 2) (l : 839 ≤ P₀) :
    49 ≤ g₀ ∧ g₀ ≤ 60 ∧ 48 ≤ gridRank G ∧ gridRank G ≤ 60 ∧
    346 + q₀ ≤ m₀ + k₀ ∧ m₀ + k₀ ≤ 358 + q₀ ∧ (450 ≤ m₀ → 92 + k₀ ≤ q₀) := by
  have a := Diagonal.prism_balance h
  have b := Diagonal.prism_grid_bound h
  have t := prism_grid_ranks h
  have r := (grid_decomposition h).1
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem prism_improvement (h : G.IsSRGWith 99 14 1 2)
    (a : gridRank G ≤ 47 ∨ 61 ≤ gridRank G ∨ (450 ≤ m₀ ∧ q₀ ≤ 91 + k₀)) :
    P₀ ≤ 838 := by
  by_contra! n
  have t := crossing_rank h n
  omega

end Conway99.Correspondence
