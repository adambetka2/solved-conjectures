module

public import Conway99.EdgeHubs

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs grids)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "Q" => trim G
local notation "O" => opposite G
local notation "Θ" => thinProjection G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma hub_edge_square (h : G.IsSRGWith 99 14 1 2) :
    tr (((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ) ∘ₗ ((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ)) ≤
      47600 + 188/297 * ((prismPairs G).card : ℚ) - 4/81 * (∑ w : Walk G, met w) +
        22 * tr (Θ ∘ₗ O) := by
  let C := Θ ∘ₗ O ∘ₗ Θ
  have a : tr C = tr (Θ ∘ₗ O) := by
    change tr (Θ ∘ₗ O ∘ₗ Θ) = _
    rw [← LinearMap.comp_assoc,LinearMap.trace_comp_comm',← LinearMap.comp_assoc,thin_twice h]
  have b : Θ ∘ₗ C = C := by
    change Θ ∘ₗ Θ ∘ₗ O ∘ₗ Θ = _
    rw [← LinearMap.comp_assoc,thin_twice h]
  have c : C ∘ₗ Θ = C := by
    change (Θ ∘ₗ O ∘ₗ Θ) ∘ₗ Θ = _
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,thin_twice h]
  have e : dualMap C = C := by
    change dualMap (Θ ∘ₗ O ∘ₗ Θ) = _
    rw [dual_comp,dual_comp,thin_dual,opposite_dual,LinearMap.comp_assoc]
  have n : tr (C ∘ₗ C) ≤ 3556 + 188/297 * ((prismPairs G).card : ℚ) -
      4/81 * (∑ w : Walk G, met w) := by
    have t : tr (C ∘ₗ C) = entryNorm C := by rw [norm_trace,e]
    have x : dualMap (Θ ∘ₗ O ∘ₗ Q) = Q ∘ₗ (O ∘ₗ Θ) := by
      rw [dual_comp,dual_comp,thin_dual,opposite_dual,trim_dual,LinearMap.comp_assoc]
    have r : C = Θ ∘ₗ (Q ∘ₗ (O ∘ₗ Θ)) := by
      rw [← LinearMap.comp_assoc (O ∘ₗ Θ),thin_trim h]
    have s : entryNorm C ≤ entryNorm (Θ ∘ₗ O ∘ₗ Q) := by
      rw [r]
      refine (norm_shrinks (thin_twice h) thin_dual _).trans ?_
      rw [← x,norm_dual]
    have k := trim_split h (O ∘ₗ Q)
    rw [t]
    linarith only [s,k,trimmed_square h,edge_star h]
  have d : (12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ = (11 : ℚ) • Θ + C := by
    rw [thin_sandwich h]
    module
  rw [d,LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add,LinearMap.smul_comp,
    LinearMap.comp_smul,LinearMap.smul_comp,LinearMap.comp_smul,thin_twice h,b,c]
  simp only [map_add,map_smul,smul_eq_mul,thin_trace h,a]
  linarith only [n]

theorem hub_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 730 := by
  have t := full_rank_test h (thin_met h) (joint_corner h) (hub_edge_square h) (f := 2) (g := 1)
    (l := 81) (p := -6) (t := 53/50) (by norm_num) (by norm_num) (by norm_num) 41
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (731 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have g : (0 : ℚ) ≤ (grids G).card := Nat.cast_nonneg _
  have b1 : 3 * ((prismPairs G).card : ℚ) ≤ 2079 + 9 * ((grids G).card : ℚ) := by
    exact_mod_cast (Diagonal.prism_balance h).1
  have b2 : 27 * ((prismPairs G).card : ℚ) + 36 * ((grids G).card : ℚ) ≤ 24948 := by
    have b := Diagonal.prism_grid_bound h
    exact_mod_cast (show 27 * (prismPairs G).card + 36 * (grids G).card ≤ 24948 by omega)
  linarith only [t,k,p,g,b1,b2,moment_corner h,moment_cubes h,corner_met h,met_total h,met_prisms h]

end Conway99.Correspondence
