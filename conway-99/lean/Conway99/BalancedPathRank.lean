module

public import Conway99.BalancedPaths

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "F" => projF G
local notation "P" => signProjection G
local notation "B" => potential G

def flagSpan (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  LinearMap.range (vertexForm G) ⊔ Submodule.span ℚ (Set.range (flagForm (G := G)))

def pathSpan (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  LinearMap.range (potential G) ⊔ Submodule.span ℚ (Set.range (middlePath (G := G)))

lemma potential_span (h : G.IsSRGWith 99 14 1 2) :
    (LinearMap.range (vertexForm G)).map P = LinearMap.range B := by
  rw [← LinearMap.range_comp]
  have i : vertexDifferences G ≤ LinearMap.range B := by
    rintro _ ⟨f,rfl⟩
    rw [LinearMap.comp_apply,vertex_sign_projection h]
    exact (LinearMap.range B).smul_mem _ ⟨_,rfl⟩
  apply Submodule.eq_of_le_of_finrank_le i
  have e : onesVec V ∈ LinearMap.ker B := by
    rw [LinearMap.mem_ker,← slope_boundary h,show slope G (onesVec V) = 0 by
      ext i j
      simp [slope,onesVec],map_zero]
  have j : Submodule.span ℚ {onesVec V} ≤ LinearMap.ker B :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr e)
  have d := Submodule.finrank_mono j
  rw [finrank_span_singleton (unit_direction h)] at d
  have a := (potential G).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,h.card] at a
  rw [vertex_rank h]
  omega

theorem flag_path_span (h : G.IsSRGWith 99 14 1 2) :
    (flagSpan G).map P = pathSpan G := by
  rw [flagSpan,Submodule.map_sup,potential_span h,Submodule.map_span,pathSpan]
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨_,⟨T,rfl⟩,rfl⟩
    apply (Submodule.smul_mem_iff _ (show (49 : ℚ) ≠ 0 by norm_num)).mp
    rw [flag_projection h]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨T,rfl⟩)
    exact Submodule.mem_sup_left ((LinearMap.range B).smul_mem _ ⟨_,rfl⟩)
  refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
  rintro _ ⟨T,rfl⟩
  rw [eq_sub_of_add_eq (flag_projection h T).symm]
  apply Submodule.sub_mem
  · apply Submodule.smul_mem
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨_,⟨T,rfl⟩,rfl⟩)
  exact Submodule.mem_sup_left ((LinearMap.range B).smul_mem _ ⟨_,rfl⟩)

lemma flag_negative (h : G.IsSRGWith 99 14 1 2) :
    flagSpan G ≤ negativeBlock G := by
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨f,rfl⟩
    exact (negative_projection h).map_mem _
  rintro _ ⟨T,rfl⟩
  have s : (flagSquare T).IsSymm := (flag_close T).1
  have q : negativeProjector G (flagSquare T) = flagForm T := by
    rw [negative_projector,s.eq,flagForm]
    module
  rw [← q]
  exact (negative_projection h).map_mem _

theorem path_deficit (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (flagSpan G) ≤ Module.finrank ℚ (pathSpan G) +
      Module.finrank ℚ (negativeTests G) + 1 := by
  have t := restrict_rank (flagSpan G) P
  rw [flag_path_span h] at t
  have i : flagSpan G ⊓ LinearMap.ker P ≤ negativeForms G :=
    inf_le_inf_right _ (flag_negative h)
  have d := Submodule.finrank_mono i
  have f := restrict_rank (negativeBlock G) P
  rw [negative_block_rank h] at f
  change Module.finrank ℚ (negativeImage G) + Module.finrank ℚ (negativeForms G) = _ at f
  have b := negative_rank h
  omega

theorem path_balance (h : G.IsSRGWith 99 14 1 2) :
    42 + Module.finrank ℚ (silent G) + Module.finrank ℚ (flagSpan G) ≤
      Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (pathSpan G) := by
  have a := negative_balance h
  have b := surplus_kernel h
  have c := path_deficit h
  omega

end Conway99.Correspondence
