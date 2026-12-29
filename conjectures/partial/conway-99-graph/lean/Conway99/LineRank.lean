module

public import Conway99.IncidencePlane

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def lineGram (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Face G) (Face G) (ZMod 3) :=
  Matrix.of (fun _ _ => 1) - incidence G * G.adjMatrix (ZMod 3) * (incidence G)ᵀ

lemma line_decomposition (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    lineGram G = projectedGram G + Matrix.of (fun _ _ => 1) := by
  rw [lineGram, projectedGram, plane, Matrix.mul_sub, constant_killed, zero_sub,
    Matrix.neg_mul, add_comm, sub_eq_add_neg]

lemma line_action (v : Face G → ZMod 3) :
    (lineGram G).mulVecLin v = (projectedGram G).mulVecLin v + (∑ i, v i) • (1 : Face G → ZMod 3) := by
  rw [line_decomposition, mulVecLin_apply, add_mulVec, mulVecLin_apply]
  congr 1
  ext i
  simp [mulVec, dotProduct]

lemma line_constant (h : G.IsSRGWith 99 14 1 2) :
    (1 : Face G → ZMod 3) ∈ LinearMap.range (lineGram G).mulVecLin := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
  refine ⟨incidence G *ᵥ Pi.single x 1, ?_⟩
  rw [line_action, mulVecLin_apply, mulVec_mulVec, projected_killed h, zero_mulVec,
    zero_add, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, column_total h, one_smul]

lemma projected_excludes (h : G.IsSRGWith 99 14 1 2) :
    (1 : Face G → ZMod 3) ∉ LinearMap.range (projectedGram G).mulVecLin := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
  have s : (projectedGram G)ᵀ = projectedGram G := by
    rw [projectedGram, transpose_mul, transpose_mul, transpose_transpose, plane_symm, Matrix.mul_assoc]
  have z := congrArg Matrix.transpose (projected_killed h)
  rw [transpose_mul, s, transpose_zero] at z
  rintro ⟨v,e⟩
  have t := congrArg (fun w => (incidence G)ᵀ *ᵥ w) e
  rw [mulVecLin_apply, mulVec_mulVec, z, zero_mulVec] at t
  have b := congrFun t x
  simp only [Pi.zero_apply, Matrix.mulVec_apply, Matrix.row_apply, Matrix.transpose_apply, dotProduct,
    Pi.one_apply, mul_one, column_total h] at b
  exact zero_ne_one b

lemma line_image (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (lineGram G).mulVecLin = LinearMap.range (projectedGram G).mulVecLin ⊔
      Submodule.span (ZMod 3) {(1 : Face G → ZMod 3)} := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,LinearMap.mem_range_self _ v,_,
      Submodule.mem_span_singleton.mpr ⟨_,rfl⟩, (line_action v).symm⟩
  refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (line_constant h)))
  rintro _ ⟨v,rfl⟩
  have t := LinearMap.mem_range_self (lineGram G).mulVecLin v
  rw [line_action] at t
  simpa only [add_sub_cancel_right] using (LinearMap.range (lineGram G).mulVecLin).sub_mem t
    ((LinearMap.range (lineGram G).mulVecLin).smul_mem (∑ i, v i) (line_constant h))

theorem rank_identity (h : G.IsSRGWith 99 14 1 2) :
    (lineGram G).rank + 2 * Module.finrank (ZMod 3) (labels G) = 46 := by
  have d := projected_excludes h
  have q : (1 : Face G → ZMod 3) ≠ 0 :=
    fun e => d (e.symm ▸ (LinearMap.range (projectedGram G).mulVecLin).zero_mem)
  have a := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (projectedGram G).mulVecLin)
    (Submodule.span (ZMod 3) {(1 : Face G → ZMod 3)})
  rw [← line_image h, (Submodule.disjoint_span_singleton.mpr (fun e => (d e).elim)).eq_bot,
    finrank_span_singleton q, finrank_range_mulVecLin, finrank_range_mulVecLin,
    finrank_bot, add_zero] at a
  have b := projected_rank h
  omega

theorem line_rank (h : G.IsSRGWith 99 14 1 2) : 22 ≤ (lineGram G).rank := by
  have := rank_identity h
  have := nullity h
  omega

end Conway99.Ternary
