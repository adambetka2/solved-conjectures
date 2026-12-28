module

public import Gromov.CurvedNonlinear.Tools.WordBasis

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {n q d : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {E : Fin n → Derivation ℚ K K} {V : ValuationSubring K}

def newMatrix (D : Derivation ℚ K K) (A : Square d K)
    (f : Column d K →ₗ[K] Column d K) : Column d K →ₗ[K] Column d K where
  toFun x := f (columnD D x + A *ᵥ x) - columnD D (f x)
  map_add' x y := by
    simp only [map_add,columnD_add,mulVec_add]
    abel
  map_smul' a x := by
    simp only [columnD_smul,map_add,map_smul,mulVec_smul,RingHom.id_apply,smul_sub,smul_add]
    abel

omit [CharZero K] in
def coordinatesEquiv {ι : Type} {v : ι → Column d K} {B : Fin d → ι}
    (hb : IsUnit (columns v B).det) : Column d K ≃ₗ[K] Column d K where
  toLinearMap := coords v B
  invFun x := columns v B *ᵥ x
  left_inv x := by
    change columns v B *ᵥ ((columns v B)⁻¹ *ᵥ x) = _
    rw [mulVec_mulVec,mul_nonsing_inv _ hb,one_mulVec]
  right_inv x := by
    change (columns v B)⁻¹ *ᵥ (columns v B *ᵥ x) = _
    rw [mulVec_mulVec,nonsing_inv_mul _ hb,one_mulVec]

def RowFrame.change (R : RowFrame p E W d) (f : Column d K ≃ₗ[K] Column d K) :
    RowFrame p E W d where
  Y := f.toLinearMap.toAddMonoidHom.comp R.Y
  A i := LinearMap.toMatrix' ((newMatrix (E i) (R.A i) f.toLinearMap).comp f.symm.toLinearMap)
  scale := by intro a w;simp [R.scale]
  zero := by intro w hw;simp [R.zero w hw]
  full := by
    have hh := congrArg (Submodule.map f.toLinearMap) R.full
    rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr f.surjective,
      ← Set.range_comp] at hh
    exact hh
  conn := by
    intro i w
    simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,LinearMap.toMatrix'_mulVec,
      LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,R.conn]
    exact (add_sub_cancel _ _).symm

structure Balance (R : RowFrame p E W d) (V : ValuationSubring K) where
  t : K
  S : Fin d → Term n
  N : ℕ
  order : d ≤ N
  low : ∀ i, height (S i) < N
  nonzero : t ≠ 0
  bounded : V.valuation t ≤ 1
  axes : ∀ j, scaledWord R t (S j) = Pi.single j 1
  integral : ∀ u, height u ≤ N → ∀ j, scaledWord R t u j ∈ V
  active : V.valuation t < 1 → ∃ u j, height u = N ∧ V.valuation (scaledWord R t u j) = 1

theorem balanced_frame [IsAlgClosed K] (R : RowFrame p E W d) (V : ValuationSubring K) :
    ∃ B : RowFrame p E W d, Nonempty (Balance B V) := by
  obtain ⟨H⟩ := word_basis R V
  let f := coordinatesEquiv H.unit
  let B := R.change f
  have he (u) : scaledWord B H.t u = coords (scaledWord R H.t) H.S (scaledWord R H.t u) := by
    change H.t ^ height u • f (R.term u) = f (H.t ^ height u • R.term u)
    exact (map_smul f _ _).symm
  refine ⟨B,⟨⟨H.t,H.S,H.N,H.order,H.low,H.nonzero,H.bounded,fun j => ?_,
    fun u hu j => ?_,fun h => ?_⟩⟩⟩
  · rw [he,coords_column H.unit]
  · rw [he];exact H.integral u hu j
  obtain ⟨u,j,hu,hj⟩ := H.active h
  exact ⟨u,j,hu,by rw [he];exact hj⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
