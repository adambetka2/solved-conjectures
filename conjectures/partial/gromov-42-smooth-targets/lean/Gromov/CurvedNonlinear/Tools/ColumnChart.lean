module

public import Gromov.CurvedNonlinear.Tools.RowFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {ι : Type} {d : ℕ} {K : Type} [Field K]

def columns (v : ι → Column d K) (B : Fin d → ι) : Square d K :=
  Matrix.of fun i j => v (B j) i

def coords (v : ι → Column d K) (B : Fin d → ι) : Column d K →ₗ[K] Column d K :=
  (columns v B)⁻¹.mulVecLin

variable {v : ι → Column d K} {B : Fin d → ι}

lemma exists_columns (h : Submodule.span K (Set.range v) = ⊤) :
    ∃ B, IsUnit (columns v B).det := by
  obtain ⟨α,u,_,he,hu⟩ := exists_linearIndependent' K v
  have := hu.finite
  let _ := Fintype.ofFinite α
  have heq : Fintype.card (Fin d) = Fintype.card α := by
    rw [← finrank_span_eq_card hu,he,h,finrank_top,Module.finrank_pi]
  let e := Fintype.equivOfCardEq heq
  refine ⟨u ∘ e,?_⟩
  rw [← isUnit_iff_isUnit_det,← linearIndependent_col_iff_isUnit]
  exact hu.comp e e.injective

lemma coords_column (hb : IsUnit (columns v B).det) (j : Fin d) :
    coords v B (v (B j)) = Pi.single j 1 := by
  have he : v (B j) = columns v B *ᵥ Pi.single j 1 := by
    ext i
    simp [columns,mulVec,dotProduct,Pi.single_apply]
  rw [he,coords,mulVecLin_apply,mulVec_mulVec,nonsing_inv_mul _ hb,one_mulVec]

lemma coordinates (hb : IsUnit (columns v B).det) (x : Column d K) :
    x = ∑ j, coords v B x j • v (B j) := by
  have h : columns v B *ᵥ coords v B x = x := by
    rw [coords,mulVecLin_apply,mulVec_mulVec,mul_nonsing_inv _ hb,one_mulVec]
  refine Eq.trans h.symm ?_
  ext i
  simp [mulVec,columns,dotProduct,Finset.sum_apply,mul_comm]

lemma coords_mul (hb : IsUnit (columns v B).det) (x : Column d K) (j : Fin d) :
    (columns v B).det * coords v B x j = ((columns v B).updateCol j x).det := by
  rw [← cramer_apply,← det_smul_inv_mulVec_eq_cramer _ _ hb]
  rfl

lemma coords_linear (hb : IsUnit (columns v B).det)
    (x : Column d K) (T : Column d K →ₗ[K] Column d K) :
    T x = ∑ j, coords v B x j • T (v (B j)) := by
  conv_lhs => rw [coordinates hb x,map_sum]
  simp only [map_smul]

lemma units_scale (v : ι → Column d K) (B : Fin d → ι) (m : ι → K) (h : ∀ i, m i ≠ 0) :
    IsUnit (columns (fun i => m i • v i) B).det ↔ IsUnit (columns v B).det := by
  have he : (columns (fun i => m i • v i) B).det =
      (∏ j, m (B j)) * (columns v B).det :=
    det_mul_row (m ∘ B) (columns v B)
  rw [he,IsUnit.mul_iff]
  exact and_iff_right (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => h _)))

lemma coords_scale (hb : IsUnit (columns v B).det) (m : ι → K) (h : ∀ i, m i ≠ 0)
    (x : Column d K) (j : Fin d) :
    m (B j) * coords (fun i => m i • v i) B x j = coords v B x j := by
  let w := fun i => m i • v i
  have hw := (units_scale v B m h).mpr hb
  have he (k : Fin d) : coords w B (v (B k)) = (m (B k))⁻¹ • Pi.single k 1 := by
    rw [← coords_column hw,map_smul,
      inv_smul_smul₀ (h _)]
  rw [coords_linear hb x (coords w B)]
  simp [he,Finset.sum_apply,Pi.single_apply,← mul_assoc,mul_right_comm (m (B j)),h]

lemma integral_coords [Fintype ι] (V : ValuationSubring K)
    (h : ∃ B, IsUnit (columns v B).det) :
    ∃ B, IsUnit (columns v B).det ∧ ∀ i j, coords v B (v i) j ∈ V := by
  obtain ⟨A,hA⟩ := h
  have : Nonempty (Fin d → ι) := ⟨A⟩
  obtain ⟨B,_,hB⟩ := Finset.exists_max_image Finset.univ
    (fun B => V.valuation (columns v B).det) Finset.univ_nonempty
  have hb : IsUnit (columns v B).det :=
    isUnit_iff_ne_zero.mpr (V.valuation.pos_iff.mp
      ((V.valuation.pos_iff.mpr hA.ne_zero).trans_le (hB A (Finset.mem_univ _))))
  refine ⟨B,hb,fun i j => ?_⟩
  rw [← V.valuation_le_one_iff,← mul_le_mul_iff_right₀ (V.valuation.pos_iff.mpr hb.ne_zero),
    mul_one,← map_mul,coords_mul hb]
  have he : (columns v B).updateCol j (v i) = columns v (Function.update B j i) := by
    ext a b
    by_cases h : b = j <;> simp [columns,h]
  rw [he]
  exact hB _ (Finset.mem_univ _)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
