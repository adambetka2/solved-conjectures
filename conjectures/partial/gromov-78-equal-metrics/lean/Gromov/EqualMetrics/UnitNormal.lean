module

public import Gromov.EqualMetrics.NormalTarget
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

def minorVec (A : R n →L[ℝ] R (n+1)) : R (n+1) :=
  fun j => (-1:ℝ) ^ j.val * (Matrix.of fun (i k : Fin n) => A (basisVector i) (j.succAbove k)).det

lemma minor_det (A : R n →L[ℝ] R (n+1)) (v : R (n+1)) :
    minorVec A ⬝ᵥ v = (Matrix.of (Fin.cons v (fun i : Fin n => A (basisVector i)))).det := by
  rw [Matrix.det_succ_row_zero]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  unfold minorVec
  rw [mul_right_comm]
  rfl

lemma minor_orth (A : R n →L[ℝ] R (n+1)) (v : R n) : minorVec A ⬝ᵥ A v = 0 := by
  rw [← basis_sum v, map_sum, dotProduct_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, dotProduct_smul, minor_det]
  have hm : A (basisVector i) ∈ Submodule.span ℝ (Set.range fun j : Fin n => A (basisVector j)) :=
    Submodule.subset_span ⟨i,rfl⟩
  suffices he : (Matrix.of (Fin.cons (A (basisVector i)) (fun j : Fin n => A (basisVector j)))).det = 0 by
    rw [he,smul_zero]
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  exact fun hi => (linearIndependent_finCons.mp hi).2 hm

lemma minor_ne {A : R n →L[ℝ] R (n+1)} (hi : Function.Injective A) : minorVec A ≠ 0 := by
  have hn : LinearMap.range A.toLinearMap ≠ ⊤ := by
    intro ht
    have h := LinearMap.finrank_range_of_inj (f := A.toLinearMap) hi
    rw [ht,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at h
    omega
  obtain ⟨v,hv⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hn)
  have hl : LinearIndependent ℝ (fun i : Fin n => A (basisVector i)) := by
    simpa only [Function.comp_def,Pi.basisFun_apply,basisVector] using!
      (Pi.basisFun ℝ (Fin n)).linearIndependent.map' A.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have hx : v ∉ Submodule.span ℝ (Set.range fun j : Fin n => A (basisVector j)) := by
    intro h
    apply hv.2
    exact Submodule.span_le.mpr (show Set.range (fun j : Fin n => A (basisVector j)) ⊆ (LinearMap.range A.toLinearMap : Set (R (n+1))) from by
      rintro _ ⟨i,rfl⟩
      exact ⟨basisVector i,rfl⟩) h
  have hu := linearIndependent_finCons.mpr ⟨hl,hx⟩
  intro h
  have hd := minor_det A v
  rw [h,zero_dotProduct] at hd
  exact (isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hu))) hd.symm

def normal (F : R n → R (n+1)) (x : R n) : R (n+1) :=
  let v := minorVec (fderiv ℝ F x)
  (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

variable {F : R n → R (n+1)}

lemma perp (F : R n → R (n+1)) (x u : R n) : normal F x ⬝ᵥ fderiv ℝ F x u = 0 := by
  simp [normal,smul_dotProduct,minor_orth]

lemma dot_pos {v : R q} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp h))

lemma unit {x : R n} (hi : Function.Injective (fderiv ℝ F x)) :
    normal F x ⬝ᵥ normal F x = 1 := by
  let v := minorVec (fderiv ℝ F x)
  have hp : 0 < v ⬝ᵥ v := dot_pos (minor_ne hi)
  change ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, ← sq, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma dframe {F : R n → R q} (hf : ContDiff ℝ 2 F) : Differentiable ℝ (fderiv ℝ F) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

lemma normal_diff (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x)) :
    Differentiable ℝ (normal F) := by
  let v := fun x => minorVec (fderiv ℝ F x)
  have hv : Differentiable ℝ v := by
    apply differentiable_pi.mpr
    intro i
    unfold v minorVec
    simp only [Matrix.det_apply', Matrix.of_apply]
    have h := dframe hf
    fun_prop
  have hdot : Differentiable ℝ (fun x => v x ⬝ᵥ v x) := by
    unfold dotProduct
    fun_prop
  exact ((hdot.sqrt (fun x => (dot_pos (minor_ne (hi x))).ne')).inv
    (fun x => (Real.sqrt_pos.mpr (dot_pos (minor_ne (hi x)))).ne')).smul hv

end Gromov.EqualMetrics.Normal
end
