module

public import ControlledCurvature.GlideMetric
public import ControlledCurvature.FlatMetrics

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Finset Gromov.LocalDecomp.Torus Gromov.Curved

abbrev Square := Matrix (Fin 5) (Fin 5) ℝ

def adapted (x : Space) : Square := Matrix.of fun i =>
  basisVector i - tau x (basisVector i) • axis

def unadapt (x : Space) : Square := Matrix.of fun i =>
  basisVector i + tau x (basisVector i) • axis

lemma adapted_inverse (x : Space) : adapted x * unadapt x = 1 := by
  ext i j
  have he (k : Fin 5) : axis k = if k = 4 then 1 else 0 := by fin_cases k <;> simp [axis]
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [adapted,unadapt,Matrix.of_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,he,sub_mul,sum_sub_distrib]
  simp [basisVector,Pi.single_apply,ite_mul,mul_ite,tau,eq_comm]

def reflection (s : ℝ) (i : Fin 5) : ℝ := if i.val < 2 then 1 else s

lemma adapted_motion (n : Index) (x : Space) (i : Fin 5) :
    slide n (adapted x i) = reflection (sign n) i • adapted (motion n x) i := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [adapted,slide_eval,reflection,basisVector,tau,axis,motion]
  all_goals simp [Matrix.vecHead,Matrix.vecTail]
  all_goals ring

lemma adapted_continuous (i : Fin 5) : Continuous (fun x => adapted x i) := by
  simp only [adapted,tau]
  fun_prop

private lemma bilinear_components (L : Space →L[ℝ] Space →L[ℝ] R 20) (u v : Space) :
    L u v = ∑ a, ∑ b, (u a*v b) • L (basisVector a) (basisVector b) := by
  let T := (ContinuousLinearMap.apply ℝ (R 20) v).comp L
  have hv (a) : L (basisVector a) v = ∑ b, v b • L (basisVector a) (basisVector b) := by
    conv_lhs => rw [← basis_sum v]
    simp only [map_sum,map_smul]
  change T u = _
  conv_lhs => rw [← basis_sum u,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul]
  change u a • L (basisVector a) v = _
  rw [hv,smul_sum]
  exact sum_congr rfl fun _ _ => smul_smul _ _ _

lemma change_second (L : Space →L[ℝ] Space →L[ℝ] R 20) (E B : Square) :
    (∑ i, ∑ j, B i j • L (E i) (E j)) =
      ∑ a, ∑ b, (Eᵀ*B*E) a b • L (basisVector a) (basisVector b) := by
  have he (a b) : (Eᵀ*B*E) a b = ∑ i, ∑ j, B i j * (E i a * E j b) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b,
        (B i j * (E i a * E j b)) • L (basisVector a) (basisVector b) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [bilinear_components L (E i) (E j)]
      simp only [smul_sum,smul_smul]
    _ = _ := by
      simp only [he,sum_smul]
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]

lemma adapted_independent {F : Space → R 20} {x : Space}
    (h : FreeAt (fun _ => flatMetric 20) F x) (u : Space) (B : Square) (hb : Bᵀ = B)
    (hz : (∑ i, u i • fderiv ℝ F x (adapted x i)) +
      ∑ i, ∑ j, B i j • second F x (adapted x i) (adapted x j) = 0) : u = 0 ∧ B = 0 := by
  let E := adapted x
  let C := Eᵀ * B * E
  have hc : Cᵀ = C := by simp [C,hb,Matrix.mul_assoc]
  have hsym (i j) : C i j = C j i := congrFun (congrFun hc.symm i) j
  have hh : fderiv ℝ F x (u ᵥ* E) + ∑ i, ∑ j, C i j •
      ambientSecond (fun _ => flatMetric 20) F x (basisVector i) (basisVector j) = 0 := by
    simp only [Matrix.vecMul_eq_sum,map_sum,map_smul,ambientSecond,flat_gamma,sub_zero,
      smul_zero,add_zero,second,C,← change_second]
    exact hz
  obtain ⟨hu,hc'⟩ := h _ _ hsym hh
  have hei : E * unadapt x = 1 := adapted_inverse x
  constructor
  · rw [← Matrix.vecMul_one u,← hei,← Matrix.vecMul_vecMul,hu,Matrix.zero_vecMul]
  change Eᵀ * B * E = (0 : Square) at hc'
  have he' : (unadapt x)ᵀ * Eᵀ = 1 := by rw [← Matrix.transpose_mul,hei,Matrix.transpose_one]
  have hm := congrArg (fun M : Square => (unadapt x)ᵀ * M * unadapt x) hc'
  simpa only [← Matrix.mul_assoc,he',Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_assoc B E,hei,Matrix.mul_one] using hm

end Obstruction

end Gromov.Controlled
end
