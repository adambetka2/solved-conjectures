module

public import CliffordTorus.FieldJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered

open scoped ContDiff
open Filter Set Topology Gromov Gromov.Universal Gromov.Jets Gromov.Targets
open Gromov.LocalDecomp Gromov.LocalDecomp.TorusThreeSeven
open Gromov.Curved.Conormal
open Gromov.Nash Gromov.LocalDecomp.Multiplier37 Gromov.LocalDecomp.FlatGermThree

def sine (i : Axis) : FieldData := ⟨fun x => Real.sin (x i), by fun_prop⟩
def cosine (i : Axis) : FieldData := ⟨fun x => Real.cos (x i), by fun_prop⟩

def slope (f : R 3 → R 7) (j : Axis) (k : Fin 7) (x : R 3) :=
  fderiv ℝ f x (basisVector j) k

def hessianEntry (f : R 3 → R 7) (i j : Axis) (k : Fin 7) (x : R 3) :=
  fderiv ℝ (slope f j k) x (basisVector i)

def angleFactor (u : Coefficients) (t : FieldData) (x : R 3) :=
  tangent u (t.val x) (fun i => Real.sin (x i)) (fun i => Real.cos (x i))

structure AnalyticFrame (f : R 3 → R 7) where
  u : Coefficients
  t : FieldData
  den : FieldData
  scale : FieldData
  normal : Normal → Fin 7 → FieldData
  degrees : Function.Injective fun i => (u i).natDegree
  nonzero : ∀ i, u i ≠ 0
  regular : ∀ x, den.val x ≠ 0
  bent : ∀ x, scale.val x ≠ 0
  unit : ∀ x i, Polynomial.aeval (t.val x) (u (i,false)) ≠ 0
  implicitEq : ∀ x i, den.val x * fderiv ℝ t.val x (basisVector i) = -angleFactor u t x i
  flat : ∀ x, phi f x = Torus.flatMetric 3
  orthogonal : ∀ x r j, ∑ k, (normal r k).val x * slope f j k x = 0
  radial : ∀ x a i j, ∑ k, (normal (some a) k).val x * hessianEntry f i j k x =
    if i = a ∧ j = a then 1 else 0
  bending : ∀ x i j, ∑ k, (normal none k).val x * hessianEntry f i j k x =
    scale.val x * (angleFactor u t x i * angleFactor u t x j)

variable {f : R 3 → R 7} (hf : ContDiff ℝ ω f)

theorem sample_partial (x : R 3) (g : FieldData) (i : Axis) :
    sample hf x (differentials FieldData i (field g)) =
      fderiv ℝ g.val x (basisVector i) := by
  have hh := sample_axis hf i x (field g)
  simp only [sample_field] at hh
  have hl : HasDerivAt (axisLine x i) (basisVector i) 0 := by
    have hu := ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVector i)).const_add x
    rw [one_smul] at hu
    exact hu
  have he := ((g.property.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hl)
  rw [show axisLine x i 0 = x by simp [axisLine]] at he
  exact hh.unique he

theorem sample_polynomial (x : R 3) (t : FieldData) (p : Polynomial ℚ) :
    sample hf x (Polynomial.aeval (field t) p) = Polynomial.aeval (t.val x) p := by
  let v := sample hf x
  let r : Enlarged FieldData →ₐ[ℚ] ℝ := { v with
    commutes' := fun c => DFunLike.congr_fun
      (RingHom.ext_rat (v.comp (algebraMap ℚ _)) (algebraMap ℚ ℝ)) c }
  rw [← sample_field hf x t]
  exact (Polynomial.aeval_algHom_apply r (field t) p).symm

theorem sample_tangent (x : R 3) (u : Coefficients) (t : FieldData) (i : Axis) :
    sample hf x (tangent u (field t) (field ∘ sine) (field ∘ cosine) i) =
      angleFactor u t x i := by
  simp only [angleFactor,tangent,map_sub,map_mul,sample_polynomial,Function.comp_apply,sample_field]
  rfl

theorem slope_read (k : Fin 7) (j : Axis) (x : R 3) :
    atPoint hf x (first k j) = slope f j k x := by
  have hw : Expr.weight (first k j) ≤ 1 :=
    weight_le_of_mem_coeffs (first_mem (k := 0) k j)
  change read hf (first k j) x = _
  rw [read_denom hf hw]
  simp only [first,denom,MvPolynomial.aeval_X]
  exact gather_unitMI le_rfl (hf.of_le (by simp)) x k j

theorem hessian_read (k : Fin 7) (i j : Axis) (x : R 3) :
    atPoint hf x (second k i j) = hessianEntry f i j k x := by
  have he : second k i j = rationalTotal 7 i (first k j) := (total_X _ _ _).symm
  change read hf _ x = _
  rw [he,read_partial, show read hf (first k j) = slope f j k from funext (slope_read hf k j)]
  rfl

private theorem sine_diff (i j : Axis) (x : R 3) :
    fderiv ℝ (sine j).val x (basisVector i) = if j = i then (cosine j).val x else 0 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) j x).sin
  change fderiv ℝ (fun z : R 3 => Real.sin (z j)) x (basisVector i) = _
  rw [h.fderiv]
  simp [cosine,basisVector,Pi.single_apply,mul_ite]

private theorem cosine_diff (i j : Axis) (x : R 3) :
    fderiv ℝ (cosine j).val x (basisVector i) = if j = i then -(sine j).val x else 0 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) j x).cos
  change fderiv ℝ (fun z : R 3 => Real.cos (z j)) x (basisVector i) = _
  rw [h.fderiv]
  simp [sine,basisVector,Pi.single_apply,mul_ite]

def toFrame (F : AnalyticFrame f) (x : R 3) :
    frameAt (auxiliary x) (RingHom.ker (atPoint hf x)) where
  u := F.u
  t := field F.t
  den := field F.den
  scale := field F.scale
  s := field ∘ sine
  c := field ∘ cosine
  normal := fun r k => field (F.normal r k)
  degrees := F.degrees
  nonzero := F.nonzero
  regular := by
    change sample hf x (field F.den) ≠ 0
    rw [sample_field]; exact F.regular x
  bent := by
    change sample hf x (field F.scale) ≠ 0
    rw [sample_field]; exact F.bent x
  unit := by
    intro i
    change sample hf x (Polynomial.aeval (field F.t) (F.u (i,false))) ≠ 0
    rw [sample_polynomial]; exact F.unit x i
  circle := by
    intro i
    refine vanishes hf _ (fun y => ?_) x
    simp only [map_sub,map_add,map_pow,map_one,Function.comp_apply,sample_field,sub_eq_zero]
    exact Real.sin_sq_add_cos_sq _
  implicitEq := by
    intro i
    refine vanishes hf _ (fun y => ?_) x
    rw [map_sub,map_mul,sample_field,sample_partial,map_neg,sample_tangent,sub_eq_zero]
    exact F.implicitEq y i
  sine := by
    intro i j
    refine vanishes hf _ (fun y => ?_) x
    simp only [Function.comp_apply,map_sub,sample_partial,apply_ite (sample hf y),
      sample_field,map_zero,sub_eq_zero,sine_diff]
  cosine := by
    intro i j
    refine vanishes hf _ (fun y => ?_) x
    simp only [Function.comp_apply,map_sub,sample_partial,apply_ite (sample hf y),map_neg,
      sample_field,map_zero,sub_eq_zero,cosine_diff]
  orthogonal := by
    intro r j
    refine vanishes hf _ (fun y => ?_) x
    simp only [map_sum,map_mul,sample_field,sample_include,slope_read]
    exact F.orthogonal y r j
  flat := by
    intro j l
    refine vanishes hf _ (fun y => ?_) x
    simp only [map_sub,map_sum,map_mul,sample_include,slope_read,apply_ite (sample hf y),
      map_one,map_zero,sub_eq_zero]
    simp only [eq_comm (a := l) (b := j)]
    exact congrFun (congrFun (F.flat y) j) l
  radial := by
    intro a i j
    refine vanishes hf _ (fun y => ?_) x
    simp only [map_sub,map_sum,map_mul,sample_field,sample_include,hessian_read,
      apply_ite (sample hf y),map_one,map_zero,sub_eq_zero]
    exact F.radial y a i j
  bending := by
    intro i j
    refine vanishes hf _ (fun y => ?_) x
    simp only [map_sub,map_sum,map_mul,sample_field,sample_include,hessian_read,
      sample_tangent,sub_eq_zero]
    exact F.bending y i j

def coneTest (f : R 3 → R 7) := denom multiplier37 8 (jet 8 f 0) ≠ 0

theorem cone_test_example : coneTest coneTorus37Coord := coneTorus37Coord_multiplier_ne_zero

theorem perturbation_of_frame {Y : Torus 3 → R 7} (hy : ContDiff ℝ ω (angular Y))
    (F : AnalyticFrame (angular Y)) (h : coneTest (angular Y)) :
    RegularFlatTorusImmersion 3 7 Y ∧ TorusPerturbationProperty 3 7 Y := by
  have hh : read hy multiplier37 0 ≠ 0 := by
    rw [read_denom hy (weight_le_of_mem_coeffs multiplier37_mem_coeffs)]
    exact h
  have hr := frame_regular hy F.flat ⟨_,multiplier37_mem_ideal_uncond,0,hh⟩
    (fun x => ⟨FieldData,auxiliary x,⟨toFrame hy F x⟩⟩)
  exact ⟨hr,TorusPerturb.torus_perturbation_of_regular hr⟩

end CliffordTorus.Ordered
end
