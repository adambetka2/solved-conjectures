module

public import MassGap.QuantumRigidity.PathDifferential
public import MassGap.QuantumRigidity.PositiveVacuum
public import MassGap.QuantumRigidity.SUNCasimir

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open scoped BigOperators Matrix Matrix.Norms.Frobenius ENNReal
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n : ℕ}

def adjointLie (a : SUN N) : sunLieAlgebra N ≃ₗᵢ[ℝ] sunLieAlgebra N :=
  lieConjIso ⟨a.val,a.property.1⟩

theorem adjointLie_val (a : SUN N) (X : sunLieAlgebra N) :
    (adjointLie a X).val = a.val*X.val*a.valᴴ := rfl

theorem flow_adjoint (a : SUN N) (X : sunLieAlgebra N) (t : ℝ) :
    lieFlow (adjointLie a X) t = a*lieFlow X t*a⁻¹ := by
  apply Subtype.ext
  change NormedSpace.exp (t • (adjointLie a X).val) =
    a.val * NormedSpace.exp (t • X.val) * (a⁻¹).val
  rw [adjointLie_val,← Matrix.smul_mul,← Matrix.mul_smul]
  have hU : a.val * a.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp a.property.1
  have ha : a.val⁻¹ = a.valᴴ := Matrix.inv_eq_right_inv hU
  rw [← ha, Matrix.exp_conj _ _ (Unitary.isUnit_coe (U := (⟨a.val,a.property.1⟩ : Matrix.unitaryGroup (Fin N) ℂ))),ha]
  rfl

def restFlow (e : Fin n) (X : sunLieAlgebra N) (t : ℝ) (x : RestCfg N n) : RestCfg N n :=
  Function.update x e (lieFlow X t*x e)

theorem restFlow_deriv (hN : 0 < N) (f : RestState N n) (e : Fin n) (X : sunLieAlgebra N)
    (x : RestCfg N n) :
    HasDerivAt (fun t : ℝ => f.wave (restFlow e X t x))
      (∑ i, inner ℝ (sunLieBasis N i) X * f.grad e i x) 0 := by
  let F (u : SUN N) := f.wave (Function.update x e u)
  let G (i : Axis N) (u : SUN N) := f.grad e i (Function.update x e u)
  have hc : Continuous (fun u : SUN N => Function.update x e u) := by
    change Continuous ((fun z : RestCfg N n × SUN N => Function.update z.1 e z.2) ∘ fun u : SUN N => (x,u))
    exact (continuous_update e).comp (continuous_const.prodMk continuous_id)
  have hd (i : Axis N) (u : SUN N) : HasDerivAt (fun t : ℝ => F (axisPath N i t*u)) (G i u) 0 := by
    have hh := f.deriv_eq e i (Function.update x e u)
    simpa only [restRotate, Function.update_self,Function.update_idem,F,G] using hh
  have hh := arbitrary_axis_deriv hN F G (f.cont.comp hc) (fun i => (f.grad_cont e i).comp hc) hd X (x e)
  simpa only [restFlow,F,G,Function.update_eq_self] using hh

def linkTransform (a b x : RestCfg N n) : RestCfg N n := a*x*b

theorem linkTransform_cont (a b : RestCfg N n) : Continuous (linkTransform a b) := by
  exact (continuous_const.mul continuous_id).mul continuous_const

theorem linkTransform_rotate (a b x : RestCfg N n) (e : Fin n) (i : Axis N) (t : ℝ) :
    linkTransform a b (restRotate e i t x) =
      restFlow e (adjointLie (a e) (sunLieBasis N i)) t (linkTransform a b x) := by
  funext j
  by_cases h : j=e
  · subst j
    simp only [linkTransform,restRotate,restFlow,Pi.mul_apply,Function.update_self,flow_adjoint,axisPath]
    group
  · simp [linkTransform,restRotate,restFlow,Function.update_of_ne h]

theorem linkTransform_integral (a b : RestCfg N n) (f : RestCfg N n → ℝ) :
    (∫ x, f (linkTransform a b x) ∂restHaar N n) = ∫ x, f x ∂restHaar N n := by
  have hh := integral_mul_left_eq_self (μ := restHaar N n) (fun x => f (x*b)) a
  exact hh.trans (integral_mul_right_eq_self (μ := restHaar N n) f b)

def transformState (hN : 0 < N) (a b : RestCfg N n) (f : RestState N n) : RestState N n where
  wave := f.wave ∘ linkTransform a b
  grad := fun e i x => ∑ j, inner ℝ (sunLieBasis N j) (adjointLie (a e) (sunLieBasis N i)) *
    f.grad e j (linkTransform a b x)
  cont := f.cont.comp (linkTransform_cont a b)
  grad_cont := fun e i => continuous_finsetSum _ fun j _ => continuous_const.mul
    ((f.grad_cont e j).comp (linkTransform_cont a b))
  deriv_eq := fun e i x => by
    simpa only [Function.comp_def,linkTransform_rotate] using
      restFlow_deriv hN f e (adjointLie (a e) (sunLieBasis N i)) (linkTransform a b x)

theorem adjoint_coeff_sq (a : SUN N) (d : Axis N → ℝ) :
    (∑ i, (∑ j, inner ℝ (sunLieBasis N j) (adjointLie a (sunLieBasis N i))*d j)^2) =
      ∑ i, (d i)^2 := by
  let B := sunLieBasis N
  let C := B.map (adjointLie a)
  let Y := ∑ j, d j • B j
  have hB (j : Axis N) : inner ℝ (B j) Y = d j := B.orthonormal.inner_right_fintype d j
  have hC (i : Axis N) : (∑ j, inner ℝ (B j) (adjointLie a (B i))*d j) = inner ℝ (C i) Y := by
    rw [show C i = adjointLie a (B i) from OrthonormalBasis.map_apply _ _ _]
    unfold Y
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = d j * inner ℝ (adjointLie a (B i)) (B j) := by rw [real_inner_comm (adjointLie a (B i)) (B j),mul_comm]
      _ = _ := (real_inner_smul_right _ _ _).symm
  change (∑ i, (∑ j, inner ℝ (B j) (adjointLie a (B i))*d j)^2) = _
  simp_rw [hC,C.sum_sq_inner_right,← hB,B.sum_sq_inner_right]

theorem transformState_mass (hN : 0 < N) (a b : RestCfg N n) (f : RestState N n) :
    (∫ x, ((transformState hN a b f).wave x)^2 ∂restHaar N n) =
      ∫ x, (f.wave x)^2 ∂restHaar N n :=
  linkTransform_integral a b (fun x => (f.wave x)^2)

theorem transformState_grad_sum (hN : 0 < N) (a b : RestCfg N n) (f : RestState N n)
    (e : Fin n) (x : RestCfg N n) :
    (∑ i, ((transformState hN a b f).grad e i x)^2) =
      ∑ i, (f.grad e i (linkTransform a b x))^2 :=
  adjoint_coeff_sq (a e) (fun j => f.grad e j (linkTransform a b x))

end SUNRigidity
end YMMassGap
