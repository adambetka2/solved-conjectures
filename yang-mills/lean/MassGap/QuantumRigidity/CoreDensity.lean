module

public import MassGap.QuantumRigidity.GraphCompactness
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n : ℕ}

def restConst (c : ℝ) : RestState N n where
  wave := fun _ => c
  grad := fun _ _ _ => 0
  cont := continuous_const
  grad_cont := fun _ _ => continuous_const
  deriv_eq := fun _ _ _ => hasDerivAt_const _ _

def restAdd (f g : RestState N n) : RestState N n where
  wave := fun x => f.wave x+g.wave x
  grad := fun e i x => f.grad e i x+g.grad e i x
  cont := f.cont.add g.cont
  grad_cont := fun e i => (f.grad_cont e i).add (g.grad_cont e i)
  deriv_eq := fun e i x => (f.deriv_eq e i x).add (g.deriv_eq e i x)

theorem restRotate_zero (e : Fin n) (i : Axis N) (x : RestCfg N n) :
    restRotate e i 0 x = x := by
  simp [restRotate,axisPath_zero]

def restSMul (c : ℝ) (f : RestState N n) : RestState N n where
  wave := fun x => c*f.wave x
  grad := fun e i x => c*f.grad e i x
  cont := continuous_const.mul f.cont
  grad_cont := fun e i => continuous_const.mul (f.grad_cont e i)
  deriv_eq := fun e i x => (f.deriv_eq e i x).const_mul c

def restMul (f g : RestState N n) : RestState N n where
  wave := fun x => f.wave x*g.wave x
  grad := fun e i x => f.grad e i x*g.wave x+f.wave x*g.grad e i x
  cont := f.cont.mul g.cont
  grad_cont := fun e i => ((f.grad_cont e i).mul g.cont).add (f.cont.mul (g.grad_cont e i))
  deriv_eq := fun e i x => by
    have h := (f.deriv_eq e i x).mul (g.deriv_eq e i x)
    convert h using 1; simp [restRotate_zero]

def coreMap (f : RestState N n) : C(RestCfg N n,ℝ) := ⟨f.wave,f.cont⟩

def restCoreAlgebra (N n : ℕ) : Subalgebra ℝ C(RestCfg N n,ℝ) where
  carrier := Set.range (coreMap : RestState N n → _)
  zero_mem' := ⟨restConst 0,rfl⟩
  one_mem' := ⟨restConst 1,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨restAdd f g,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨restMul f g,rfl⟩
  algebraMap_mem' := fun c => ⟨restConst c,rfl⟩

section
variable [Fact (2 ≤ N)]

def coreCap (e : Fin n) (a : SUN N) (R : ℝ) (hR : 0 < R) : RestState N n where
  wave := fun x => capPacket R (x e*a⁻¹)
  grad := fun d i x => if d=e then capPacketGrad R (sunLieBasis N i) (x e*a⁻¹) else 0
  cont := (capPacket_cont R).comp ((continuous_apply e).mul continuous_const)
  grad_cont := fun d i => by
    by_cases h : d=e
    · simp only [h,ite_true]
      exact (capPacketGrad_cont R (sunLieBasis N i)).comp ((continuous_apply e).mul continuous_const)
    · simp [h,continuous_const]
  deriv_eq := fun d i x => by
    by_cases h : d=e
    · subst d
      simp only [ite_true,restRotate,Function.update_self]
      simpa only [axisPath,mul_assoc] using capPacket_hasDeriv R (sunLieBasis N i) (x e*a⁻¹) hR
    · simp only [h,ite_false,restRotate,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _

theorem capPacket_identity (R : ℝ) : capPacket R (1 : SUN N) = 1 := by
  have h : 2*(N:ℝ)*(1-normTrace (1:SUN N)) = 0 := by
    rw [← identity_deficit]
    simp
  unfold capPacket deficit cutoffSq
  rw [h,zero_div,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),one_pow]

theorem restCore_separates : (restCoreAlgebra N n).SeparatesPoints := by
  intro x y hxy
  have hex : ∃ e, x e ≠ y e := by
    by_contra hn
    push Not at hn
    exact hxy (funext hn)
  obtain ⟨e,he⟩ := hex
  let U := y e*(x e)⁻¹
  have hU : U ≠ 1 := by
    intro h
    apply he
    have hh := congrArg (fun z : SUN N => z*x e) h
    simpa [U,mul_assoc] using hh.symm
  have hmatrix : U.val ≠ 1 := fun h => hU (Subtype.ext h)
  let R := ‖U.val-1‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hmatrix)
  let f := coreCap e (x e) R hR
  refine ⟨f.wave,⟨coreMap f,⟨f,rfl⟩,rfl⟩,?_⟩
  change capPacket R (x e*(x e)⁻¹) ≠ capPacket R (y e*(x e)⁻¹)
  rw [mul_inv_cancel,capPacket_identity,
    capPacket_zero_outside hR U (by change ¬ ‖U.val-1‖ < R; exact lt_irrefl _)]
  exact one_ne_zero

theorem restCore_dense : Dense (restCoreAlgebra N n : Set C(RestCfg N n,ℝ)) := by
  rw [dense_iff_closure_eq]
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (restCoreAlgebra N n) restCore_separates
  exact congrArg (fun A : Subalgebra ℝ C(RestCfg N n,ℝ) => (A : Set C(RestCfg N n,ℝ))) h

def coreLp (f : RestState N n) : Lp ℝ 2 (restHaar N n) :=
  ContinuousMap.toLp 2 (restHaar N n) ℝ (coreMap f)

theorem coreLp_dense : DenseRange (coreLp (N := N) (n := n)) := by
  let T := ContinuousMap.toLp (E := ℝ) 2 (restHaar N n) ℝ
  have hd : DenseRange T := ContinuousMap.toLp_denseRange _ _ _ (by norm_num)
  have hx := restCore_dense (N := N) (n := n)
  have heq : Set.range (coreLp (N := N) (n := n)) = T '' (restCoreAlgebra N n : Set C(RestCfg N n,ℝ)) := by
    ext x; constructor
    · rintro ⟨f,rfl⟩
      exact ⟨coreMap f,⟨f,rfl⟩,rfl⟩
    · rintro ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨f,rfl⟩
  rw [DenseRange,heq]
  exact hd.dense_image T.continuous hx

end

private theorem cont_integrable {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem rest_grad_integral_zero (f : RestState N (n+1)) (e : Fin (n+1)) (i : Axis N) :
    ∫ x : RestCfg N (n+1), f.grad e i x ∂restHaar N (n+1) = 0 := by
  rw [insertNth_integral e _ (f.grad_cont e i)]
  have heq (y : RestCfg N n) :
      ∫ u : SUN N, f.grad e i (e.insertNth (α := fun _ => SUN N) u y) ∂sunHaar N = 0 := by
    have hc : Continuous (fun u : SUN N => e.insertNth (α := fun _ => SUN N) u y) :=
      (insertNth_continuous e).comp (continuous_id.prodMk continuous_const)
    apply sunHaar_left_ibp i (f.cont.comp hc) ((f.grad_cont e i).comp hc)
    intro u
    have hh := f.deriv_eq e i (e.insertNth (α := fun _ => SUN N) u y)
    simpa only [rotate_insertNth,Function.comp_def] using hh
  simp_rw [heq]
  simp

theorem rest_ibp (f g : RestState N (n+1)) (e : Fin (n+1)) (i : Axis N) :
    (∫ x, f.grad e i x * g.wave x ∂restHaar N (n+1)) =
      -(∫ x, f.wave x * g.grad e i x ∂restHaar N (n+1)) := by
  have h := rest_grad_integral_zero (restMul f g) e i
  change (∫ x, f.grad e i x * g.wave x + f.wave x * g.grad e i x ∂restHaar N (n+1)) = 0 at h
  rw [integral_add (f := fun x => f.grad e i x * g.wave x) (g := fun x => f.wave x * g.grad e i x)
    (cont_integrable ((f.grad_cont e i).mul g.cont))
    (cont_integrable (f.cont.mul (g.grad_cont e i)))] at h
  linarith

end SUNRigidity
end YMMassGap
