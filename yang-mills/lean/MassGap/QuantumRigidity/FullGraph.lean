module

public import MassGap.QuantumRigidity.FormResolvent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped BigOperators ENNReal
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n r k : ℕ}

def splitCfg (x : RestCfg N (n+1)) : SUN N × RestCfg N n := (x 0,fun j => x j.succ)
def joinCfg (z : SUN N × RestCfg N n) : RestCfg N (n+1) := Fin.cons z.1 z.2

theorem splitCfg_cont : Continuous (splitCfg (N := N) (n := n)) :=
  (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)

theorem joinCfg_cont : Continuous (joinCfg (N := N) (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

@[simp] theorem split_join (z : SUN N × RestCfg N n) : splitCfg (joinCfg z) = z := by
  rcases z with ⟨u,x⟩
  simp [splitCfg,joinCfg]

@[simp] theorem join_split (x : RestCfg N (n+1)) : joinCfg (splitCfg x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [splitCfg,joinCfg]

theorem split_rotate_zero (i : Axis N) (t : ℝ) (x : RestCfg N (n+1)) :
    splitCfg (restRotate 0 i t x) = (axisPath N i t*(splitCfg x).1,(splitCfg x).2) := by
  apply Prod.ext
  · simp [splitCfg,restRotate]
  · funext j
    simp [splitCfg,restRotate]

theorem split_rotate_succ (e : Fin n) (i : Axis N) (t : ℝ) (x : RestCfg N (n+1)) :
    splitCfg (restRotate e.succ i t x) = ((splitCfg x).1,restRotate e i t (splitCfg x).2) := by
  apply Prod.ext
  · simp [splitCfg,restRotate,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero e))]
  · funext j
    by_cases h : j=e
    · subst j; simp [splitCfg,restRotate]
    · have h' : j.succ ≠ e.succ := fun he => h (Fin.succ_injective _ he)
      simp [splitCfg,restRotate,Function.update_of_ne h,Function.update_of_ne h']

theorem join_rotate_head (i : Axis N) (t : ℝ) (u : SUN N) (x : RestCfg N n) :
    joinCfg (axisPath N i t*u,x) = restRotate 0 i t (joinCfg (u,x)) := by
  apply (show Function.Injective (splitCfg (N := N) (n := n)) from fun a b h =>
    (join_split a).symm.trans ((congrArg joinCfg h).trans (join_split b)))
  rw [split_rotate_zero,split_join,split_join]

theorem join_rotate_tail (e : Fin n) (i : Axis N) (t : ℝ) (u : SUN N) (x : RestCfg N n) :
    joinCfg (u,restRotate e i t x) = restRotate e.succ i t (joinCfg (u,x)) := by
  apply (show Function.Injective (splitCfg (N := N) (n := n)) from fun a b h =>
    (join_split a).symm.trans ((congrArg joinCfg h).trans (join_split b)))
  rw [split_rotate_succ,split_join,split_join]

def fullToCore (f : FullState N n) : RestState N (n+1) where
  wave := f.wave ∘ splitCfg
  grad := fun e i => Fin.cases (f.linkGrad i ∘ splitCfg) (fun d => f.restGrad d i ∘ splitCfg) e
  cont := f.cont.comp splitCfg_cont
  grad_cont := fun e i => Fin.cases ((f.link_cont i).comp splitCfg_cont)
    (fun d => (f.rest_cont d i).comp splitCfg_cont) e
  deriv_eq := fun e i x => by
    refine Fin.cases ?_ (fun d => ?_) e
    · simpa only [Fin.cases_zero,Function.comp_def,split_rotate_zero] using
        f.link_deriv i (splitCfg x).1 (splitCfg x).2
    · simpa only [Fin.cases_succ,Function.comp_def,split_rotate_succ] using
        f.rest_deriv d i (splitCfg x).1 (splitCfg x).2

def coreToFull (f : RestState N (n+1)) : FullState N n where
  wave := f.wave ∘ joinCfg
  linkGrad := fun i => f.grad 0 i ∘ joinCfg
  restGrad := fun e i => f.grad e.succ i ∘ joinCfg
  cont := f.cont.comp joinCfg_cont
  link_cont := fun i => (f.grad_cont 0 i).comp joinCfg_cont
  rest_cont := fun e i => (f.grad_cont e.succ i).comp joinCfg_cont
  link_deriv := fun i u x => by
    simpa only [Function.comp_def,join_rotate_head] using f.deriv_eq 0 i (joinCfg (u,x))
  rest_deriv := fun e i u x => by
    simpa only [Function.comp_def,join_rotate_tail] using f.deriv_eq e.succ i (joinCfg (u,x))

theorem fullToCore_wave_inverse (f : RestState N (n+1)) :
    (fullToCore (coreToFull f)).wave = f.wave := by
  funext x; simp [fullToCore,coreToFull,Function.comp_def]

theorem fullToCore_grad_inverse (f : RestState N (n+1)) :
    (fullToCore (coreToFull f)).grad = f.grad := by
  funext e i x
  refine Fin.cases ?_ (fun d => ?_) e <;> simp [fullToCore,coreToFull,Function.comp_def]

theorem fullToCore_surjective : Function.Surjective (fullToCore (N := N) (n := n)) := by
  intro f
  refine ⟨coreToFull f,?_⟩
  have h1 := fullToCore_wave_inverse f
  have h2 := fullToCore_grad_inverse f
  generalize he : fullToCore (coreToFull f) = g at h1 h2 ⊢
  cases f; cases g
  rw [RestState.mk.injEq]
  exact ⟨h1,h2⟩

private theorem cont_integrable {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem split_integral (h : SUN N × RestCfg N n → ℝ) (hh : Continuous h) :
    (∫ x : RestCfg N (n+1), h (splitCfg x) ∂restHaar N (n+1)) =
      ∫ u : SUN N, ∫ y : RestCfg N n, h (u,y) ∂restHaar N n ∂sunHaar N := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SUN N) (0:Fin (n+1))
  have hp : MeasurePreserving e (restHaar N (n+1)) ((sunHaar N).prod (restHaar N n)) :=
    measurePreserving_piFinSuccAbove (fun _ => sunHaar N) 0
  have heq : (fun x => e x) = splitCfg (N := N) (n := n) := by
    funext x
    apply Prod.ext
    · rfl
    · funext j
      change x ((0:Fin (n+1)).succAbove j) = x j.succ
      rw [Fin.zero_succAbove]
  rw [← heq,hp.integral_comp']
  exact integral_prod _ (cont_integrable hh)

theorem full_mass_core (f : FullState N n) :
    (∫ x, ((fullToCore f).wave x)^2 ∂restHaar N (n+1)) = fullMass f := by
  change (∫ x, (f.wave (splitCfg x))^2 ∂restHaar N (n+1)) = _
  rw [split_integral (fun z => (f.wave z)^2) (f.cont.pow 2)]
  rfl

theorem fullRestGrad_integral (f : FullState N n) (e : Fin n) (i : Axis N) :
    (∫ x, ((fullToCore f).grad e.succ i x)^2 ∂restHaar N (n+1)) =
      ∫ u : SUN N, ∫ y : RestCfg N n, (f.restGrad e i (u,y))^2 ∂restHaar N n ∂sunHaar N := by
  change (∫ x, (f.restGrad e i (splitCfg x))^2 ∂restHaar N (n+1)) = _
  exact split_integral _ ((f.rest_cont e i).pow 2)

theorem fullLinkGrad_integral (f : FullState N n) (i : Axis N) :
    (∫ x, ((fullToCore f).grad 0 i x)^2 ∂restHaar N (n+1)) =
      ∫ u : SUN N, ∫ y : RestCfg N n, (f.linkGrad i (u,y))^2 ∂restHaar N n ∂sunHaar N := by
  change (∫ x, (f.linkGrad i (splitCfg x))^2 ∂restHaar N (n+1)) = _
  exact split_integral _ ((f.link_cont i).pow 2)

def fullPotential (M : LocalModel N n r k) (J : ℝ) (x : RestCfg N (n+1)) : ℝ :=
  J*(M.restPotential (splitCfg x).2 + M.incPotential (splitCfg x).1 (splitCfg x).2)

variable [Fact (2 ≤ N)]

theorem fullPotential_cont (M : LocalModel N n r k) (J : ℝ) :
    Continuous (fullPotential M J) :=
  continuous_const.mul ((M.continuous_restPotential.comp (continuous_snd.comp splitCfg_cont)).add
    (M.continuous_incPotential.comp splitCfg_cont))

theorem fullPotential_nonneg (M : LocalModel N n r k) (J : ℝ) (hJ : 0 ≤ J) (x : RestCfg N (n+1)) :
    0 ≤ fullPotential M J x :=
  mul_nonneg hJ (add_nonneg (M.restPotential_nonneg _) (M.incPotential_nonneg _ _))

def fullJointDensity (M : LocalModel N n r k) (κ J : ℝ) (f : FullState N n)
    (z : SUN N × RestCfg N n) : ℝ :=
  κ*(∑ i, (f.linkGrad i z)^2) + frozenDensity M κ J z.1 (f.slice z.1) z.2

private theorem jointFrozen_cont (M : LocalModel N n r k) (κ J : ℝ) (f : FullState N n) :
    Continuous (fun z : SUN N × RestCfg N n => frozenDensity M κ J z.1 (f.slice z.1) z.2) := by
  unfold frozenDensity restDensity FullState.slice
  exact ((continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun i _ => (f.rest_cont e i).pow 2)).add
      ((continuous_const.mul (M.continuous_restPotential.comp continuous_snd)).mul (f.cont.pow 2))).add
      ((continuous_const.mul M.continuous_incPotential).mul (f.cont.pow 2))

theorem fullJointDensity_cont (M : LocalModel N n r k) (κ J : ℝ) (f : FullState N n) :
    Continuous (fullJointDensity M κ J f) :=
  (continuous_const.mul (continuous_finsetSum _ fun i _ => (f.link_cont i).pow 2)).add
    (jointFrozen_cont M κ J f)

theorem fullJointDensity_energy (M : LocalModel N n r k) (κ J : ℝ) (f : FullState N n) :
    (∫ u : SUN N, ∫ y : RestCfg N n, fullJointDensity M κ J f (u,y) ∂restHaar N n ∂sunHaar N) =
      fullEnergy M κ J f := by
  unfold fullJointDensity
  have hc : Continuous (fun z : SUN N × RestCfg N n => ∑ i, (f.linkGrad i z)^2) :=
    continuous_finsetSum _ fun i _ => (f.link_cont i).pow 2
  have hL (u : SUN N) : Integrable (fun y : RestCfg N n => ∑ i, (f.linkGrad i (u,y))^2) (restHaar N n) :=
    cont_integrable (hc.comp (continuous_const.prodMk continuous_id))
  have hF (u : SUN N) : Integrable (fun y : RestCfg N n => frozenDensity M κ J u (f.slice u) y) (restHaar N n) :=
    cont_integrable (frozenDensity_cont M κ J u (f.slice u))
  have he (u : SUN N) :
      (∫ y : RestCfg N n, κ*(∑ i, (f.linkGrad i (u,y))^2) +
        frozenDensity M κ J u (f.slice u) y ∂restHaar N n) =
      κ*(∫ y : RestCfg N n, ∑ i, (f.linkGrad i (u,y))^2 ∂restHaar N n) +
        frozenEnergy M κ J u (f.slice u) := by
    rw [integral_add (f := fun y => κ*(∑ i, (f.linkGrad i (u,y))^2))
      (g := fun y => frozenDensity M κ J u (f.slice u) y)
      ((hL u).const_mul _) (hF u), integral_const_mul]
    rfl
  simp_rw [he]
  have hiL : Integrable (fun u : SUN N => ∫ y : RestCfg N n, ∑ i, (f.linkGrad i (u,y))^2 ∂restHaar N n) (sunHaar N) :=
    (cont_integrable (μ := (sunHaar N).prod (restHaar N n)) hc).integral_prod_left
  have hiF : Integrable (fun u : SUN N => frozenEnergy M κ J u (f.slice u)) (sunHaar N) :=
    (cont_integrable (μ := (sunHaar N).prod (restHaar N n)) (jointFrozen_cont M κ J f)).integral_prod_left
  rw [integral_add (f := fun u => κ*(∫ y : RestCfg N n, ∑ i, (f.linkGrad i (u,y))^2 ∂restHaar N n))
    (g := fun u => frozenEnergy M κ J u (f.slice u)) (hiL.const_mul _) hiF,integral_const_mul]
  rfl

omit [Fact (2 ≤ N)] in
theorem cfgAxisEnergy_integral (g : RestState N (n+1)) :
    cfgAxisEnergy g.grad = ∫ x : RestCfg N (n+1), ∑ e, ∑ i, (g.grad e i x)^2 ∂restHaar N (n+1) := by
  unfold cfgAxisEnergy cfgLinkEnergy
  rw [integral_finsetSum (f := fun e (x : RestCfg N (n+1)) => ∑ i, (g.grad e i x)^2) _ (fun e _ => cont_integrable (continuous_finsetSum _ fun i _ => (g.grad_cont e i).pow 2))]
  congr 1; funext e
  rw [integral_finsetSum (f := fun i (x : RestCfg N (n+1)) => (g.grad e i x)^2) _ (fun i _ => cont_integrable ((g.grad_cont e i).pow 2))]

theorem fullEnergy_core (M : LocalModel N n r k) (κ J : ℝ) (f : FullState N n) :
    κ * cfgAxisEnergy (fullToCore f).grad +
       (∫ x, fullPotential M J x * ((fullToCore f).wave x)^2 ∂restHaar N (n+1)) =
      fullEnergy M κ J f := by
  let g := fullToCore f
  change κ * cfgAxisEnergy g.grad + (∫ x, fullPotential M J x * (g.wave x)^2 ∂restHaar N (n+1)) = _
  rw [cfgAxisEnergy_integral,← integral_const_mul,
    ← integral_add (f := fun x => κ*(∑ e, ∑ i, (g.grad e i x)^2))
      (g := fun x => fullPotential M J x * (g.wave x)^2)
      (cont_integrable (continuous_const.mul (continuous_finsetSum _ fun e _ =>
        continuous_finsetSum _ fun i _ => (g.grad_cont e i).pow 2)))
      (cont_integrable ((fullPotential_cont M J).mul (g.cont.pow 2)))]
  have heq : (fun x : RestCfg N (n+1) => κ*(∑ e, ∑ i, (g.grad e i x)^2) +
      fullPotential M J x * (g.wave x)^2) = fun x => fullJointDensity M κ J f (splitCfg x) := by
    funext x
    unfold g
    simp only [Fin.sum_univ_succ,fullToCore,Fin.cases_zero,Fin.cases_succ,Function.comp_def,
      fullJointDensity,fullPotential,frozenDensity,restDensity,FullState.slice]
    ring
  rw [heq,split_integral _ (fullJointDensity_cont M κ J f),fullJointDensity_energy]

end SUNRigidity
end YMMassGap
