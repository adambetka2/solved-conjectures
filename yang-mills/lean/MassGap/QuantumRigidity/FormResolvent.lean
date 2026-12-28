module

public import MassGap.QuantumRigidity.ClosedGraph
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open scoped BigOperators ENNReal
open MeasureTheory Set Real Topology Filter
namespace YMMassGap
namespace SUNRigidity

section AbstractForm
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def shiftedBilin (q : G →L[ℝ] H) (κ : ℝ) : G →L[ℝ] G →L[ℝ] ℝ :=
  (κ • innerSL ℝ) + (innerSL ℝ).bilinearComp q q

theorem shiftedBilin_apply (q : G →L[ℝ] H) (κ : ℝ) (x y : G) :
    shiftedBilin q κ x y = κ * inner ℝ x y + inner ℝ (q x) (q y) := by
  simp [shiftedBilin, ContinuousLinearMap.bilinearComp_apply]
  exact Or.inl rfl

theorem shiftedBilin_symm (q : G →L[ℝ] H) (κ : ℝ) (x y : G) :
    shiftedBilin q κ x y = shiftedBilin q κ y x := by
  simp only [shiftedBilin_apply]
  rw [real_inner_comm x y,real_inner_comm (q x) (q y)]

theorem shiftedBilin_coercive (q : G →L[ℝ] H) {κ : ℝ} (hκ : 0 < κ) :
    IsCoercive (shiftedBilin q κ) := by
  refine ⟨κ,hκ,?_⟩
  intro x
  rw [shiftedBilin_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖q x‖]

def formEquiv (q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ) : G ≃L[ℝ] G :=
  (shiftedBilin_coercive q hκ).continuousLinearEquivOfBilin

def weakSolve (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ) : H →L[ℝ] G :=
  (formEquiv q κ hκ).symm.toContinuousLinearMap.comp i.adjoint

theorem weakSolve_spec (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ) (z : H) (v : G) :
    shiftedBilin q κ (weakSolve i q κ hκ z) v = inner ℝ z (i v) := by
  rw [← (shiftedBilin_coercive q hκ).continuousLinearEquivOfBilin_apply]
  change inner ℝ (formEquiv q κ hκ ((formEquiv q κ hκ).symm (i.adjoint z))) v = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact i.adjoint_inner_left v z

def formResolvent (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ) : H →L[ℝ] H :=
  i.comp (weakSolve i q κ hκ)

theorem formResolvent_symmetric (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ) (x y : H) :
    inner ℝ (formResolvent i q κ hκ x) y = inner ℝ x (formResolvent i q κ hκ y) := by
  change inner ℝ (i (weakSolve i q κ hκ x)) y = inner ℝ x (i (weakSolve i q κ hκ y))
  calc
    _ = inner ℝ y (i (weakSolve i q κ hκ x)) := real_inner_comm _ _
    _ = shiftedBilin q κ (weakSolve i q κ hκ y) (weakSolve i q κ hκ x) := (weakSolve_spec i q κ hκ y _).symm
    _ = shiftedBilin q κ (weakSolve i q κ hκ x) (weakSolve i q κ hκ y) := shiftedBilin_symm q κ _ _
    _ = _ := weakSolve_spec i q κ hκ x _

theorem formResolvent_nonneg (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ) (x : H) :
    0 ≤ inner ℝ x (formResolvent i q κ hκ x) := by
  change 0 ≤ inner ℝ x (i (weakSolve i q κ hκ x))
  rw [← weakSolve_spec i q κ hκ x,shiftedBilin_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  positivity

theorem formResolvent_injective (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ)
    (hi : Function.Injective i) (hd : DenseRange i) :
    Function.Injective (formResolvent i q κ hκ) := by
  intro x y heq
  have hz : formResolvent i q κ hκ (x-y) = 0 := by rw [map_sub,heq,sub_self]
  change i (weakSolve i q κ hκ (x-y)) = 0 at hz
  have hs : weakSolve i q κ hκ (x-y) = 0 := hi (hz.trans (map_zero i).symm)
  have hh (v : G) : inner ℝ (x-y) (i v) = 0 := by
    rw [← weakSolve_spec i q κ hκ (x-y),hs,map_zero]
    rfl
  have hself : inner ℝ (x-y) (x-y) = 0 :=
    hd.induction_on (p := fun v => inner ℝ (x-y) v = 0) (x-y)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hh
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

theorem symmetric_denseRange (R : H →L[ℝ] H)
    (hs : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y)) (hi : Function.Injective R) :
    DenseRange R := by
  have hAdj : R.adjoint = R := LinearMap.IsSymmetric.clm_adjoint_eq hs
  have hker : R.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have htop : R.toLinearMap.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,R.orthogonal_range,hAdj,hker]
  rw [DenseRange,dense_iff_closure_eq]
  exact congrArg (fun S : Submodule ℝ H => (S : Set H)) htop

theorem formResolvent_dense (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ)
    (hi : Function.Injective i) (hd : DenseRange i) :
    DenseRange (formResolvent i q κ hκ) :=
  symmetric_denseRange _ (formResolvent_symmetric i q κ hκ) (formResolvent_injective i q κ hκ hi hd)

theorem formResolvent_compact (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ)
    (hc : IsCompactOperator i) : IsCompactOperator (formResolvent i q κ hκ) :=
  hc.comp_clm _

def inverseShift (R : H →L[ℝ] H) (hi : Function.Injective R) (κ : ℝ) : H →ₗ.[ℝ] H where
  domain := R.toLinearMap.range
  toFun := (LinearEquiv.ofInjective R.toLinearMap hi).symm.toLinearMap -
    κ • R.toLinearMap.range.subtype

def inverseShift_arg (R : H →L[ℝ] H) (hi : Function.Injective R) (κ : ℝ) (z : H) :
    (inverseShift R hi κ).domain := ⟨R z,⟨z,rfl⟩⟩

theorem inverseShift_apply (R : H →L[ℝ] H) (hi : Function.Injective R) (κ : ℝ) (z : H) :
    inverseShift R hi κ (inverseShift_arg R hi κ z) = z-κ • R z := by
  change (LinearEquiv.ofInjective R.toLinearMap hi).symm
    ⟨R z,⟨z,rfl⟩⟩ - κ • R z = _
  rw [show (⟨R z,⟨z,rfl⟩⟩ : R.toLinearMap.range) = LinearEquiv.ofInjective R.toLinearMap hi z from rfl,
    LinearEquiv.symm_apply_apply]

theorem inverseShift_dense (R : H →L[ℝ] H) (hi : Function.Injective R) (κ : ℝ) (hd : DenseRange R) :
    Dense ((inverseShift R hi κ).domain : Set H) := hd

theorem inverseShift_selfAdjoint (R : H →L[ℝ] H) (hi : Function.Injective R) (κ : ℝ)
    (hs : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y)) :
    IsSelfAdjoint (inverseShift R hi κ) := by
  let T := inverseShift R hi κ
  have hd : Dense (T.domain : Set H) := inverseShift_dense R hi κ (symmetric_denseRange R hs hi)
  have hsym : T.IsFormalAdjoint T := by
    intro x y
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    have hx : x = inverseShift_arg R hi κ a := Subtype.ext ha.symm
    have hy : y = inverseShift_arg R hi κ b := Subtype.ext hb.symm
    rw [hx,hy]
    change inner ℝ (inverseShift R hi κ (inverseShift_arg R hi κ a)) (R b) =
      inner ℝ (R a) (inverseShift R hi κ (inverseShift_arg R hi κ b))
    rw [inverseShift_apply,inverseShift_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,hs a b]
  have hdom (y : H) (hy : y ∈ T.adjoint.domain) : y ∈ T.domain := by
    obtain ⟨w,hw⟩ := (LinearPMap.mem_adjoint_domain_iff_exists (T := T) y).mp hy
    have hinner (z : H) : inner ℝ (R (w+κ • y)) z = inner ℝ y z := by
      have hh := hw (inverseShift_arg R hi κ z)
      change inner ℝ w (R z) = inner ℝ y (inverseShift R hi κ (inverseShift_arg R hi κ z)) at hh
      rw [inverseShift_apply,inner_sub_right,real_inner_smul_right] at hh
      rw [hs,inner_add_left,real_inner_smul_left,hh]
      ring
    have heq : R (w+κ • y) = y := ext_inner_right ℝ hinner
    exact ⟨w+κ • y,heq⟩
  change T.adjoint = T
  apply LinearPMap.ext
  · exact le_antisymm hdom (hsym.le_adjoint hd).1
  · intro y hyA hyT
    exact LinearPMap.adjoint_apply_eq hd ⟨y,hyA⟩ (fun x => hsym ⟨y,hyT⟩ x)

end AbstractForm
end SUNRigidity
end YMMassGap
