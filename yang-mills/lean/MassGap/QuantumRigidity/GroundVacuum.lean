module

public import MassGap.QuantumRigidity.WilsonHamiltonian
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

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

section Abstract
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

abbrev EigenSector (R : H →L[ℝ] H) (μ : ℝ) := Module.End.eigenspace R.toLinearMap μ

omit [CompleteSpace H] in
theorem eigensector_closed (R : H →L[ℝ] H) (μ : ℝ) :
    IsClosed (EigenSector R μ : Set H) := by
  have heq : (EigenSector R μ : Set H) = {x | R x = μ • x} := by
    ext x; exact Module.End.mem_eigenspace_iff
  rw [heq]
  exact isClosed_eq R.continuous (continuous_id.const_smul μ)

instance eigensector_complete (R : H →L[ℝ] H) (μ : ℝ) : CompleteSpace (EigenSector R μ) := by
  have : IsClosed (EigenSector R μ : Set H) := eigensector_closed R μ
  exact IsClosed.completeSpace_coe

theorem compact_positive_max_eigen (R : H →L[ℝ] H) (hc : IsCompactOperator R)
    (hs : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y))
    (hp : ∀ x, 0 ≤ inner ℝ x (R x)) (hR : R ≠ 0) :
    ∃ x : H, ‖x‖ = 1 ∧ R x = ‖R‖ • x := by
  obtain ⟨μ,hμ,hval⟩ := exists_eNorm_quasispectrum_eq_spectralRadius ℝ R
  rw [R.spectralRadius_eq_eNorm (LinearMap.IsSymmetric.isSelfAdjoint hs)] at hval
  have hn : ‖μ‖ = ‖R‖ := congrArg (fun a : NNReal => (a:ℝ)) (ENNReal.coe_inj.mp hval)
  have hμne : μ ≠ 0 := by
    intro he
    subst μ
    rw [norm_zero] at hn
    exact hR (norm_eq_zero.mp hn.symm)
  rw [quasispectrum_eq_spectrum_union_zero] at hμ
  have hspec : μ ∈ spectrum ℝ R := hμ.resolve_right (by simpa using hμne)
  have hEig := (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hc hμne).mpr hspec
  obtain ⟨v,hv,hvne⟩ := hEig.exists_hasEigenvector
  rw [Module.End.mem_genEigenspace_one] at hv
  change R v = μ • v at hv
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hμp : 0 ≤ μ := by
    have hh := hp v
    rw [hv,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
    exact (mul_nonneg_iff_of_pos_right (show 0 < ‖v‖^2 by positivity)).mp hh
  have he : μ = ‖R‖ := by rwa [Real.norm_eq_abs,abs_of_nonneg hμp] at hn
  let x := ‖v‖⁻¹ • v
  refine ⟨x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp),inv_mul_cancel₀ hvp.ne']
  · dsimp [x]
    rw [map_smul,hv,he,smul_comm]

theorem shiftedBilin_lower (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ)
    (hR : formResolvent i q κ hκ ≠ 0) (x : G) :
    ‖i x‖^2 ≤ ‖formResolvent i q κ hκ‖ * shiftedBilin q κ x x := by
  let ell := ‖formResolvent i q κ hκ‖
  have hell : 0 < ell := norm_pos_iff.mpr hR
  let y := weakSolve i q κ hκ (i x)
  have hxy : shiftedBilin q κ y x = ‖i x‖^2 := by
    rw [weakSolve_spec i q κ hκ (i x),real_inner_self_eq_norm_sq]
  have hyy : shiftedBilin q κ y y ≤ ell*‖i x‖^2 := by
    rw [weakSolve_spec i q κ hκ (i x)]
    change inner ℝ (i x) (formResolvent i q κ hκ (i x)) ≤ _
    calc
      _ ≤ ‖i x‖ * ‖formResolvent i q κ hκ (i x)‖ := real_inner_le_norm _ _
      _ ≤ ‖i x‖ * (ell * ‖i x‖) :=
        mul_le_mul_of_nonneg_left ((formResolvent i q κ hκ).le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hn : 0 ≤ shiftedBilin q κ (x - ell⁻¹ • y) (x - ell⁻¹ • y) := by
    rw [shiftedBilin_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    positivity
  have he : shiftedBilin q κ (x - ell⁻¹ • y) (x - ell⁻¹ • y) =
      shiftedBilin q κ x x - 2*ell⁻¹*shiftedBilin q κ y x + (ell⁻¹)^2*shiftedBilin q κ y y := by
    have hmap : shiftedBilin q κ (x-ell⁻¹ • y) = shiftedBilin q κ x - ell⁻¹ • shiftedBilin q κ y := by rw [map_sub,map_smul]
    rw [hmap]
    change shiftedBilin q κ x (x-ell⁻¹ • y) - ell⁻¹ * shiftedBilin q κ y (x-ell⁻¹ • y) = _
    simp only [map_sub,map_smul,smul_eq_mul]
    rw [shiftedBilin_symm q κ x y]
    ring
  rw [he,hxy] at hn
  have hmul := mul_le_mul_of_nonneg_left hyy (sq_nonneg ell⁻¹)
  have hB : 0 ≤ shiftedBilin q κ x x - ell⁻¹ * ‖i x‖^2 := by
    calc
      0 ≤ _ := hn
      _ ≤ shiftedBilin q κ x x - 2*ell⁻¹*‖i x‖^2 + (ell⁻¹)^2*(ell*‖i x‖^2) := by linarith
      _ = _ := by field_simp; ring
  have hh := mul_le_mul_of_nonneg_left hB hell.le
  rwa [mul_zero,mul_sub,← mul_assoc,mul_inv_cancel₀ hell.ne',one_mul,sub_nonneg] at hh

theorem shiftedBilin_defect (i q : G →L[ℝ] H) (κ : ℝ) (hκ : 0 < κ)
    (hR : formResolvent i q κ hκ ≠ 0) (x : G) :
    κ * ‖x - ‖formResolvent i q κ hκ‖⁻¹ • weakSolve i q κ hκ (i x)‖^2 ≤
      shiftedBilin q κ x x - ‖formResolvent i q κ hκ‖⁻¹ * ‖i x‖^2 := by
  let ell := ‖formResolvent i q κ hκ‖
  have hell : 0 < ell := norm_pos_iff.mpr hR
  let y := weakSolve i q κ hκ (i x)
  have hxy : shiftedBilin q κ y x = ‖i x‖^2 := by
    rw [weakSolve_spec i q κ hκ (i x),real_inner_self_eq_norm_sq]
  have hyy : shiftedBilin q κ y y ≤ ell*‖i x‖^2 := by
    rw [weakSolve_spec i q κ hκ (i x)]
    change inner ℝ (i x) (formResolvent i q κ hκ (i x)) ≤ _
    calc
      _ ≤ ‖i x‖ * ‖formResolvent i q κ hκ (i x)‖ := real_inner_le_norm _ _
      _ ≤ ‖i x‖ * (ell * ‖i x‖) :=
        mul_le_mul_of_nonneg_left ((formResolvent i q κ hκ).le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have he : shiftedBilin q κ (x - ell⁻¹ • y) (x - ell⁻¹ • y) =
      shiftedBilin q κ x x - 2*ell⁻¹*shiftedBilin q κ y x + (ell⁻¹)^2*shiftedBilin q κ y y := by
    have hmap : shiftedBilin q κ (x-ell⁻¹ • y) = shiftedBilin q κ x - ell⁻¹ • shiftedBilin q κ y := by rw [map_sub,map_smul]
    rw [hmap]
    change shiftedBilin q κ x (x-ell⁻¹ • y) - ell⁻¹ * shiftedBilin q κ y (x-ell⁻¹ • y) = _
    simp only [map_sub,map_smul,smul_eq_mul]
    rw [shiftedBilin_symm q κ x y]
    ring
  change κ * ‖x-ell⁻¹ • y‖^2 ≤ shiftedBilin q κ x x-ell⁻¹*‖i x‖^2
  calc
    _ ≤ shiftedBilin q κ (x - ell⁻¹ • y) (x - ell⁻¹ • y) := by
      rw [shiftedBilin_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖q (x-ell⁻¹ • y)‖]
    _ = _ := he
    _ ≤ shiftedBilin q κ x x-2*ell⁻¹*‖i x‖^2+(ell⁻¹)^2*(ell*‖i x‖^2) := by
      rw [hxy]
      have hh := mul_le_mul_of_nonneg_left hyy (sq_nonneg ell⁻¹)
      linarith
    _ = _ := by field_simp; ring

end Abstract

variable {N n r k : ℕ} [Fact (2 ≤ N)]

theorem fullShiftResolvent_ne_zero (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    fullShiftResolvent M κ J hκ ≠ 0 := by
  let x := waveLp (restConst (N := N) (n := n+1) 1)
  have hx : ‖x‖^2 = 1 := by rw [waveLp_norm_sq]; simp [restConst]
  intro h
  have hh : fullShiftResolvent M κ J hκ x = fullShiftResolvent M κ J hκ 0 := by rw [h]; rfl
  have he := fullShiftResolvent_inj M κ J hκ hh
  rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hx
  norm_num at hx

def groundEnergy (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) : ℝ :=
  ‖fullShiftResolvent M κ J hκ‖⁻¹ - κ

theorem fullClosedForm_ground_lower (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ)
    (x : closedGraph N (n+1)) :
    groundEnergy M κ J hκ * ‖graphInclusion x‖^2 ≤ fullClosedForm M κ J x x := by
  have hR := fullShiftResolvent_ne_zero M κ J hκ
  have hp : 0 < ‖fullShiftResolvent M κ J hκ‖ := norm_pos_iff.mpr hR
  have h := shiftedBilin_lower graphInclusion (potentialInclusion M J) κ hκ hR x
  have hh : ‖graphInclusion x‖^2 / ‖fullShiftResolvent M κ J hκ‖ ≤ shiftedBilin (potentialInclusion M J) κ x x := (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact h)
  rw [div_eq_inv_mul] at hh
  rw [groundEnergy,sub_mul,fullClosedForm,real_inner_self_eq_norm_sq]
  exact sub_le_sub_right hh _

theorem fullShiftResolvent_max_eigen (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    ∃ x : WaveHilbert N (n+1), ‖x‖ = 1 ∧
      fullShiftResolvent M κ J hκ x = ‖fullShiftResolvent M κ J hκ‖ • x :=
  compact_positive_max_eigen _ (fullShiftResolvent_compact M κ J hκ)
    (formResolvent_symmetric _ _ _ _) (formResolvent_nonneg _ _ _ _)
    (fullShiftResolvent_ne_zero M κ J hκ)

theorem fullClosedForm_minimizer (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    ∃ x : closedGraph N (n+1), ‖graphInclusion x‖ = 1 ∧
      fullClosedForm M κ J x x = groundEnergy M κ J hκ := by
  obtain ⟨v,hv,hRv⟩ := fullShiftResolvent_max_eigen M κ J hκ
  let ell := ‖fullShiftResolvent M κ J hκ‖
  have hell : 0 < ell := norm_pos_iff.mpr (fullShiftResolvent_ne_zero M κ J hκ)
  let x := ell⁻¹ • weakSolve graphInclusion (potentialInclusion M J) κ hκ v
  have hix : graphInclusion x = v := by
    change graphInclusion (ell⁻¹ • weakSolve graphInclusion (potentialInclusion M J) κ hκ v) = v
    rw [map_smul]
    change ell⁻¹ • fullShiftResolvent M κ J hκ v = v
    rw [hRv,smul_smul,inv_mul_cancel₀ hell.ne',one_smul]
  refine ⟨x,hix ▸ hv,?_⟩
  rw [fullClosedForm, hix,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  have he : shiftedBilin (potentialInclusion M J) κ x x = ell⁻¹ := by
    change shiftedBilin (potentialInclusion M J) κ
      (ell⁻¹ • weakSolve graphInclusion (potentialInclusion M J) κ hκ v) x = _
    have hm := map_smul (shiftedBilin (potentialInclusion M J) κ) ell⁻¹ (weakSolve graphInclusion (potentialInclusion M J) κ hκ v)
    rw [hm]
    change ell⁻¹ * shiftedBilin (potentialInclusion M J) κ (weakSolve graphInclusion (potentialInclusion M J) κ hκ v) x = _
    rw [weakSolve_spec,hix,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  rw [he]
  rfl

omit [Fact (2 ≤ N)] in
theorem coreInclusion_dense : DenseRange (coreInclusion (N := N) (n := n+1)) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z,hz,hdis⟩ := Metric.mem_closure_iff.mp x.property ε hε
  obtain ⟨f,rfl⟩ := hz
  exact ⟨coreInclusion f,⟨f,rfl⟩,hdis⟩

theorem fullBottom_closed_lower (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (x : closedGraph N (n+1)) :
    fullBottom M κ J * ‖graphInclusion x‖^2 ≤ fullClosedForm M κ J x x := by
  apply (coreInclusion_dense (N := N) (n := n)).induction_on
    (p := fun y => fullBottom M κ J * ‖graphInclusion y‖^2 ≤ fullClosedForm M κ J y y) x
  · exact isClosed_le (continuous_const.mul (graphInclusion.continuous.norm.pow 2))
      (((shiftedBilin (potentialInclusion M J) κ).continuous₂.comp (continuous_id.prodMk continuous_id)).sub
        (continuous_const.mul (graphInclusion.continuous.inner graphInclusion.continuous)))
  · intro f
    obtain ⟨g,rfl⟩ := fullToCore_surjective f
    rw [graphInclusion_core,waveLp_norm_sq,full_mass_core,fullClosedForm_core M κ J hJ]
    exact fullBottom_le_energy M κ J hκ hJ g

theorem groundEnergy_eq_fullBottom (M : LocalModel N n r k) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) :
    groundEnergy M κ J hκ = fullBottom M κ J := by
  apply le_antisymm
  · apply le_csInf (fullRayleigh_nonempty M κ J)
    rintro a ⟨f,hf,rfl⟩
    apply (le_div_iff₀ hf).mpr
    have h := fullClosedForm_ground_lower M κ J hκ (coreInclusion (fullToCore f))
    rw [graphInclusion_core,waveLp_norm_sq,full_mass_core,fullClosedForm_core M κ J hJ] at h
    exact h
  · obtain ⟨x,hx,he⟩ := fullClosedForm_minimizer M κ J hκ
    have h := fullBottom_closed_lower M κ J hκ.le hJ x
    rw [hx,one_pow,mul_one,he] at h
    exact h

theorem fullHamiltonian_ground_eigen (M : LocalModel N n r k) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ x : (fullHamiltonian M κ J hκ).domain, ‖x.val‖ = 1 ∧
      fullHamiltonian M κ J hκ x = fullBottom M κ J • x.val := by
  obtain ⟨v,hv,hRv⟩ := fullShiftResolvent_max_eigen M κ J hκ
  let ell := ‖fullShiftResolvent M κ J hκ‖
  have hell : 0 < ell := norm_pos_iff.mpr (fullShiftResolvent_ne_zero M κ J hκ)
  let z := ell⁻¹ • v
  have hz : fullShiftResolvent M κ J hκ z = v := by
    change fullShiftResolvent M κ J hκ (ell⁻¹ • v) = v
    rw [map_smul,hRv,smul_smul,inv_mul_cancel₀ hell.ne',one_smul]
  refine ⟨Harg M κ J hκ z,?_ ,?_⟩
  · change ‖fullShiftResolvent M κ J hκ z‖ = 1
    rw [hz,hv]
  · change inverseShift (fullShiftResolvent M κ J hκ) (fullShiftResolvent_inj M κ J hκ) κ
      (inverseShift_arg _ _ _ z) = fullBottom M κ J • fullShiftResolvent M κ J hκ z
    rw [inverseShift_apply,hz,← groundEnergy_eq_fullBottom M κ J hκ hJ]
    change ell⁻¹ • v-κ • v = (ell⁻¹-κ) • v
    rw [sub_smul]

end SUNRigidity
end YMMassGap
