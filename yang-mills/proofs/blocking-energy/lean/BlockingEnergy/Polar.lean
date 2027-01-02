module

public import BlockingEnergy.Projection
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology
open YMMassGap.SUNRigidity

namespace BlockingEnergy
variable {N : ℕ}

abbrev UN (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

lemma unitary_compact (N : ℕ) : IsCompact {A : Mat N | A ∈ Matrix.unitaryGroup (Fin N) ℂ} := by
  have b : {A : Mat N | A ∈ Matrix.unitaryGroup (Fin N) ℂ} ⊆ Metric.closedBall 0 (√N) := by
    intro A hA
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [frobenius_trace, show A * Aᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hA, Matrix.trace_one]
    simp
  have c : IsClosed {A : Mat N | A ∈ Matrix.unitaryGroup (Fin N) ℂ} := by
    have e : {A : Mat N | A ∈ Matrix.unitaryGroup (Fin N) ℂ} = {A : Mat N | A * star A = 1} :=
      Set.ext fun A => Matrix.mem_unitaryGroup_iff
    rw [e]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  exact (isCompact_closedBall _ _).of_isClosed_subset c b

lemma exists_polar (A : Mat N) : ∃ Q : UN N, ∀ V : UN N, ‖Q.val - A‖ ≤ ‖V.val - A‖ := by
  have c : Continuous fun B : Mat N => ‖B - A‖ := (continuous_id.sub continuous_const).norm
  obtain ⟨Q, hQ, h⟩ := (unitary_compact N).exists_isMinOn
    ⟨1, one_mem (Matrix.unitaryGroup (Fin N) ℂ)⟩ c.continuousOn
  exact ⟨⟨Q, hQ⟩, fun V => h V.property⟩

noncomputable def phase (N : ℕ) (w : ℂ) : ℂ := Complex.exp (-Complex.log w / N)

lemma phase_norm {w : ℂ} (h : ‖w‖ = 1) : ‖phase N w‖ = 1 := by
  rw [phase, Complex.norm_exp, Complex.div_natCast_re, Complex.neg_re, Complex.log_re, h, Real.log_one]
  simp

lemma phase_pow {w : ℂ} (h : w ≠ 0) (hN : N ≠ 0) : phase N w ^ N * w = 1 := by
  have h' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [phase, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ h', Complex.exp_neg, Complex.exp_log h,
    inv_mul_cancel₀ h]

lemma unitary_det_norm (Q : UN N) : ‖Q.val.det‖ = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.1 Q.property)
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have k : ‖Q.val.det‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 k

lemma corrected_mem (Q : UN N) : phase N Q.val.det • Q.val ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hd := unitary_det_norm Q
  have hp := phase_norm (N := N) hd
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      show Q.val * Q.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 Q.property, smul_smul,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
    simp
  · rw [Matrix.det_smul, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp
    · exact phase_pow (by intro z; rw [z] at hd; simp at hd) h.ne'

lemma det_differentiable (N : ℕ) : Differentiable ℝ fun A : Mat N => A.det := by
  have e : ∀ i j, ContDiff ℝ 1 fun A : Mat N => A i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j : Mat N →ₗ[ℝ] ℂ)).contDiff
  have d : ContDiff ℝ 1 fun A : Mat N => A.det := by
    simp only [Matrix.det_apply]
    exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => e (σ i) i).const_smul _
  exact d.differentiable (by norm_num)

lemma phase_close (N : ℕ) : ∃ r > 0, ∃ C ≥ 0, ∀ B : Mat N, ‖B - 1‖ ≤ r →
    ‖phase N B.det - 1‖ ≤ C * ‖B - 1‖ := by
  have a : DifferentiableAt ℂ (phase N) 1 := by
    unfold phase
    exact ((differentiableAt_id.clog (by simp)).neg.div_const _).cexp
  have b : DifferentiableAt ℝ (fun A : Mat N => phase N A.det) 1 := by
    have c : DifferentiableAt ℝ (phase N) ((1 : Mat N).det) := by
      rw [Matrix.det_one]; exact a.restrictScalars ℝ
    exact c.comp (1 : Mat N) (det_differentiable N 1)
  obtain ⟨C, hC, h⟩ := b.isBigO_sub.exists_nonneg
  obtain ⟨r, hr, k⟩ := Metric.eventually_nhds_iff_ball.1 h.bound
  refine ⟨r / 2, by positivity, C, hC, fun B hB => ?_⟩
  have m := k B (by rw [mem_ball_iff_norm]; linarith)
  have e : phase N (1 : Mat N).det = 1 := by simp [phase]
  rwa [e] at m

theorem polar_accurate (N : ℕ) : ∃ r > 0, ∃ κ ≥ 0, ∀ (A : Mat N) (W : SUN N), ‖W.val - A‖ ≤ r →
    ‖phase N (exists_polar A).choose.val.det • (exists_polar A).choose.val - A‖ ≤ κ * ‖W.val - A‖ := by
  obtain ⟨r, hr, C, hC, h⟩ := phase_close N
  refine ⟨r / 2, by positivity, 1 + 2 * C * √N, by positivity, fun A W hW => ?_⟩
  set Q := (exists_polar A).choose
  have q : ‖Q.val - A‖ ≤ ‖W.val - A‖ :=
    (exists_polar A).choose_spec ⟨W.val, Matrix.specialUnitaryGroup_le_unitaryGroup W.property⟩
  have d : ‖(W⁻¹).val * Q.val - 1‖ ≤ 2 * ‖W.val - A‖ := by
    have e : (W⁻¹).val * Q.val - 1 = (W⁻¹).val * (Q.val - W.val) := by
      rw [Matrix.mul_sub]
      congr 1
      exact (congrArg Subtype.val (inv_mul_cancel W)).symm
    rw [e, norm_unitary_left]
    have := norm_sub_le_norm_sub_add_norm_sub Q.val A W.val
    rw [norm_sub_rev A] at this
    linarith
  have f := h _ (d.trans (by linarith))
  rw [Matrix.det_mul, determinant_eq, one_mul] at f
  have g : ‖Q.val‖ = √N := by
    rw [← Real.sqrt_sq (norm_nonneg Q.val), frobenius_trace,
      show Q.val * Q.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 Q.property, Matrix.trace_one]
    simp
  have e : phase N Q.val.det • Q.val - A = (phase N Q.val.det - 1) • Q.val + (Q.val - A) := by
    rw [sub_smul, one_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, g]
  have k : ‖phase N Q.val.det - 1‖ * √N ≤ C * (2 * ‖W.val - A‖) * √N :=
    mul_le_mul_of_nonneg_right (f.trans (mul_le_mul_of_nonneg_left d hC)) (Real.sqrt_nonneg _)
  linarith

noncomputable def polar (N : ℕ) : Retraction N where
  map A := ⟨phase N (exists_polar A).choose.val.det • (exists_polar A).choose.val, corrected_mem _⟩
  radius := (polar_accurate N).choose
  factor := (polar_accurate N).choose_spec.2.choose
  radius_pos := (polar_accurate N).choose_spec.1
  factor_nonneg := (polar_accurate N).choose_spec.2.choose_spec.1
  accurate := (polar_accurate N).choose_spec.2.choose_spec.2

end BlockingEnergy
