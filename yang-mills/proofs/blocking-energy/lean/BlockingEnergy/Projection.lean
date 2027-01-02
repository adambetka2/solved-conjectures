module

public import BlockingEnergy.Step
public import MassGap.QuantumRigidity.SUNLie
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology
open YMMassGap.SUNRigidity NormedSpace

namespace BlockingEnergy
variable {N : ℕ}

lemma frobenius_sq (A : Mat N) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have h : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by positivity
  have e : ‖A‖ = √(∑ i, ∑ j, ‖A i j‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    norm_num
  rw [e, Real.sq_sqrt h]

lemma parallelogram (x y : Mat N) :
    ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  simp only [← sq, frobenius_sq, Matrix.add_apply, Matrix.sub_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := parallelogram_law_with_norm ℝ (x i j) (y i j)
  linarith

@[instance_reducible]
noncomputable def matrixInner (N : ℕ) : InnerProductSpace ℝ (Mat N) :=
  InnerProductSpace.ofNorm ℝ parallelogram

attribute [local instance] matrixInner

lemma frobenius_trace (A : Mat N) : ‖A‖ ^ 2 = (A * Aᴴ).trace.re := by
  rw [frobenius_sq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma norm_unitary_left (U : SUN N) (A : Mat N) : ‖U.val * A‖ = ‖A‖ := by
  have k : ‖U.val * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_trace, frobenius_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property.1, Matrix.mul_one]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 k

lemma norm_unitary_right (U : SUN N) (A : Mat N) : ‖A * U.val‖ = ‖A‖ := by
  have k : ‖A * U.val‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_trace, frobenius_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.val, unitary_eq, Matrix.one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 k

noncomputable def standard (N : ℕ) : Rep (SUN N) (Mat N) where
  hom := (Matrix.specialUnitaryGroup (Fin N) ℂ).subtype
  left := norm_unitary_left
  right := fun U A => norm_unitary_right U A

lemma chord_trace (U : SUN N) : ‖U.val - 1‖ ^ 2 = 2 * (N - U.val.trace.re) := by
  rw [frobenius_trace, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
    Matrix.mul_sub, unitary_eq, Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_one, Matrix.trace_conjTranspose]
  simp
  ring

theorem exp_second_order (N : ℕ) : ∃ r > 0, ∃ C ≥ 0, ∀ X : Mat N, ‖X‖ ≤ r →
    ‖exp X - 1 - X‖ ≤ C * ‖X‖ ^ 2 := by
  have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := Mat N)).isBigO_sub_partialSum_pow 2
  obtain ⟨C, hC, h⟩ := h.exists_nonneg
  obtain ⟨r, hr, k⟩ := Metric.eventually_nhds_iff_ball.1 h.bound
  refine ⟨r / 2, by positivity, C, hC, fun X hX => ?_⟩
  have a := k X (by rw [mem_ball_zero_iff]; linarith)
  rw [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
    expSeries_apply_eq, expSeries_apply_eq] at a
  have e : ∀ Y : Mat N, Y - (((Nat.factorial 0 : ℝ)⁻¹) • X ^ 0 + ((Nat.factorial 1 : ℝ)⁻¹) • X ^ 1) =
      Y - 1 - X := fun Y => by simp [sub_sub]
  rw [e, norm_pow, norm_norm] at a
  exact a

theorem small_log (N : ℕ) : ∃ r > 0, ∀ h : SUN N, ‖h.val - 1‖ ≤ r →
    ∃ X ∈ sunLieAlgebra N, exp X = h.val ∧ ‖X‖ ≤ 2 * ‖h.val - 1‖ := by
  have d : HasStrictFDerivAt (exp : Mat N → Mat N)
      ((ContinuousLinearEquiv.refl ℝ (Mat N) : Mat N ≃L[ℝ] Mat N) : Mat N →L[ℝ] Mat N) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
  let g := d.localInverse exp _ 0
  have e₁ : ∀ᶠ y in 𝓝 (1 : Mat N), exp (g y) = y := by
    have := d.eventually_right_inverse
    rwa [exp_zero] at this
  have e₂ : ∀ᶠ x in 𝓝 (0 : Mat N), g (exp x) = x := d.eventually_left_inverse
  have e₃ : g 1 = 0 := by
    have := d.localInverse_apply_image
    rwa [exp_zero] at this
  have e₄ : ∀ᶠ y in 𝓝 (1 : Mat N), ‖g y‖ ≤ 2 * ‖y - 1‖ := by
    have l := d.to_localInverse.hasFDerivAt
    rw [exp_zero] at l
    have b := l.isLittleO.def (c := 1) one_pos
    filter_upwards [b] with y hy
    have hy' : ‖g y - g 1 - (y - 1)‖ ≤ 1 * ‖y - 1‖ := hy
    rw [e₃, sub_zero] at hy'
    have := norm_add_le (g y - (y - 1)) (y - 1)
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨a, ha, h₁⟩ := Metric.eventually_nhds_iff_ball.1 (e₁.and e₄)
  obtain ⟨b, hb, h₂⟩ := Metric.eventually_nhds_iff_ball.1 e₂
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨min (a / 2) (min (b / 4) (1 / (2 * (N + 1)))), by positivity, fun h hh => ?_⟩
  have k₁ := hh.trans (min_le_left _ _)
  have k₂ := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k₃ := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m₁, m₂⟩ := h₁ h.val (by rw [mem_ball_iff_norm]; linarith)
  have s : ‖g h.val‖ < b := by linarith
  have skew : (g h.val)ᴴ = -g h.val := by
    have u : exp (g h.val)ᴴ = exp (-g h.val) := by
      have hh' : h.valᴴ * h.val = 1 := Matrix.mem_unitaryGroup_iff'.mp h.property.1
      rw [Matrix.exp_conjTranspose, Matrix.exp_neg, m₁]
      exact (Matrix.inv_eq_left_inv hh').symm
    have v := congrArg g u
    rwa [h₂ _ (by rw [mem_ball_zero_iff, Matrix.frobenius_norm_conjTranspose]; exact s),
      h₂ _ (by rw [mem_ball_zero_iff, norm_neg]; exact s)] at v
  refine ⟨g h.val, ⟨skew, ?_⟩, m₁, m₂⟩
  have det := det_exp_skew _ skew
  rw [m₁, determinant_eq] at det
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 det.symm
  have t : ‖(g h.val).trace‖ ≤ N * ‖g h.val‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      Matrix.norm_apply_le_frobenius_norm (g h.val) i i).trans (by simp))
  have t₂ : ‖(g h.val).trace‖ < 2 := by
    have : ‖g h.val‖ ≤ 1 / (N + 1) := by
      refine m₂.trans ((mul_le_mul_of_nonneg_left k₃ (by norm_num)).trans (le_of_eq ?_))
      field_simp
    have w : (N : ℝ) * ‖g h.val‖ ≤ N * (1 / (N + 1)) := mul_le_mul_of_nonneg_left this hN
    have z : (N : ℝ) * (1 / (N + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  rw [hn, norm_mul, Complex.norm_intCast] at t₂
  have p : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [p] at t₂
  have q : n = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_gt_three]
  rw [hn, q]
  simp

theorem mean_close (N : ℕ) : ∃ r > 0, ∃ K ≥ 0, ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (H : ι → SUN N), ∀ s ≤ r, (∀ i j, ‖(H i).val - (H j).val‖ ≤ s) →
      ∃ W : SUN N, ‖W.val - avg fun i => (H i).val‖ ≤ K * s ^ 2 := by
  obtain ⟨a, ha, h₁⟩ := small_log N
  obtain ⟨b, hb, C, hC, h₂⟩ := exp_second_order N
  refine ⟨min a (b / 2), by positivity, 8 * C, by positivity, ?_⟩
  intro ι _ _ H s hs h
  obtain ⟨o⟩ := ‹Nonempty ι›
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans (h o o)
  have k : ∀ i, ‖((H o)⁻¹ * H i).val - 1‖ ≤ s := fun i => by
    have e : ((H o)⁻¹ * H i).val - 1 = ((H o)⁻¹).val * ((H i).val - (H o).val) := by
      rw [Matrix.mul_sub]
      congr 1
      exact (congrArg Subtype.val (inv_mul_cancel (H o))).symm
    rw [e, norm_unitary_left]
    exact h i o
  choose X hX hXe hXn using fun i => h₁ _ ((k i).trans (hs.trans (min_le_left _ _)))
  have hXs : ∀ i, ‖X i‖ ≤ 2 * s := fun i => (hXn i).trans (by linarith [k i])
  have hY : avg X ∈ sunLieAlgebra N :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => hX i)
  have hYs : ‖avg X‖ ≤ 2 * s := avg_norm hXs
  have hsb : 2 * s ≤ b := by linarith [hs.trans (min_le_right a (b / 2))]
  refine ⟨H o * ⟨exp (avg X), exp_mem_sun ⟨avg X, hY⟩⟩, ?_⟩
  have e : (H o * ⟨exp (avg X), exp_mem_sun ⟨avg X, hY⟩⟩ : SUN N).val - avg (fun i => (H i).val) =
      (H o).val * ((exp (avg X) - 1 - avg X) - avg fun i => exp (X i) - 1 - X i) := by
    have f : (fun i => (H i).val) = fun i => (H o).val * exp (X i) := funext fun i => by
      rw [hXe]
      exact congrArg Subtype.val (mul_inv_cancel_left (H o) (H i)).symm
    rw [f, avg_left, avg_sub, avg_sub, avg_const]
    change (H o).val * exp (avg X) - _ = _
    rw [← Matrix.mul_sub]
    congr 1
    abel
  rw [e, norm_unitary_left]
  have q : ∀ Z : Mat N, ‖Z‖ ≤ 2 * s → ‖exp Z - 1 - Z‖ ≤ 4 * C * s ^ 2 := fun Z hZ => by
    refine (h₂ Z (hZ.trans hsb)).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg Z) hZ 2
    calc C * ‖Z‖ ^ 2 ≤ C * (2 * s) ^ 2 := mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring
  refine (norm_sub_le _ _).trans ?_
  have := avg_norm fun i => q (X i) (hXs i)
  linarith [q _ hYs]

structure Retraction (N : ℕ) where
  map : Mat N → SUN N
  radius : ℝ
  factor : ℝ
  radius_pos : 0 < radius
  factor_nonneg : 0 ≤ factor
  accurate : ∀ (A : Mat N) (W : SUN N), ‖W.val - A‖ ≤ radius → ‖(map A).val - A‖ ≤ factor * ‖W.val - A‖

lemma exists_nearest (A : Mat N) : ∃ V : SUN N, ∀ W : SUN N, ‖V.val - A‖ ≤ ‖W.val - A‖ := by
  have c : Continuous fun V : SUN N => ‖V.val - A‖ := by
    have d : Continuous fun V : SUN N => √(∑ i, ∑ j, ‖V.val i j - A i j‖ ^ 2) := by
      refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => ((Continuous.norm ?_).pow 2))
      have v : Continuous fun V : SUN N => V.val := continuous_subtypeVal
      have w : Continuous fun B : Mat N => B i j := continuous_apply_apply i j
      exact (w.comp v).sub continuous_const
    refine d.congr fun V => ?_
    rw [← Real.sqrt_sq (norm_nonneg (V.val - A)), frobenius_sq]
    rfl
  obtain ⟨V, -, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty c.continuousOn
  exact ⟨V, fun W => h (Set.mem_univ W)⟩

noncomputable def nearest (N : ℕ) : Retraction N where
  map A := (exists_nearest A).choose
  radius := 1
  factor := 1
  radius_pos := one_pos
  factor_nonneg := zero_le_one
  accurate A W _ := by rw [one_mul]; exact (exists_nearest A).choose_spec W

variable {ι : Type} [Fintype ι] {M ℓ : ℕ}

noncomputable def block (C : Contours ι M ℓ) (P : Retraction N) (U : Config (SUN N)) :
    Config (SUN N) := fun x μ =>
  P.map ((Fintype.card ι : ℝ)⁻¹ • ∑ i, (contour C U i x μ).val)

theorem block_accurate [Nonempty ι] (P : Retraction N) : ∃ r > 0, ∃ K ≥ 0,
    ∀ (C : Contours ι M ℓ) (U : Config (SUN N)), Blocks C (standard N) r K U (block C P U) := by
  obtain ⟨r, hr, K, hK, h⟩ := mean_close N
  have hp := P.radius_pos
  have hf := P.factor_nonneg
  refine ⟨min r (min 1 (P.radius / (K + 1))), by positivity, P.factor * K, by positivity,
    fun C U x μ s hs k => ?_⟩
  obtain ⟨W, hW⟩ := h (fun i => contour C U i x μ) s (hs.trans (min_le_left _ _)) k
  obtain ⟨o⟩ := ‹Nonempty ι›
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans (k o o)
  have h₁ : s ≤ 1 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : s * (K + 1) ≤ P.radius :=
    (le_div_iff₀ (by positivity)).1 (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h₃ : K * s ^ 2 ≤ P.radius := by nlinarith [mul_nonneg hK hs₀, mul_nonneg (mul_nonneg hK hs₀) (sub_nonneg.2 h₁)]
  calc _ ≤ P.factor * ‖W.val - avg fun i => (contour C U i x μ).val‖ := P.accurate _ W (hW.trans h₃)
    _ ≤ P.factor * (K * s ^ 2) := mul_le_mul_of_nonneg_left hW hf
    _ = _ := by ring

end BlockingEnergy
