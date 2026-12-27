module

public import MassGap.QuantumRigidity.SUNHamiltonianForm
public import MassGap.QuantumRigidity.SUNCap
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius ENNReal
open MeasureTheory Set Matrix
open YMMassGap.QuantumRigidity.SUNHamiltonianForm (Axis axisPath normTrace_abs)

namespace YMMassGap
namespace SUNRigidity

variable {N : ℕ} [Fact (2 ≤ N)]

/-- Frobenius distance to the true identity is exactly the normalized
fundamental-trace deficit. -/
theorem identity_deficit (u : SUN N) :
    ‖u.val - 1‖ ^ 2 = 2*(N:ℝ)*(1 - normTrace u) := by
  rw [← real_inner_self_eq_norm_sq]
  change ((u.val - 1)ᴴ * (u.val - 1)).trace.re = _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub,
    show u.valᴴ * u.val = 1 from Matrix.mem_unitaryGroup_iff'.mp u.property.1,
    mul_one, one_mul, one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_conjTranspose, Complex.star_def, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    Complex.conj_re]
  simp only [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have hn : (N : ℝ) ≠ 0 := by
    have h : 2 ≤ N := Fact.out
    exact_mod_cast (by omega : N ≠ 0)
  unfold normTrace
  field_simp
  ring

def traceRealCLM (N : ℕ) : Mat N →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap (n := Fin N) (R := ℂ) (α := ℝ)).toContinuousLinearMap)

theorem traceRealCLM_apply (A : Mat N) : traceRealCLM N A = A.trace.re := rfl

theorem normTrace_hasDeriv (X : sunLieAlgebra N) (u : SUN N) :
    HasDerivAt (fun t : ℝ => normTrace (lieFlow X t * u))
      ((X.val*u.val).trace.re / (N:ℝ)) 0 := by
  have hh := (lieFlow_deriv_zero X).mul_const u.val
  have h := (traceRealCLM N).hasFDerivAt.comp_hasDerivAt (0:ℝ) hh
  exact h.div_const _

def deficit (u : SUN N) : ℝ := 1 - normTrace u

theorem deficit_nonneg (u : SUN N) : 0 ≤ deficit u := by
  unfold deficit
  linarith [(abs_le.mp (normTrace_abs u)).2]

def cutoffSq (x : ℝ) : ℝ := (max x 0)^2

theorem cutoffSq_cont : Continuous cutoffSq := (continuous_id.max continuous_const).pow 2

theorem cutoffSq_deriv (x : ℝ) :
    HasDerivAt cutoffSq (2*max x 0) x := by
  have hne (y : ℝ) (hy : y ≠ 0) : HasDerivAt cutoffSq (2*max y 0) y := by
    rcases lt_or_gt_of_ne hy with h | h
    · rw [max_eq_right h.le, mul_zero]
      apply (hasDerivAt_const y 0).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with z hz
      simp [cutoffSq, max_eq_right (le_of_lt hz)]
    · rw [max_eq_left h.le]
      have hd : HasDerivAt (fun z : ℝ => z^2) (2*y) y := by
        convert (hasDerivAt_id y).pow 2 using 1
        · rfl
        · simp [mul_comm]
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with z hz
      change 0 < z at hz
      simp [cutoffSq, max_eq_left hz.le]
  by_cases hx : x = 0
  · subst x
    exact hasDerivAt_of_hasDerivAt_of_ne hne cutoffSq_cont.continuousAt
      (continuous_const.mul (continuous_id.max continuous_const)).continuousAt
  · exact hne x hx

/-- Smooth polynomial cap packet before normalization, on the genuine group. -/
def capPacket (R : ℝ) (u : SUN N) : ℝ :=
  cutoffSq (1 - 2*(N:ℝ)*deficit u/R^2)

/-- The witnessed derivative along a genuine orthonormal Lie direction. -/
def capPacketGrad (R : ℝ) (X : sunLieAlgebra N) (u : SUN N) : ℝ :=
  (2 * max (1 - 2*(N:ℝ)*deficit u/R^2) 0) *
    (2*(X.val*u.val).trace.re/R^2)

theorem capPacket_cont (R : ℝ) : Continuous (capPacket (N := N) R) := by
  unfold capPacket deficit
  exact cutoffSq_cont.comp (continuous_const.sub
    ((continuous_const.mul (continuous_const.sub continuous_normTrace)).div_const _))

theorem capPacket_hasDeriv (R : ℝ) (X : sunLieAlgebra N) (u : SUN N)
    (hR : 0 < R) : HasDerivAt (fun t : ℝ => capPacket R (lieFlow X t*u))
      (capPacketGrad R X u) 0 := by
  have hh := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (normTrace_hasDeriv X u)
  have hh' := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
    ((hh.const_mul (2*(N:ℝ))).div_const (R^2))
  have hn : (N:ℝ) ≠ 0 := by
    have h : 2 ≤ N := Fact.out
    exact_mod_cast (by omega : N ≠ 0)
  have hRne : R ≠ 0 := ne_of_gt hR
  have hh'' : HasDerivAt (fun t : ℝ => 1 - 2*(N:ℝ)*deficit (lieFlow X t*u)/R^2)
      (2*(X.val*u.val).trace.re/R^2) 0 := by
    convert hh' using 1
    · rfl
    · field_simp
      ring
  have hd := (cutoffSq_deriv ((fun t : ℝ => 1 - 2*(N:ℝ)*deficit (lieFlow X t*u)/R^2) 0)).comp 0 hh''
  convert hd using 1
  · rfl
  · simp only [lieFlow_zero, one_mul, capPacketGrad]

theorem capPacket_zero_outside {R : ℝ} (hR : 0 < R) (u : SUN N)
    (hu : u ∉ matrixCap N R) : capPacket R u = 0 := by
  have h : R ≤ ‖u.val-1‖ := le_of_not_gt hu
  have hs : R^2 ≤ ‖u.val-1‖^2 := by nlinarith
  rw [identity_deficit] at hs
  unfold capPacket cutoffSq deficit
  rw [max_eq_right, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hR2 : 0 < R^2 := by positivity
  exact sub_nonpos.mpr ((le_div_iff₀ hR2).mpr (by nlinarith))

theorem capPacketGrad_zero_outside {R : ℝ} (hR : 0 < R) (X : sunLieAlgebra N) (u : SUN N)
    (hu : u ∉ matrixCap N R) : capPacketGrad R X u = 0 := by
  have h : R ≤ ‖u.val-1‖ := le_of_not_gt hu
  have hs : R^2 ≤ ‖u.val-1‖^2 := by nlinarith
  rw [identity_deficit] at hs
  unfold capPacketGrad deficit
  rw [max_eq_right, mul_zero, zero_mul]
  have hR2 : 0 < R^2 := by positivity
  exact sub_nonpos.mpr ((le_div_iff₀ hR2).mpr (by nlinarith))

theorem capPacketGrad_cont (R : ℝ) (X : sunLieAlgebra N) :
    Continuous (capPacketGrad R X) := by
  unfold capPacketGrad deficit
  have ht : Continuous (fun u : SUN N => (X.val * u.val).trace.re) :=
    (traceRealCLM N).continuous.comp (continuous_const.matrix_mul continuous_subtypeVal)
  exact (continuous_const.mul
    ((continuous_const.sub ((continuous_const.mul
      (continuous_const.sub continuous_normTrace)).div_const _)).max continuous_const)).mul
    ((continuous_const.mul ht).div_const _)

theorem trace_direction_bound (X : sunLieAlgebra N) (u : SUN N) :
    |(X.val*u.val).trace.re| ≤ ‖X.val‖ * ‖u.val-1‖ := by
  have htrace : (X.val*u.val).trace = (X.val*(u.val-1)).trace := by
    rw [mul_sub, mul_one, Matrix.trace_sub, lie_trace, sub_zero]
  rw [htrace]
  exact (Complex.abs_re_le_norm _).trans (Matrix.norm_trace_mul_le_frobenius_norm _ _)

theorem axis_norm_one (i : Axis N) : ‖(sunLieBasis N i).val‖ = 1 :=
  (sunLieBasis N).orthonormal.norm_eq_one i

theorem capPacket_axis_bound {R : ℝ} (hR : 0 < R) (i : Axis N) (u : SUN N)
    (hu : u ∈ matrixCap N R) : |capPacketGrad R (sunLieBasis N i) u| ≤ 4/R := by
  have hdist : ‖u.val-1‖ < R := hu
  have ht := trace_direction_bound (sunLieBasis N i) u
  rw [axis_norm_one, one_mul] at ht
  have hmax : max (1 - 2*(N:ℝ)*deficit u/R^2) 0 ≤ 1 := by
    apply max_le
    · have h : 0 ≤ 2*(N:ℝ)*deficit u/R^2 :=
        div_nonneg (mul_nonneg (by positivity) (deficit_nonneg u)) (sq_nonneg _)
      linarith
    · norm_num
  have hR2 : 0 < R^2 := by positivity
  unfold capPacketGrad
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (le_max_right _ _), abs_div, abs_of_pos hR2, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * 1 * (2 * R / R^2) := by gcongr; exact ht.trans hdist.le
    _ = _ := by field_simp; ring

theorem capPacket_inside_lower {R : ℝ} (hR : 0 < R) (u : SUN N)
    (hu : u ∈ matrixCap N (R/2)) : (1:ℝ)/4 ≤ capPacket R u ^ 2 := by
  have hd : ‖u.val-1‖ < R/2 := hu
  have hs : ‖u.val-1‖ ^ 2 ≤ R^2 / 4 := by
    nlinarith [norm_nonneg (u.val-1)]
  rw [identity_deficit] at hs
  have hR2 : 0 < R^2 := by positivity
  have harg : 3/4 ≤ 1 - 2*(N:ℝ)*deficit u/R^2 := by
    unfold deficit
    have hh : 2*(N:ℝ)*(1 - normTrace u)/R^2 ≤ 1/4 :=
      (div_le_iff₀ hR2).mpr (by nlinarith)
    linarith
  have hm : 3/4 ≤ max (1 - 2*(N:ℝ)*deficit u/R^2) 0 := harg.trans (le_max_left _ _)
  unfold capPacket cutoffSq
  calc
    (1:ℝ)/4 ≤ ((3/4:ℝ)^2)^2 := by norm_num
    _ ≤ _ := by gcongr

def capMass (R : ℝ) : ℝ := ∫ u : SUN N, capPacket R u^2 ∂(sunHaar N)

def capK (R : ℝ) : ℝ := ∫ u : SUN N, ∑ i : Axis N,
    capPacketGrad R (sunLieBasis N i) u ^ 2 ∂(sunHaar N)

private theorem cInt {f : SUN N → ℝ} (h : Continuous f) : Integrable f (sunHaar N) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem capMass_lower {R : ℝ} (hR : 0 < R) :
    (sunHaar N).real (matrixCap N (R/2)) / 4 ≤ capMass (N := N) R := by
  let S := matrixCap N (R/2)
  have hmeas : MeasurableSet S := (matrixCap_open _).measurableSet
  have h := integral_mono ((integrable_const (1/4:ℝ)).indicator hmeas)
    (cInt ((capPacket_cont R).pow 2)) (fun u => by
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu]
        exact capPacket_inside_lower hR u hu
      · rw [Set.indicator_of_notMem hu]
        exact sq_nonneg _)
  rw [integral_indicator_const _ hmeas, smul_eq_mul] at h
  unfold capMass
  simpa only [S, Pi.pow_apply, div_eq_mul_inv, one_div, one_mul] using h

theorem capMass_pos {R : ℝ} (hR : 0 < R) : 0 < capMass (N := N) R := by
  have hp := matrixCap_pos (N := N) (show 0 < R/2 by positivity)
  have hr : 0 < (sunHaar N).real (matrixCap N (R/2)) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  linarith [capMass_lower (N := N) hR]

theorem capK_upper {R : ℝ} (hR : 0 < R) :
    capK (N := N) R ≤ (Module.finrank ℝ (sunLieAlgebra N) : ℝ) * (4/R)^2 *
      (sunHaar N).real (matrixCap N R) := by
  let S := matrixCap N R
  let C : ℝ := (Module.finrank ℝ (sunLieAlgebra N) : ℝ) * (4/R)^2
  have hmeas : MeasurableSet S := (matrixCap_open _).measurableSet
  have h := integral_mono (cInt (continuous_finsetSum _ fun i _ =>
    (capPacketGrad_cont R (sunLieBasis N i)).pow 2))
    ((integrable_const C).indicator hmeas) (fun u => by
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu]
        calc
          _ ≤ ∑ _ : Axis N, (4/R)^2 := Finset.sum_le_sum fun i _ => by
            have hi := capPacket_axis_bound hR i u hu
            have hp : 0 ≤ 4/R := by positivity
            change capPacketGrad R (sunLieBasis N i) u ^ 2 ≤ _
            apply sq_le_sq.mpr
            rwa [abs_of_nonneg hp]
          _ = C := by simp [C, Axis]
      · rw [Set.indicator_of_notMem hu]
        have hh (i : Axis N) : capPacketGrad R (sunLieBasis N i) u = 0 :=
          capPacketGrad_zero_outside hR _ _ hu
        simp [hh])
  rw [integral_indicator_const _ hmeas, smul_eq_mul] at h
  unfold capK
  simpa only [C, S, Pi.pow_apply, mul_comm] using h

/-- Volume-independent analytic local kinetic cost. Constant depends only on
the actual group, not on the number of links or the coupling. -/
theorem capK_over_mass_bound (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      capK (N := N) R ≤ C / R^2 * capMass (N := N) R := by
  obtain ⟨D,hD⟩ := matrixCap_doubling N
  let d : ℝ := Module.finrank ℝ (sunLieAlgebra N)
  refine ⟨64*(D:ℝ)*d, by positivity, ?_⟩
  intro R hR
  have hd := hD R hR
  have hreal : (sunHaar N).real (matrixCap N R) ≤
      (D:ℝ) * (sunHaar N).real (matrixCap N (R/2)) := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) hd
    simpa [measureReal_def, ENNReal.toReal_mul] using hh
  have hr : (sunHaar N).real (matrixCap N (R/2)) ≤ 4*capMass (N := N) R := by
    linarith [capMass_lower (N := N) hR]
  calc
    _ ≤ d*(4/R)^2*(sunHaar N).real (matrixCap N R) := capK_upper hR
    _ ≤ d*(4/R)^2*((D:ℝ)*(sunHaar N).real (matrixCap N (R/2))) := by gcongr
    _ ≤ d*(4/R)^2*((D:ℝ)*(4*capMass (N := N) R)) := by gcongr
    _ = _ := by ring

/-- Pairing U and U⁻¹ eliminates the first-order magnetic disturbance.
No conjugation-average identification of the packet is needed. -/
theorem paired_trace_bound (s u : SUN N) :
    |normTrace (s*u) + normTrace (s*u⁻¹) - 2*normTrace s| ≤ ‖u.val-1‖^2/(N:ℝ) := by
  have hn : (0:ℝ) < N := by
    have h : 2 ≤ N := Fact.out
    exact_mod_cast (by omega : 0 < N)
  let A : Mat N := u.val - 1
  have hmat : A*Aᴴ = 1 + 1 - u.val - u.valᴴ := by
    dsimp [A]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub,
      unitary_eq, mul_one, one_mul, one_mul]
    abel
  have htr : (s.val * (A*Aᴴ)).trace =
      s.val.trace + s.val.trace - (s.val*u.val).trace - (s.val*u.valᴴ).trace := by
    rw [hmat, mul_sub, mul_sub, mul_add, mul_one, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_add]
  have hrew : normTrace (s*u) + normTrace (s*u⁻¹) - 2*normTrace s =
      -(s.val * (A*Aᴴ)).trace.re/(N:ℝ) := by
    unfold normTrace
    change (s.val*u.val).trace.re / _ + (s.val*u.valᴴ).trace.re / _ -
      2*(s.val.trace.re / (N:ℝ)) = _
    rw [htr, Complex.sub_re, Complex.sub_re, Complex.add_re]
    ring
  have hcyc : (s.val*(A*Aᴴ)).trace = (Aᴴ*(s.val*A)).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm]
  rw [hrew, abs_div, abs_neg, abs_of_pos hn, hcyc]
  apply div_le_div_of_nonneg_right _ hn.le
  calc
    _ ≤ ‖(Aᴴ * (s.val*A)).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Aᴴ‖ * ‖s.val*A‖ := Matrix.norm_trace_mul_le_frobenius_norm _ _
    _ = ‖u.val-1‖^2 := by rw [Matrix.frobenius_norm_conjTranspose, left_unitary_norm]; ring

theorem capPacket_inv (R : ℝ) (u : SUN N) : capPacket R u⁻¹ = capPacket R u := by
  unfold capPacket deficit
  rw [YMMassGap.QuantumRigidity.SUNHamiltonianForm.normTrace_inv]

/-- The actual weighted staple mean cannot differ from its frozen value
by more than R²/(2N) times the packet mass. -/
theorem capPacket_trace_bound {R : ℝ} (hR : 0 < R) (s : SUN N) :
    |(∫ u : SUN N, capPacket R u^2 * normTrace (s*u) ∂sunHaar N) -
      capMass (N := N) R * normTrace s| ≤ R^2/(2*(N:ℝ))*capMass (N := N) R := by
  have hn : (0:ℝ) < N := by
    have h : 2 ≤ N := Fact.out
    exact_mod_cast (by omega : 0 < N)
  let f : SUN N → ℝ := fun u => capPacket R u^2 * normTrace (s*u)
  let g : SUN N → ℝ := fun u => capPacket R u^2 * normTrace (s*u⁻¹)
  let w : SUN N → ℝ := fun u => capPacket R u^2
  have hf : Integrable f (sunHaar N) :=
    cInt ((capPacket_cont R).pow 2 |>.mul (continuous_normTrace.comp (continuous_const.mul continuous_id)))
  have hg : Integrable g (sunHaar N) :=
    cInt ((capPacket_cont R).pow 2 |>.mul (continuous_normTrace.comp (continuous_const.mul continuous_inv)))
  have hw : Integrable w (sunHaar N) := cInt ((capPacket_cont R).pow 2)
  have heq : (∫ u, g u ∂sunHaar N) = ∫ u, f u ∂sunHaar N := by
    have hh := integral_inv_eq_self (μ := sunHaar N) f
    simpa [f,g,capPacket_inv] using hh
  have hpoint (u : SUN N) : |f u + g u - 2*normTrace s*w u| ≤
      (R^2/(N:ℝ))*w u := by
    by_cases hu : u ∈ matrixCap N R
    · have hdist : ‖u.val-1‖ < R := hu
      have hh := paired_trace_bound s u
      have hR2 : ‖u.val-1‖^2 ≤ R^2 := by nlinarith [norm_nonneg (u.val-1)]
      have hrewrite : f u + g u - 2*normTrace s*w u =
          w u * (normTrace (s*u)+normTrace (s*u⁻¹)-2*normTrace s) := by
        dsimp [f,g,w]
        ring
      rw [hrewrite, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ w u * (‖u.val-1‖^2/(N:ℝ)) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
        _ ≤ w u * (R^2/(N:ℝ)) := by gcongr
        _ = _ := mul_comm _ _
    · simp [f,g,w,capPacket_zero_outside hR u hu]
  have hI := integral_mono ((hf.add hg).sub (hw.const_mul _)).abs
    (hw.const_mul (R^2/(N:ℝ))) hpoint
  rw [integral_const_mul] at hI
  have hJ := abs_integral_le_integral_abs (μ := sunHaar N)
    (f := fun u => f u + g u - 2*normTrace s*w u)
  have hJ' := hJ.trans hI
  rw [integral_sub (f := fun u => f u + g u) (g := fun u => 2*normTrace s*w u) (hf.add hg) (hw.const_mul _), integral_add (f := f) (g := g) hf hg, integral_const_mul, heq] at hJ'
  change |(∫ u, f u ∂sunHaar N) + (∫ u, f u ∂sunHaar N) -
      2*normTrace s*capMass (N := N) R| ≤ R^2/(N:ℝ)*capMass (N := N) R at hJ'
  have he : (∫ u, f u ∂sunHaar N) + (∫ u, f u ∂sunHaar N) -
      2*normTrace s*capMass (N := N) R = 2*((∫ u, f u ∂sunHaar N) - capMass (N := N) R*normTrace s) := by ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hJ'
  change |(∫ u, f u ∂sunHaar N) - capMass (N := N) R*normTrace s| ≤ _
  rw [show R^2/(2*(N:ℝ))*capMass (N := N) R = (R^2/(N:ℝ)*capMass (N := N) R)/2 by ring]
  linarith


end SUNRigidity
end YMMassGap
