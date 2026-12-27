module

public import MassGap.QuantumRigidity.SUNPacket
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity

variable {N : ℕ}

theorem axisPath_zero (i : Axis N) : axisPath N i 0 = 1 := lieFlow_zero _
theorem axisPath_add (i : Axis N) (s t : ℝ) :
    axisPath N i (s+t) = axisPath N i s * axisPath N i t := lieFlow_add _ _ _

/-- Exact Haar integration by parts on the original continuous axis-derivative
domain, without replacing that domain by a smooth-manifold assumption. -/
theorem sunHaar_left_ibp (i : Axis N) {G G' : SUN N → ℝ}
    (hG : Continuous G) (hG' : Continuous G')
    (hderiv : ∀ u : SUN N, HasDerivAt (fun t : ℝ => G (axisPath N i t * u)) (G' u) 0) :
    ∫ u : SUN N, G' u ∂sunHaar N = 0 := by
  have hderiv_all : ∀ (u : SUN N) (t : ℝ),
      HasDerivAt (fun s : ℝ => G (axisPath N i s * u)) (G' (axisPath N i t * u)) t := by
    intro u t
    have hst : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hshift : HasDerivAt (fun s : ℝ => G (axisPath N i (s - t) * (axisPath N i t * u)))
        (G' (axisPath N i t * u)) t := by
      have h0 : HasDerivAt (fun s : ℝ => G (axisPath N i s * (axisPath N i t * u)))
          (G' (axisPath N i t * u)) (t - t) := by
        simpa only [sub_self] using hderiv (axisPath N i t * u)
      simpa only [Function.comp_def, mul_one] using
        HasDerivAt.comp (h₂ := fun s : ℝ => G (axisPath N i s * (axisPath N i t * u)))
          (h := fun s : ℝ => s - t) t h0 hst
    have heq : (fun s : ℝ => G (axisPath N i (s - t) * (axisPath N i t * u))) =
        fun s : ℝ => G (axisPath N i s * u) := by
      funext s
      rw [← mul_assoc, ← axisPath_add, sub_add_cancel]
    rwa [heq] at hshift
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG'.continuousOn
  have hbound : ∀ (u : SUN N) (t : ℝ), ‖G' (axisPath N i t * u)‖ ≤ C := fun u t =>
    hC (axisPath N i t * u) (mem_univ _)
  have hF_const : ∀ t : ℝ, ∫ u : SUN N, G (axisPath N i t * u) ∂sunHaar N = ∫ u : SUN N, G u ∂sunHaar N :=
    fun t => integral_mul_left_eq_self (μ := sunHaar N) G (axisPath N i t)
  have hderiv_zero : HasDerivAt (fun t : ℝ => ∫ u : SUN N, G (axisPath N i t * u) ∂sunHaar N) 0 0 := by
    have heq : (fun t : ℝ => ∫ u : SUN N, G (axisPath N i t * u) ∂sunHaar N) =
        fun _ => ∫ u : SUN N, G u ∂sunHaar N := funext hF_const
    rw [heq]; exact hasDerivAt_const 0 _
  have hderiv_int :
      HasDerivAt (fun t : ℝ => ∫ u : SUN N, G (axisPath N i t * u) ∂sunHaar N)
        (∫ u : SUN N, G' u ∂sunHaar N) 0 := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := sunHaar N)
      (F := fun t u => G (axisPath N i t * u))
      (F' := fun t u => G' (axisPath N i t * u))
      (bound := fun _ => C)
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Eventually.of_forall fun t => (hG.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      ((hG.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hG'.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun u t _ => hbound u t)
      (integrable_const C)
      (Eventually.of_forall fun u t _ => hderiv_all u t)
    simpa only [axisPath_zero, one_mul] using h.2
  exact hderiv_int.unique hderiv_zero

end SUNRigidity
end YMMassGap
