module

public import Fusion.Transport.SectorPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Filter Topology CellTest

variable {S : Cell} {F : Flux S} {k θ A b c L U : ℝ} {v : Flow S}

theorem Island.moving_spatial (k θ A b : ℝ) (v : Flow S) (z : Rect S) :
    moving k θ v (carried (spatial A b)) z =
      exp (-(A*|b|))*(tilt b z*current k v z-b*(tilt b z*transfer k z)) := by
  have he : carried (spatial A b) = exp (-(A*|b|)) • carried (probe b) := rfl
  rw [he,moving_scale _ _ _ (carried_smooth (probe_smooth _)),
    carried_run _ _ _ (probe_smooth _),(probe_first _ _).deriv,probe_second]
  unfold tilt transfer
  ring

theorem Flux.delta_law (hs : F.movingSteady k θ v) (b : ℝ) :
    F.deltaProbe k b = exp (-(S.R*S.Q*|b|))*((∫ z, tilt b z*current k v z
      ∂(F.heat : Measure (Rect S)))-b*F.tiltMass k b) := by
  have hp : ContDiff ℝ 2 (spatial (S.R*S.Q) b) := contDiff_const.mul (probe_smooth _)
  have he := (hs _ (carried_smooth hp)).2
  rw [funext (moving_spatial k θ (S.R*S.Q) b v),integral_const_mul,
    integral_sub (Flux.tilted_integrable (Flux.moment_law hs).1 _)
      ((Flux.tilted_integrable (F.transfer_integrable k) _).const_mul b),
    integral_const_mul] at he
  exact sub_eq_iff_eq_add'.mpr he

theorem Flux.delta_continuous (hs : F.movingSteady k θ v) : Continuous (F.deltaProbe k) := by
  have h₁ := Flux.tilt_continuity (Flux.moment_law hs).1
  have h₂ := Flux.tilt_continuity (F.transfer_integrable k)
  apply (h₁.sub (continuous_id.mul h₂)).congr
  intro b
  rw [Flux.delta_law hs b]
  simp only [Pi.sub_apply,Pi.mul_apply,id_eq,tiltMass]
  ring

theorem Flux.delta_range (hs : F.movingSteady k θ v) (hv : sector k v L U) (b : ℝ) :
    exp (-(S.R*S.Q*|b|))*F.tiltMass k b*(L-b) ≤ F.deltaProbe k b ∧
    F.deltaProbe k b ≤ exp (-(S.R*S.Q*|b|))*F.tiltMass k b*(U-b) := by
  obtain ⟨hl,hu⟩ := Flux.mass_rate hs hv b
  rw [Flux.delta_law hs b]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl (exp_pos (-(S.R*S.Q*|b|))).le,
    mul_le_mul_of_nonneg_left hu (exp_pos (-(S.R*S.Q*|b|))).le]

theorem Flux.delta_root (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : sector k v L U) (hf : 0 < F.weighted) :
    (∃ r, F.deltaProbe k r = 0) ∧ (∀ r, F.deltaProbe k r = 0 → L ≤ r ∧ r ≤ U) := by
  have hl := (Flux.delta_range hs hv L).1
  have hu := (Flux.delta_range hs hv U).2
  rw [sub_self,mul_zero] at hl hu
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc' hv.1 (Flux.delta_continuous hs).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hu,hl⟩)
  refine ⟨⟨r,hr⟩,fun b hb => ?_⟩
  have hp := mul_pos (exp_pos (-(S.R*S.Q*|b|))) (Flux.mass_pos ha hf b)
  obtain ⟨h₁,h₂⟩ := Flux.delta_range hs hv b
  rw [hb] at h₁ h₂
  exact ⟨le_of_not_gt (fun h => (mul_pos hp (sub_pos.mpr h)).not_ge h₁),
    le_of_not_gt (fun h => (mul_neg_of_pos_of_neg hp (sub_neg.mpr h)).not_ge h₂)⟩

theorem Flux.delta_zero (F : Flux S) (k : ℝ) :
    F.deltaProbe k 0 = 0 ↔ F.labelMoment = S.labelInput k := by
  simp [deltaProbe,labelMoment,Cell.labelInput,spatial,probe,sub_eq_zero]

theorem Flux.rate_interval (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : sector k v L U) (hf : 0 < F.weighted) (b : ℝ) :
    L ≤ F.spatialRate k v b ∧ F.spatialRate k v b ≤ U := by
  have hp := Flux.mass_pos ha hf b
  rw [spatialRate,le_div_iff₀ hp,div_le_iff₀ hp]
  exact Flux.mass_rate hs hv b

theorem Flux.rate_law (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hf : 0 < F.weighted) (b : ℝ) :
    F.deltaProbe k b = exp (-(S.R*S.Q*|b|))*F.tiltMass k b*(F.spatialRate k v b-b) := by
  have hp := Flux.mass_pos ha hf b
  rw [Flux.delta_law hs b,spatialRate,mul_assoc (exp _) (F.tiltMass k b),
    mul_sub (F.tiltMass k b),mul_div_cancel₀ _ hp.ne',mul_comm (F.tiltMass k b)]

theorem spatial_bounds : SpatialTarget := by
  refine ⟨fun A b _ => spatial_probe A b,?_⟩
  intro S F k θ v L U ha hs hv A Z Ψ P
  obtain ⟨hl,hu⟩ := F.zero_interval ha
  refine ⟨Flux.positive_signal hs,Flux.spread_mass ha hs hv,hl,hu,F.mass_interval ha,?_⟩
  intro hf
  obtain ⟨he,hr⟩ := Flux.delta_root ha hs hv hf
  refine ⟨fun b => ?_,Flux.delta_continuous hs,he,hr,F.delta_zero k⟩
  obtain ⟨hl',hu'⟩ := Flux.rate_interval ha hs hv hf b
  exact ⟨Flux.mass_pos ha hf b,hl',hu',Flux.rate_law ha hs hf b⟩

end Fusion.Transport
