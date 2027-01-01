module

public import Fusion.Transport.SpatialProbe
public import Fusion.Transport.StreamScale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Filter Topology

variable {S : Cell} {F : Flux S} {k θ A b c L U : ℝ} {v : Flow S}

namespace Island

theorem shift_range {x : ℝ} (hx : |x| ≤ A) (b : ℝ) :
    -(A*|b|) ≤ -b*x ∧ -b*x ≤ A*|b| := by
  rw [← abs_le,abs_mul,abs_neg,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg b)

theorem spatial_probe (A b : ℝ) : Monotone (spatial A b) ∧ ProbeClass A (spatial A b) := by
  have he (x : ℝ) := (probe_first b x).const_mul (exp (-(A*|b|)))
  refine ⟨fun _ _ h => mul_le_mul_of_nonneg_left ((probe_mono b).monotone h) (exp_pos _).le,?_,
    fun x y hx hy => ?_⟩
  · simp [spatial,probe]
  have hu (z : ℝ) (hz : z ∈ Icc (-A) A) :
      ‖exp (-(A*|b|))*exp (-b*z)‖ ≤ 1 := by
    rw [← exp_add,norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    linarith only [(shift_range (abs_le.mpr hz) b).2]
  simpa only [Real.norm_eq_abs,one_mul,spatial] using
    (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (he z).hasDerivWithinAt) hu (abs_le.mp hy) (abs_le.mp hx)

theorem tilt_interval (b : ℝ) (z : Rect S) :
    exp (-(S.R*S.Q*|b|)) ≤ tilt b z ∧ tilt b z ≤ exp (S.R*S.Q*|b|) := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hh := shift_range (label_span hx hy) b
  exact ⟨exp_le_exp.mpr hh.1,exp_le_exp.mpr hh.2⟩

theorem tilt_change (b c : ℝ) (z : Rect S) :
    tilt b z ≤ exp (S.R*S.Q*|b-c|)*tilt c z := by
  have hh := (tilt_interval (b-c) z).2
  unfold tilt at *
  rw [← exp_add,exp_le_exp]
  rw [exp_le_exp] at hh
  linarith only [hh]

theorem height_positive (ha : admissible S k θ) : 0 < 1-curvature k S.R S.Q := by
  linarith only [(curvature_small ha.1.le ha.2.1 S.span S.depth).2]

theorem transfer_range (ha : admissible S k θ) (z : Rect S) :
    S.a^2*(1-curvature k S.R S.Q)*(z.1.val^2+z.2.val^2) ≤ transfer k z ∧
    transfer k z ≤ S.a^2*(z.1.val^2+z.2.val^2) := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hh : 1-curvature k S.R S.Q ≤ heightSq k z.1 z.2 :=
    sub_le_sub_left (square_charge ha.1.le ha.2.1 hx hy).1 _
  obtain ⟨hl,hu⟩ := norm_range k z.1 z.2
  rw [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hh (by positivity)).trans hl) (sq_nonneg _),
    mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩

theorem transfer_nonneg (ha : admissible S k θ) (z : Rect S) : 0 ≤ transfer k z :=
  (mul_nonneg (mul_nonneg (sq_nonneg _) (height_positive ha).le)
    (by positivity)).trans (transfer_range ha z).1

theorem tilt_zero (z : Rect S) : tilt 0 z = 1 := by simp [tilt]

end Island

theorem Flux.transfer_integrable (F : Flux S) (k : ℝ) :
    Integrable (transfer k) (F.heat : Measure (Rect S)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold transfer Geometry.normSq
  fun_prop

theorem Flux.tilted_integrable {f : Rect S → ℝ}
    (hi : Integrable f (F.heat : Measure (Rect S))) (b : ℝ) :
    Integrable (fun z => tilt b z*f z) (F.heat : Measure (Rect S)) := by
  have ht : Continuous (tilt b (S := S)) := by unfold tilt; fun_prop
  refine hi.bdd_mul ht.aestronglyMeasurable (c := exp (S.R*S.Q*|b|)) (Eventually.of_forall ?_)
  intro z
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < tilt b z from exp_pos _)]
  exact (tilt_interval b z).2

theorem Flux.mass_zero (F : Flux S) (k : ℝ) :
    F.tiltMass k 0 = ∫ z, transfer k z ∂(F.heat : Measure (Rect S)) := by
  simp only [tiltMass,tilt_zero,one_mul]

theorem Flux.zero_interval (F : Flux S) (ha : Island.admissible S k θ) :
    S.a^2*(1-curvature k S.R S.Q)*F.weighted ≤ F.tiltMass k 0 ∧
    F.tiltMass k 0 ≤ S.a^2*F.weighted := by
  rw [F.mass_zero,weighted,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (F.weighted_integrable.const_mul _) (F.transfer_integrable k)
      (fun z => (transfer_range ha z).1),
    integral_mono (F.transfer_integrable k) (F.weighted_integrable.const_mul _)
      (fun z => (transfer_range ha z).2)⟩

theorem Flux.mass_interval (F : Flux S) (ha : Island.admissible S k θ) (b : ℝ) :
    exp (-(S.R*S.Q*|b|))*F.tiltMass k 0 ≤ F.tiltMass k b ∧
    F.tiltMass k b ≤ exp (S.R*S.Q*|b|)*F.tiltMass k 0 := by
  rw [F.mass_zero,← integral_const_mul,← integral_const_mul]
  have hi := F.transfer_integrable k
  have hb := Flux.tilted_integrable hi b
  exact ⟨integral_mono (hi.const_mul _) hb (fun z =>
      mul_le_mul_of_nonneg_right (tilt_interval b z).1 (transfer_nonneg ha z)),
    integral_mono hb (hi.const_mul _) (fun z =>
      mul_le_mul_of_nonneg_right (tilt_interval b z).2 (transfer_nonneg ha z))⟩

theorem Flux.mass_pos (ha : Island.admissible S k θ) (hf : 0 < F.weighted) (b : ℝ) :
    0 < F.tiltMass k b := by
  have hl := S.layer
  have hh := height_positive ha
  have h₀ : 0 < F.tiltMass k 0 := lt_of_lt_of_le (by positivity) (F.zero_interval ha).1
  exact (mul_pos (exp_pos _) h₀).trans_le (F.mass_interval ha b).1

end Fusion.Transport
