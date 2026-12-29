module

public import Fusion.Transport.RoughGate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ : ℝ} {d : Flight.DriveRange} {v : Flow S}

namespace Active

variable (a : Active B F k θ d v)

include a

open Gate

theorem tail_run (z : Rect S) :
    moving k θ v (marked (stream S d.e) (tailMark B.l)) z ≤
      -(d.β*gainFloor B.R B.Q B.Θ/2)*Flight.small B.l z+
      tailCost B*(1+d.ζ)*(z.1.val^2+z.2.val^2) := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hm := norm_nonnegative (metric_range a.adm.1.le a.adm.2.1 a.adm.2.2.1 hx hy).1
  have ht := tail_rates B.l (z.1.val*z.2.val)
  have he := stream_range a.valid.1 hx hy
  have hu : |stream S d.e (z.1,z.2)| ≤ 2*(B.R^2+B.Q^2) := by
    rw [abs_of_nonneg he.1,← a.box.1,← a.box.2.1]
    exact he.2
  have hj : |across v z| ≤ (B.Ω+d.ζ)*(z.1.val^2+z.2.val^2) :=
    ((a.fits.transverse a.adm a.valid).2 z).trans
      (mul_le_mul_of_nonneg_right (add_le_add a.drive le_rfl) (by positivity))
  rw [moving_mark k θ v (stream_regular S d.e) (tail_smooth B.l),add_assoc]
  refine add_le_add ?_ (tail_error (pow_le_pow_left₀ S.layer.le a.box.2.2.1 2)
    (sq_nonneg _) (by positivity) (by rw [abs_of_nonneg hm]; exact (norm_range k _ _).2)
    hu (stream_slope a.adm a.valid.1 hx hy) hj a.valid.2.2.2 ht.1 ht.2)
  unfold Flight.small tailMark
  split
  next h =>
    have := B.pad
    rw [step_one ((le_div_iff₀ (by positivity)).mpr (by linarith only [h])),mul_one]
    exact a.stream_decay z
  next =>
    have hp := gain_floor_pos B.R B.Q B.guide
    have := a.positive
    rw [mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ((a.stream_decay z).trans
      (mul_nonpos_of_nonpos_of_nonneg (by simpa using
        (show 0 ≤ d.β*gainFloor B.R B.Q B.Θ/2 by positivity)) (by positivity))) (step_range _).1

theorem tail :
    d.β^2*F.lowHeat B.l ≤
      (2*tailCost B*streamCap B/gainFloor B.R B.Q B.Θ)*(1+d.ζ) := by
  have hp := B.pad
  have hr := marked_smooth (stream_regular S d.e) (tail_smooth B.l)
  obtain ⟨hi,he⟩ := a.steady _ hr
  have ho := F.output_compare (continuous_const (y := 0)) hr.continuous
    fun _ _ hx hy => mul_nonneg (stream_range a.valid.1 hx hy).1 (step_range _).1
  have h₀ : bentInput S k (fun x y => marked (stream S d.e) (tailMark B.l) (x,y)) = 0 := by
    refine (Flight.input_congr a.box (g := fun _ _ => 0) ?_).trans (S.incident_const _)
    intro x y hx _ hy _
    have hh : B.l^2 ≤ x*y := by
      rw [sq]
      exact mul_le_mul hx hy hp.le (hp.le.trans hx)
    simp [marked,tailMark,step_zero (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh) (by positivity : 0 ≤ B.l^2/2))]
  rw [F.moving_const a.steady,he,h₀,zero_add] at ho
  have h₁ := (Flight.small_int B.l F).const_mul (-(d.β*gainFloor B.R B.Q B.Θ/2))
  have h₂ := F.weighted_integrable.const_mul (tailCost B*(1+d.ζ))
  have h₃ := ho.trans (integral_mono hi (h₁.add h₂) a.tail_run)
  simp only [Pi.add_apply] at h₃
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul] at h₃
  change 0 ≤ -(d.β*gainFloor B.R B.Q B.Θ/2)*F.lowHeat B.l+
    tailCost B*(1+d.ζ)*F.weighted at h₃
  have hz := a.valid.2.2.2
  have ht := tail_cost_nonneg B
  rw [div_mul_eq_mul_div,le_div_iff₀ (gain_floor_pos B.R B.Q B.guide)]
  linarith only [mul_nonneg a.positive.le h₃,mul_le_mul_of_nonneg_left a.weighted
    (by positivity : 0 ≤ tailCost B*(1+d.ζ))]

end Active

end Wave

end Fusion.Transport
