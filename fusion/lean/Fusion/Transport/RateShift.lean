module

public import Fusion.Transport.SpatialLaw

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Filter Topology CellTest

variable {S : Cell} {F : Flux S} {k θ A b c L U : ℝ} {v : Flow S}

theorem Flux.tilt_affine (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hf : 0 < F.weighted) (b r t : ℝ) :
    (∫ z, tilt b z*(r*current k v z+t*transfer k z) ∂(F.heat : Measure (Rect S))) =
      F.tiltMass k b*(r*F.spatialRate k v b+t) := by
  have hc := Flux.tilted_integrable (Flux.moment_law hs).1 b
  have hd := Flux.tilted_integrable (F.transfer_integrable k) b
  have he (z : Rect S) : tilt b z*(r*current k v z+t*transfer k z) =
      r*(tilt b z*current k v z)+t*(tilt b z*transfer k z) := by ring
  simp_rw [he]
  rw [integral_add (hc.const_mul r) (hd.const_mul t),integral_const_mul,integral_const_mul,
    spatialRate,mul_add (F.tiltMass _ _),mul_left_comm _ r,
    mul_div_cancel₀ _ (Flux.mass_pos ha hf b).ne',mul_comm _ t]
  rfl

theorem Flux.rate_shift (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hf : 0 < F.weighted) (b c r t : ℝ) (hh : ∀ z, 0 ≤ r*current k v z+t*transfer k z) :
    F.tiltMass k b*(r*F.spatialRate k v b+t) ≤
      exp (S.R*S.Q*|b-c|)*(F.tiltMass k c*(r*F.spatialRate k v c+t)) := by
  have hi := ((Flux.moment_law hs).1.const_mul r).add ((F.transfer_integrable k).const_mul t)
  rw [← Flux.tilt_affine ha hs hf b,← Flux.tilt_affine ha hs hf c,← integral_const_mul]
  refine integral_mono (Flux.tilted_integrable hi b)
    ((Flux.tilted_integrable hi c).const_mul _) (fun z => ?_)
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tilt_change b c z) (hh z)

theorem Flux.rate_cross (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : sector k v L U) (hf : 0 < F.weighted) (b c : ℝ) :
    (F.spatialRate k v b-L)*(U-F.spatialRate k v c) ≤
      exp (S.R*S.Q*|b-c|)^2*((F.spatialRate k v c-L)*(U-F.spatialRate k v b)) := by
  have hl := Flux.rate_shift ha hs hf b c 1 (-L) (fun z => by linarith only [(hv.2 z).1])
  have hu := Flux.rate_shift ha hs hf c b (-1) U (fun z => by linarith only [(hv.2 z).2])
  simp only [one_mul,← sub_eq_add_neg] at hl
  simp only [neg_one_mul,neg_add_eq_sub,abs_sub_comm c b] at hu
  have hb := Flux.mass_pos ha hf b
  have hc := Flux.mass_pos ha hf c
  obtain ⟨hl',hu'⟩ := Flux.rate_interval ha hs hv hf c
  have hm := mul_le_mul hl hu (mul_nonneg hc.le (sub_nonneg.mpr hu'))
    (mul_nonneg (exp_pos _).le (mul_nonneg hc.le (sub_nonneg.mpr hl')))
  apply (mul_le_mul_iff_right₀ (mul_pos hb hc)).mp
  linarith only [hm]

theorem Flux.rate_step (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : sector k v L U) (hf : 0 < F.weighted) (b c : ℝ) :
    F.spatialRate k v b-F.spatialRate k v c ≤ (U-L)*dispersion (S.R*S.Q) |b-c| := by
  let w := U-L
  let x := F.spatialRate k v c-L
  let y := F.spatialRate k v b-L
  let D := exp (S.R*S.Q*|b-c|)
  have hh : 1 ≤ D := one_le_exp_iff.mpr (mul_nonneg (mul_pos S.span S.depth).le (abs_nonneg _))
  have hd : 0 < D := exp_pos _
  have hx : 0 ≤ x := sub_nonneg.mpr (Flux.rate_interval ha hs hv hf c).1
  have hy : y ≤ w := sub_le_sub (Flux.rate_interval ha hs hv hf b).2 le_rfl
  have hc : y*(w-x) ≤ D^2*(x*(w-y)) := by
    unfold x y w D
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact Flux.rate_cross ha hs hv hf b c
  have he : (w+(y-x))^2 ≤ (D*(w-(y-x)))^2 := by
    have hu : 0 ≤ D^2-1 := by nlinarith only [hh]
    linarith only [hc,mul_nonneg hu (sq_nonneg (x-(w-y)))]
  have he' := le_of_sq_le_sq he (mul_nonneg hd.le (by linarith only [hx,hy]))
  change _ ≤ w*((D-1)/(D+1))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold y x at he'
  linarith only [he']

theorem Flux.rate_distance (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : sector k v L U) (hf : 0 < F.weighted) (b c : ℝ) :
    |F.spatialRate k v b-F.spatialRate k v c| ≤ (U-L)*dispersion (S.R*S.Q) |b-c| := by
  have hl := Flux.rate_step ha hs hv hf c b
  rw [abs_sub_comm c b] at hl
  exact abs_le.mpr ⟨by linarith only [hl],Flux.rate_step ha hs hv hf b c⟩

end Fusion.Transport
