module

public import Fusion.Transport.TiltMass

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Filter Topology

variable {S : Cell} {F : Flux S} {k θ A b c L U : ℝ} {v : Flow S}

theorem Island.sector_second (ha : Island.admissible S k θ) (hv : sector k v L U)
    (z : Rect S) : |secondCurrent k v z| ≤ sectorCost (S.R*S.Q) L U*transfer k z := by
  have hd := transfer_nonneg ha z
  have hj : |current k v z| ≤ max |L| |U| *transfer k z := by
    obtain ⟨hl,hu⟩ := hv.2 z
    rw [abs_le,← neg_mul]
    exact ⟨(mul_le_mul_of_nonneg_right
      ((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)) hd).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hd)⟩
  have ht := mul_le_mul (label_span (abs_le.mpr z.1.property) (abs_le.mpr z.2.property))
    hj (abs_nonneg _) (mul_pos S.span S.depth).le
  rw [← abs_mul,abs_le] at ht
  change |2*(z.1.val*z.2.val)*current k v z+2*S.a^2*Geometry.normSq k z.1 z.2| ≤ _
  unfold sectorCost
  unfold transfer at *
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,hd]

theorem Flux.spread_mass (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : sector k v L U) : |F.spread k| ≤ sectorCost (S.R*S.Q) L U * F.tiltMass k 0 := by
  obtain ⟨hi,hh⟩ := Flux.spread_law hs
  rw [F.mass_zero,← integral_const_mul,hh]
  exact abs_integral_le_integral_abs.trans (integral_mono hi.abs
    ((F.transfer_integrable k).const_mul _) (sector_second ha hv))

theorem Flux.support_origin (hf : F.weighted = 0) :
    ∀ᵐ z ∂(F.heat : Measure (Rect S)), z.1.val = 0 ∧ z.2.val = 0 := by
  have hh := (integral_eq_zero_iff_of_nonneg (fun z => by simp only; positivity)
    F.weighted_integrable).mp hf
  filter_upwards [hh] with z hz
  change z.1.val^2+z.2.val^2 = 0 at hz
  exact ⟨sq_eq_zero_iff.mp (by linarith only [hz,sq_nonneg z.1.val,sq_nonneg z.2.val]),
    sq_eq_zero_iff.mp (by linarith only [hz,sq_nonneg z.1.val,sq_nonneg z.2.val])⟩

theorem Flux.positive_signal (hs : F.movingSteady k θ v)
    (hh : 0 < S.quarticGap k ∨ F.spread k ≠ 0) : 0 < F.weighted := by
  have hn : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  by_contra! h
  have hz := Flux.support_origin (le_antisymm h hn)
  rcases hh with hg|hg
  · have he := (hs _ (inset_smooth S)).2
    have hu : moving k θ v (inset S) =ᵐ[(F.heat : Measure (Rect S))] 0 := by
      filter_upwards [hz] with z he'
      rw [inset_run]
      simp [lengthLoss,sideLoss,driftLoss,he'.1,he'.2]
    simp only [inset_out,integral_congr_ae hu,Pi.zero_apply,integral_zero,add_zero] at he
    exact (ne_of_lt hg) he
  apply hg
  have hu : secondCurrent k v =ᵐ[(F.heat : Measure (Rect S))] 0 := by
    filter_upwards [hz] with z he
    simp [secondCurrent,Geometry.normSq,he.1,he.2]
  simp only [(Flux.spread_law hs).2,integral_congr_ae hu,Pi.zero_apply,integral_zero]

theorem Flux.tilt_continuity {f : Rect S → ℝ}
    (hi : Integrable f (F.heat : Measure (Rect S))) :
    Continuous (fun b => exp (-(S.R*S.Q*|b|))*
      ∫ z, tilt b z*f z ∂(F.heat : Measure (Rect S))) := by
  simp_rw [← integral_const_mul]
  refine continuous_of_dominated (bound := fun z => ‖f z‖)
    (fun b => ((Flux.tilted_integrable hi b).const_mul _).aestronglyMeasurable)
    (fun b => Eventually.of_forall fun z => ?_) hi.norm (Eventually.of_forall fun z => ?_)
  · rw [← mul_assoc,norm_mul,Real.norm_eq_abs,
      abs_of_pos (mul_pos (exp_pos _) (show 0 < tilt b z from exp_pos _))]
    apply mul_le_of_le_one_left (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (tilt_interval b z).2 (exp_pos _).le).trans ?_
    rw [← exp_add,neg_add_cancel,exp_zero]
  unfold tilt
  fun_prop

theorem Flux.mass_rate (hs : F.movingSteady k θ v) (hv : sector k v L U) (b : ℝ) :
    L*F.tiltMass k b ≤ (∫ z, tilt b z*current k v z ∂(F.heat : Measure (Rect S))) ∧
    (∫ z, tilt b z*current k v z ∂(F.heat : Measure (Rect S))) ≤ U*F.tiltMass k b := by
  have ht := Flux.tilted_integrable (F.transfer_integrable k) b
  have hi := Flux.tilted_integrable (Flux.moment_law hs).1 b
  unfold tiltMass
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono (ht.const_mul _) hi (fun z => ?_)
    dsimp only
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv.2 z).1 (exp_pos _).le
  refine integral_mono hi (ht.const_mul _) (fun z => ?_)
  dsimp only
  rw [mul_left_comm U]
  exact mul_le_mul_of_nonneg_left (hv.2 z).2 (exp_pos _).le

end Fusion.Transport
