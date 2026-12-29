module

public import Fusion.Transport.TiltGate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Classical CellTest

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K p b t σ v : ℝ} {u w : Test} {E : Set ℝ}

theorem Flux.label_le (F : Flux S) (he : MeasurableSet E) (hu : Continuous u)
    (h : ∀ x y, |x| ≤ S.R → |y| ≤ S.Q →
      (if x*y ∈ E then (1:ℝ) else 0) ≤ u (x,y)) :
    F.onLabels E ≤ F.output u := by
  have hx (x : ℝ) : Continuous fun y : ℝ => (x,y) := continuous_const.prodMk continuous_id
  have hy (y : ℝ) : Continuous fun x : ℝ => (x,y) := continuous_id.prodMk continuous_const
  have hr := abs_of_pos S.span
  have hq := abs_of_pos S.depth
  have h₁ (x : ℝ) (P : FiniteMeasure (Segment S.Q)) (hs : |x| ≤ S.R) :=
    integral_mono (cut_trace P he ((continuous_const (y := x)).mul continuous_id))
      (trace_integrable P (hu.comp (hx x))) (fun y => h x y hs (abs_le.mpr y.property))
  have h₂ (y : ℝ) (P : FiniteMeasure (Segment S.R)) (hs : |y| ≤ S.Q) :=
    integral_mono (cut_trace P he (continuous_id.mul (continuous_const (y := y))))
      (trace_integrable P (hu.comp (hy y))) (fun x => h x y (abs_le.mpr x.property) hs)
  exact add_le_add (add_le_add (add_le_add (h₁ _ F.plus hr.le)
    (h₁ (-S.R) F.minus (by rw [abs_neg,hr]))) (h₂ _ F.high hq.le)) (h₂ (-S.Q) F.low (by rw [abs_neg,hq]))

theorem Flux.tilt_integrable (F : Flux S) (b t : ℝ) :
    Integrable (fun z : Rect S => (z.1.val^2+z.2.val^2)*exp (b*(z.1.val*z.2.val)-t))
      (F.heat : Measure (Rect S)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  fun_prop

theorem Flux.past_integrable (F : Flux S) (σ v : ℝ) :
    Integrable (fun z : Rect S => if v ≤ σ*(z.1.val*z.2.val) then z.1.val^2+z.2.val^2 else 0)
      (F.heat : Measure (Rect S)) := by
  have hm : MeasurableSet {z : Rect S | v ≤ σ*(z.1.val*z.2.val)} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  refine (F.weighted_integrable.indicator hm).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Set.indicator,mem_ofPred_eq]

theorem Island.tilt_input (ha : Island.admissible S k θ) (he : |e| = 1) (hp : 0 < p) (b t : ℝ) :
    bentInput S k (fun x y => exp (tiltField S e p b t (x,y))) ≤
      exp (2*p*S.diameterSq)*bentInput S k (fun x y => exp (b*(x*y)-t)) := by
  have hu := (tilt_smooth S e p b t).continuous
  have hw : Continuous fun z : ℝ × ℝ => exp (2*p*S.diameterSq)*exp (b*(z.1*z.2)-t) := by fun_prop
  unfold bentInput
  rw [← Cell.incident_scale]
  refine S.incident_compare ((Real.continuous_exp.comp hu).comp (S.bent_continuous k)) (hw.comp (S.bent_continuous k)) ?_
  intro x hx
  obtain ⟨hl,hr⟩ := ha.2.2.2 x hx
  have hh := mul_le_mul_of_nonneg_left (stream_range he hl hr).2 hp.le
  simp only [tiltField,← exp_add]
  exact exp_le_exp.mpr (by linarith only [hh])

theorem Island.stop_input (ha : Island.admissible S k θ) (he : |e| = 1) (hp : 0 < p) (b t : ℝ) :
    bentInput S k (fun x y => stop (tiltField S e p b t (x,y))) ≤
      bentInput S k (fun x y => min 1 (3*exp (b*(x*y)-t+2*p*S.diameterSq))) := by
  have hu := stop_smooth.continuous.comp (tilt_smooth S e p b t).continuous
  have hw : Continuous fun z : ℝ × ℝ => min 1 (3*exp (b*(z.1*z.2)-t+2*p*S.diameterSq)) := by fun_prop
  refine S.incident_compare (hu.comp (S.bent_continuous k)) (hw.comp (S.bent_continuous k)) ?_
  intro x hx
  obtain ⟨hl,hr⟩ := ha.2.2.2 x hx
  have hh := mul_le_mul_of_nonneg_left (stream_range he hl hr).2 hp.le
  simp only [tiltField]
  exact stop_le (by linarith only [hh])

theorem tilted_exit : TiltedExitTarget := by
  intro R Q Θ Ω K _ _ _ _ _ S F k θ e β ω hr hq hk ha ht hf p b t hp c z hc
  subst R Q
  change tiltPrice S.R S.Q Ω K p b ≤ p*β*gainFloor S.R S.Q Θ at hc
  have hu := tilt_smooth S e p b t
  have hs := hf.2.2.2
  constructor
  · obtain ⟨hi,he⟩ := hs (fun w => exp (tiltField S e p b t w)) hu.exp
    have hh := F.output_compare (u := fun w => exp (b*(w.1*w.2)-t)) (by fun_prop)
      (hu.exp.continuous) (fun x y hx hy => exp_le_exp.mpr
        (le_add_of_nonneg_right (mul_nonneg hp.le (stream_range hf.1 hx hy).1)))
    rw [he] at hh
    have hj := integral_mono hi ((F.tilt_integrable b t).const_mul _) (tilt_exp ha ht hk hf hp t hc)
    rw [integral_const_mul,neg_mul] at hj
    have hm := tilt_input ha hf.1 hp b t
    change F.output (fun w => exp (b*(w.1*w.2)-t))+p*β*gainFloor S.R S.Q Θ*F.tiltHeat b t ≤
      exp (2*p*S.diameterSq)*bentInput S k (fun x y => exp (b*(x*y)-t))
    unfold Flux.tiltHeat
    linarith only [hm,hh,hj]
  have hw : ContDiff ℝ 2 (fun w => stop (tiltField S e p b t w)) := stop_smooth.comp hu
  obtain ⟨_,he⟩ := hs _ hw
  have hz : MeasurableSet {x | 0 ≤ z x} := (isClosed_le continuous_const
    (show Continuous z by unfold z; fun_prop)).measurableSet
  refine (F.label_le hz hw.continuous ?_).trans ?_
  · intro x y hx hy
    split
    · next h =>
        exact (stop_full (add_nonneg (show 0 ≤ b*(x*y)-t from h)
          (mul_nonneg hp.le (stream_range hf.1 hx hy).1))).ge
    exact sub_nonneg.mpr (plate_le _ _ _)
  rw [he]
  exact (add_le_of_nonpos_right (integral_nonpos (tilt_stop ha ht hk hf hp t hc))).trans
    (stop_input ha hf.1 hp b t)

end Fusion.Transport
