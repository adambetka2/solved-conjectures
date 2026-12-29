module

public import Fusion.Geometry.RegisteredScan
public import Fusion.Geometry.FrameMap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory Probe

variable {T : Rig} {c : Cell} {F G : Flux c} {q : Frame} {A : Schedule}
    {B : FlightBox} {E : Experiment} {f g : Bank} {L : NNReal}
    {k θ β e ω ω' t h M δ D p u ε ρ η s j C : ℝ}

def liftBank (a : ℝ → ℝ) : Bank := ⟨a,a,a,a⟩

theorem lift_bounded {a : ℝ → ℝ} (ha : Measurable a) (hm : ∀ x, |a x| ≤ M) :
    bounded (liftBank a) M :=
  ⟨ha,ha,ha,ha,hm,hm,hm,hm⟩

theorem ideal_tally (F : Flux c) (hf : bounded f M) :
    tally (ideal F) f = F.read (fun y => f.plus (c.R*y.val))
      (fun y => f.minus (-c.R*y.val)) (fun x => f.high (c.Q*x.val))
      (fun x => f.low (-c.Q*x.val)) := by
  obtain ⟨hu,hv,ha,hb,_⟩ := hf
  simp only [tally,ideal,FiniteMeasure.toMeasure_map,
    integral_map (label_map _).aemeasurable hu.aestronglyMeasurable,
    integral_map (label_map _).aemeasurable hv.aestronglyMeasurable,
    integral_map (label_map _).aemeasurable ha.aestronglyMeasurable,
    integral_map (label_map _).aemeasurable hb.aestronglyMeasurable,Flux.read]

theorem lift_output (F : Flux c) {a : ℝ → ℝ} (ha : Measurable a) (hm : ∀ x, |a x| ≤ M) :
    tally (ideal F) (liftBank a) = F.output (carried a) := by
  rw [ideal_tally F (lift_bounded ha hm)]
  simp only [liftBank,Flux.read,Flux.output,Transport.trace,carried,
    mul_comm c.Q,mul_comm (-c.Q)]

theorem ideal_difference (F G : Flux c) (hM : 0 ≤ M) (hf : bounded f M) :
    |tally (ideal F) f-tally (ideal G) f| ≤ M*F.distance G := by
  rw [ideal_tally F hf,ideal_tally G hf]
  obtain ⟨hu,hv,ha,hb,hu',hv',ha',hb'⟩ := hf
  exact F.aligned_all G M _ _ _ _ hM (hu.comp (label_map _)) (hv.comp (label_map _))
    (ha.comp (label_map _)) (hb.comp (label_map _)) (fun _ => hu' _) (fun _ => hv' _)
    (fun _ => ha' _) (fun _ => hb' _)

theorem sine_size (p t : ℝ) :
    bounded (sine p t) 1 ∧ sensitive (sine p t) |p|.toNNReal := by
  have hh : LipschitzWith |p|.toNNReal (fun x => sin (p*(x-t))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (abs_nonneg _)]
    refine (abs_sin_sub_sin_le _ _).trans_eq ?_
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul]
  exact ⟨lift_bounded hh.continuous.measurable (fun _ => abs_sin_le_one _),hh,hh,hh,hh⟩

theorem read_sine (F : Flux c) (hn : near q (ideal F) ε ρ) (p t : ℝ) :
    |tally q (sine p t)-F.wave p t| ≤ ε+|p| *ρ := by
  have hm := sine_size p t
  have he := hn 1 |p|.toNNReal _ zero_le_one hm.1 (Or.inr hm.2)
  have hu : tally (ideal F) (sine p t) = F.wave p t :=
    lift_output F (a := fun x => sin (p*(x-t))) hm.1.1 (fun _ => abs_sin_le_one _)
  rwa [hu,one_mul,Real.coe_toNNReal _ (abs_nonneg _)] at he

end Fusion.Geometry.Imaging
