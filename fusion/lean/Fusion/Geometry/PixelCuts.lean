module

public import Fusion.Geometry.PlateScan
public import Fusion.Geometry.PooledImage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Classical MeasureTheory

variable {n : ℕ} {a r : ℝ} {T : Rig}

theorem Pixels.label_cut (p : Pixels n) {f : Segment r → ℝ} (hf : Monotone f)
    (hr : 0 < r) (ha : a ≠ 0) (i : Fin (n+1)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ OrdConnected E ∧
      ∀ ν : FiniteMeasure (Segment r), p.tally ν f i =
        trace ν (fun x => if a*x ∈ E then 1 else 0) := by
  have hh : -r ≤ r := neg_le_self hr.le
  let g := f ∘ projIcc (-r) r hh
  have hg : Monotone g := hf.comp (monotone_projIcc hh)
  let d (x : ℝ) := x/a
  let E := (g ∘ d) ⁻¹' {y | p.code y = i}
  have hm : MeasurableSet E := measurableSet_eq_fun
    (p.legal.comp (hg.measurable.comp (measurable_id.div_const a))) measurable_const
  refine ⟨E,hm,?_,?_⟩
  · rcases ha.lt_or_gt with h|h
    · exact (p.cuts i).preimage_anti (hg.comp_antitone (show Antitone d from
        fun _ _ hxy => div_le_div_of_nonpos_of_le h.le hxy))
    exact (p.cuts i).preimage_mono (hg.comp (show Monotone d from
      fun _ _ hxy => div_le_div_of_nonneg_right hxy h.le))
  intro ν
  let I := {z : Segment r | p.code (f z) = i}
  have hi : MeasurableSet I := measurableSet_eq_fun (p.legal.comp hf.measurable) measurable_const
  have he (z : Segment r) : (if a*z.val ∈ E then (1:ℝ) else 0) = I.indicator (fun _ => 1) z := by
    have hu : a*z.val ∈ E ↔ z ∈ I := by
      change p.code (f (projIcc _ _ hh (a*z.val/a))) = i ↔ p.code (f z) = i
      rw [mul_div_cancel_left₀ _ ha,projIcc_val]
    simp only [Set.indicator,hu]
  unfold trace
  simp_rw [he]
  rw [integral_indicator_const 1 hi,smul_eq_mul,mul_one]
  rfl

theorem Rig.plate_cut (hr : T.ready) {σ : ℝ} (hs : |σ| = 1) (p : Pixels n) (i : Fin (n+1)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ OrdConnected E ∧
      ∀ (F : Flux T.c) (μ : Landing T.c), T.exactFace σ F μ →
        p.tally μ Prod.snd i =
          trace (oriented F.plus F.minus σ) (fun y => if σ*T.c.R*y ∈ E then 1 else 0) := by
  obtain ⟨hu,hv⟩ := registered hr hs
  obtain ⟨f,hf,hr',he⟩ := Hardware.ideal_map hu hv (radii hr).2
  have ha : σ*T.c.R ≠ 0 :=
    mul_ne_zero (abs_pos.mp (by rw [hs]; norm_num)) T.c.span.ne'
  obtain ⟨E,hm,hc,ht⟩ := p.label_cut hf T.c.depth ha i
  refine ⟨E,hm,hc,?_⟩
  intro F μ hμ
  have hi : MeasurableSet {z : Segment T.c.Q | p.code (f z) = i} :=
    measurableSet_eq_fun (p.legal.comp hf.measurable) measurable_const
  rw [← ht,Pixels.tally,Pixels.tally,Measure.real,Measure.real,← hμ.1.1,
    Measure.map_apply measurable_fst hi]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hμ.1.2,hμ.2] with z hz hz'
  have hy : z.2 = f z.1 := (Hardware.registration_order hv).injOn
    (hu.2.1 _ _ hz).1 (hu.2.1 _ _ (hr' z.1)).1 (hz'.trans (he z.1).symm)
  change p.code z.2 = i ↔ p.code (f z.1) = i
  rw [hy]

end Fusion.Geometry
