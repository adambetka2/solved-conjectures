module

public import Fusion.Geometry.FrameMap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory

variable {T : Rig} {c : Cell} {F G : Flux c} {q r s : Frame}
    {f g : Bank} {M H ε ρ σ x y : ℝ} {L : NNReal}

variable {A : Camera T.c} {U : Flux T.c}

theorem exact_frame_plate (hr : T.ready) (hs : |σ| = 1) {μ : Landing T.c}
    (hm : T.exactFace σ U μ) :
    let a : Survey := ⟨T.E.B,T.E.B,0⟩
    μ.map (fun z => a.reading T.D T.K T.V σ z.2) =
      (oriented U.plus U.minus σ).map (fun z => σ*T.c.R*z.val) := by
  intro a
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_map]
  rw [← hm.1.1,Measure.map_map (label_map _) measurable_fst]
  exact Measure.map_congr (Rig.exact_coordinate hr hs hm)

theorem exact_frame (hr : T.ready) (hp : T.exactCamera U A) :
    image T U A = ideal U := by
  have h₁ := exact_frame_plate hr abs_one hp.2.2.1
  have h₂ := exact_frame_plate hr (by norm_num : |(-1:ℝ)| = 1) hp.2.2.2
  norm_num [oriented] at h₁ h₂
  simp only [image,ideal,hp.1,hp.2.1,id_eq,h₁,h₂,neg_mul]

def readPlate (T : Rig) (P : Camera T.c) (σ : ℝ) (z : Segment T.c.Q × ℝ) : ℝ :=
  P.survey.reading T.D T.K T.V σ (P.read σ z.2)

def incoming (c : Cell) (σ : ℝ) (z : Segment c.Q × ℝ) : ℝ := σ*c.R*z.1.val

theorem incoming_measurable (c : Cell) (σ : ℝ) : Measurable (incoming c σ) :=
  (label_map (σ*c.R)).comp measurable_fst

structure Quality (T : Rig) (P : Camera T.c) (F : Flux T.c)
    (μ : Landing T.c) (σ t : ℝ) : Prop where
  accuracy : 0 ≤ t
  legal : Measurable (readPlate T P σ)
  marginal : Measure.map Prod.fst (μ : Measure (Segment T.c.Q × ℝ)) = ↑(oriented F.plus F.minus σ)
  close : ∀ᵐ z ∂(μ : Measure (Segment T.c.Q × ℝ)),
    |readPlate T P σ z-incoming T.c σ z| ≤ t

theorem plate_quality (hr : T.ready) (hs : |σ| = 1) (ha : A.survey.valid T.S T.K)
    (hb : A.survey.actual = T.E.B) {μ : Landing T.c} (hm : T.D.lands T.V T.E.B σ U μ)
    (ht : 0 ≤ x ∧ A.survey.bound T.D T.S T.K T.V σ ≤ x ∧ Measurable (A.read σ) ∧
      ∀ y, |A.read σ y-y| ≤ A.survey.tolerance) :
    Quality T A U μ σ x := by
  obtain ⟨hl,_,hy⟩ := plate_reading T.D T.S T.K T.V hr.2.1 hr.2.2.1 A.survey ha σ hs
  refine ⟨ht.1,hl.measurable.comp (ht.2.2.1.comp measurable_snd),hm.1,?_⟩
  rw [hb] at hy
  filter_upwards [hm.2] with z hz
  unfold incoming
  rw [(Rig.radii hr).1]
  exact (hy z.1 z.2 _ hz (ht.2.2.2 _)).trans ht.2.1

theorem qualities (hr : T.ready) (hp : calibrated T U A ρ) :
    ∃ a b : ℝ, load U.plus*a+load U.minus*b ≤ ρ ∧
      Quality T A U A.up 1 a ∧ Quality T A U A.down (-1) b := by
  obtain ⟨ha,hb,hu,hv,t,ht,hg⟩ := hp
  exact ⟨t 1,t (-1),ht,plate_quality hr abs_one ha hb hu (hg _ abs_one),
    plate_quality hr (by norm_num) ha hb hv (hg _ (by norm_num))⟩

variable {μ : Landing T.c}

theorem Quality.load_eq (ha : Quality T A U μ σ x) :
    load μ = load (oriented U.plus U.minus σ) := by
  rw [load,load,Measure.real,Measure.real,← ha.marginal,
    Measure.map_apply measurable_fst MeasurableSet.univ]
  rfl

theorem Quality.cost (ha : Quality T A U μ σ x) {f : ℝ → ℝ} (hf : Measurable f)
    (hm : ∀ t, |f t| ≤ M) (hg : load (oriented U.plus U.minus σ)*x = 0 ∨ LipschitzWith L f) :
    |(∫ y, f y ∂((μ.map (readPlate T A σ)) : Measure ℝ))-
      ∫ y, f y ∂(((oriented U.plus U.minus σ).map
        (fun z => σ*T.c.R*z.val)) : Measure ℝ)| ≤ (L:ℝ)*(load (oriented U.plus U.minus σ)*x) := by
  rw [FiniteMeasure.toMeasure_map,FiniteMeasure.toMeasure_map,
    integral_map ha.legal.aemeasurable hf.aestronglyMeasurable,← ha.marginal,
    Measure.map_map (label_map _) measurable_fst,
    show (fun z : Segment T.c.Q => σ*T.c.R*z.val) ∘ (Prod.fst : Segment T.c.Q × ℝ → Segment T.c.Q) =
      incoming T.c σ from rfl,integral_map (incoming_measurable T.c σ).aemeasurable hf.aestronglyMeasurable,← ha.load_eq]
  rw [← ha.load_eq] at hg
  rcases hg with hv|hv
  · rw [hv,mul_zero,abs_nonpos_iff,sub_eq_zero]
    rcases mul_eq_zero.mp hv with hn|hn
    · have hμ : (μ : Measure (Segment T.c.Q × ℝ)) = 0 := by
        apply Measure.measure_univ_eq_zero.mp
        exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hn
      simp [hμ]
    apply integral_congr_ae
    filter_upwards [ha.close] with z hz
    rw [hn,abs_nonpos_iff,sub_eq_zero] at hz
    exact congrArg f hz
  have int {a : Segment T.c.Q × ℝ → ℝ} (h : Measurable a) :
      Integrable (fun z => f (a z)) (μ : Measure (Segment T.c.Q × ℝ)) :=
    (integrable_const M).mono' (hf.comp h).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (hm _))
  rw [← integral_sub (int ha.legal) (int (incoming_measurable _ _)),← Real.norm_eq_abs,
    mul_comm (load μ),← mul_assoc]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ha.close] with z hz
  have hi := hv.dist_le_mul (readPlate T A σ z) (incoming T.c σ z)
  rw [Real.dist_eq,Real.dist_eq] at hi
  exact (Real.norm_eq_abs _).le.trans (hi.trans (mul_le_mul_of_nonneg_left hz L.coe_nonneg))

theorem image_unit (hr : T.ready) (ht : U.total = 1) (hp : calibrated T U A ρ) :
    unit (image T U A) := by
  obtain ⟨_,_,_,ha,hb⟩ := qualities hr hp
  change load (A.up.map (readPlate T A 1)) + load (A.down.map (readPlate T A (-1))) +
    load (U.high.map (fun x => T.c.Q*x.val)) + load (U.low.map (fun x => -T.c.Q*x.val)) = 1
  rw [mapped_load _ ha.legal,mapped_load _ hb.legal,ha.load_eq,hb.load_eq,
    mapped_load _ (label_map _),mapped_load _ (label_map _)]
  norm_num [oriented,add_assoc]
  simpa only [Flux.total,Flux.escape,add_assoc] using ht

theorem image_cost (hr : T.ready) (hp : calibrated T U A ρ)
    (hf : bounded f M) (hg : ρ = 0 ∨ sensitive f L) :
    |tally (image T U A) f-tally (ideal U) f| ≤ (L:ℝ)*ρ := by
  obtain ⟨a,b,he,ha,hb⟩ := qualities hr hp
  obtain ⟨hp',hm',_,_,hh,hj,_⟩ := hf
  have hn := mul_nonneg (load_nonneg U.minus) hb.accuracy
  have ht := mul_nonneg (load_nonneg U.plus) ha.accuracy
  have hu : load (oriented U.plus U.minus 1)*a = 0 ∨ LipschitzWith L f.plus := by
    rcases hg with hv|hv
    · left
      rw [oriented,ite_eq_left rfl]
      linarith only [hn,ht,he,hv]
    exact Or.inr hv.1
  have hv : load (oriented U.plus U.minus (-1))*b = 0 ∨ LipschitzWith L f.minus := by
    rcases hg with hw|hw
    · left
      rw [oriented,ite_eq_right (by norm_num)]
      linarith only [hn,ht,he,hw]
    exact Or.inr hw.2.1
  have h₁ := ha.cost hp' hh hu
  have h₂ := hb.cost hm' hj hv
  simp only [oriented,ite_true,one_mul] at h₁
  rw [oriented,ite_eq_right (by norm_num),neg_one_mul] at h₂
  simp only [tally,image]
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans
    ((mul_add _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left he L.coe_nonneg))

end Fusion.Geometry.Imaging
