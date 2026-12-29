module

public import Fusion.Geometry.PositionError
public import Fusion.Geometry.CalibrationCost
public import Fusion.Geometry.ProbeImage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Camera

open Set MeasureTheory Transport

variable {D : Hardware} {S : Section} {K V σ : ℝ} {c : Cell} {F : Flux c}
  {P : Camera c} {J : Detector} {μ : Landing c}

theorem landed_image (h : D.legFits S K V) (hp : D.planeError S K V < D.planeDistance S)
    (hx : c.R = D.P.R) (hy : c.Q = D.C.Q) (ha : J.A = D.P.R * D.C.Q)
    (hP : P.calibrated D S K V J F) (hs : |σ| = 1) (hm : D.lands V P.survey.actual σ F μ) :
    let ν := oriented F.plus F.minus σ
    let x := J.bins μ (fun z => P.survey.reading D K V σ (P.read σ z.2))
    J.Encloses x 0 (load ν) (fun g => trace ν (fun y => g (σ*c.R*y))) := by
  intro ν x
  let l (z : Segment c.Q) := σ*c.R*z.val
  let t (z : Segment c.Q × ℝ) := P.survey.reading D K V σ (P.read σ z.2)
  have he : Measure.map Prod.fst (μ : Measure (Segment c.Q × ℝ)) = (ν : Measure (Segment c.Q)) :=
    hm.1
  have hn : load ν = load μ := by
    rw [load,load,Measure.real,Measure.real,←he,
      Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl
  have hl (z : Segment c.Q) : |l z| ≤ J.A := by
    rw [show l z = σ*c.R*z.val from rfl,hx,ha,abs_mul,abs_mul,hs,one_mul,abs_of_pos D.P.span]
    exact mul_le_mul_of_nonneg_left ((abs_le.mpr z.property).trans_eq hy) D.P.span.le
  have hf (g : ℝ → ℝ) (hg : ProbeClass J.A g) : Measurable (fun z => g (l z)) :=
    (hg.continuous.comp_continuous (show Continuous l by unfold l; fun_prop)
      (fun z => abs_le.mp (hl z))).measurable
  obtain ⟨hb,hr,hv⟩ := hP.2.2.2 σ hs
  obtain ⟨hc,_,hw⟩ := plate_reading D S K V h hp P.survey hP.1 σ hs
  have ht : Measurable t := hc.measurable.comp (hr.comp measurable_snd)
  have he' : ∀ᵐ z ∂(μ : Measure (Segment c.Q × ℝ)), |t z-l z.1| ≤ J.δ := by
    filter_upwards [hm.2] with z hz
    unfold l
    rw [hx]
    exact (hw z.1 z.2 _ hz (hv z.2)).trans hb
  rw [hn]
  apply (Detector.face_image μ (l := fun z => l z.1) (fun z => hl z.1)
    (fun g hg => (hf g hg).comp (f := Prod.fst) measurable_fst) ht he').transport
  intro g hg
  change _ = ∫ z, g (l z) ∂(ν : Measure (Segment c.Q))
  rw [←he, integral_map measurable_fst.aemeasurable (hf g hg).aestronglyMeasurable]

theorem lid_image {a : ℝ} (ha : J.A = c.R * c.Q) (h : |a| = c.Q)
    (ν : FiniteMeasure (Segment c.R)) (lids : Bool) :
    J.Encloses (if lids then J.bins ν (fun z => a*z.val) else 0)
      (if lids then 0 else load ν) (load ν) (fun g => trace ν (fun y => g (y*a))) := by
  let l (z : Segment c.R) := z.val*a
  have hw (z : Segment c.R) : |l z| ≤ J.A := by
    rw [show l z = z.val*a from rfl,abs_mul,h,ha]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr z.property) c.depth.le
  have hf (g : ℝ → ℝ) (hg : ProbeClass J.A g) : Measurable (fun z => g (l z)) :=
    (hg.continuous.comp_continuous (show Continuous l by unfold l; fun_prop)
      (fun z => abs_le.mp (hw z))).measurable
  cases lids
  · exact Detector.hidden_image ν hw hf
  · refine Detector.face_image ν hw hf (measurable_const.mul measurable_subtypeVal) ?_
    filter_upwards with z
    rw [mul_comm,sub_self,abs_zero]
    exact J.error.1

theorem pooled_image (h : D.legFits S K V) (hp : D.planeError S K V < D.planeDistance S)
    (hx : c.R = D.P.R) (hy : c.Q = D.C.Q) (ha : J.A = D.P.R * D.C.Q)
    (hP : P.calibrated D S K V J F) (lids : Bool) :
    J.Encloses (P.counts D K V J F lids) (if lids then 0 else F.escape)
      F.total (fun g => F.output (fun z => g (z.1*z.2))) := by
  have hw : J.A = c.R*c.Q := by rw [hx,hy,ha]
  have hu := landed_image h hp hx hy ha hP abs_one hP.2.1
  have hv := landed_image h hp hx hy ha hP (by norm_num : |(-1:ℝ)| = 1) hP.2.2.1
  have hh := lid_image hw (abs_of_pos c.depth) F.high lids
  have hl := lid_image hw ((abs_neg _).trans (abs_of_pos c.depth)) F.low lids
  have he := (hu.add hv).add (hh.add hl)
  norm_num [oriented] at he
  cases lids <;>
    simpa [counts,Flux.output,Flux.total,Flux.escape,add_assoc] using he

end Fusion.Geometry.Camera
