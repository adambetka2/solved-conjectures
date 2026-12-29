module

public import Fusion.Geometry.FirstReturn
public import Fusion.Geometry.Registration

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport MeasureTheory

variable {K V s α β : ℝ} {S : Section} {D : Hardware} {B : Magnet} {c : Cell}
    {F : Flux c} {μ : Landing c}

theorem registration_order (hr : D.registered S K V B s) :
    StrictMonoOn (B.register D.C.D D.P.R s) (D.slab K V B s) := by
  intro y hy z hz hyz
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos hr.1 (sub_pos.mpr hyz))
    (hr.2.2 y hy z hz hyz.le).1)

theorem ideal_contact (hr : D.receives K V B s) {z : ℝ} (hz : |z| ≤ D.C.Q) :
    ∃ y, D.reaches V B s z y ∧ B.register D.C.D D.P.R s y = z := by
  obtain ⟨hl, v, hv, he⟩ := hr.2.2 z hz
  exact ⟨_,⟨_,_,v,hl,div_one z,hv,rfl⟩,he⟩

theorem ideal_map (hr : D.receives K V B s) (hm : D.registered S K V B s)
    (hq : c.Q = D.C.Q) :
    ∃ f : Segment c.Q → ℝ, Monotone f ∧ (∀ z, D.reaches V B s z.val (f z)) ∧
      ∀ z, B.register D.C.D D.P.R s (f z) = z.val := by
  have he (z : Segment c.Q) : ∃ y, D.reaches V B s z.val y ∧
      B.register D.C.D D.P.R s y = z.val :=
    ideal_contact hr (by rw [← hq]; exact abs_le.mpr z.property)
  choose f hf hg using he
  have hmo : Monotone f := by
    intro x y hxy
    by_contra! h
    have hu := registration_order hm (hr.2.1 _ _ (hf y)).1 (hr.2.1 _ _ (hf x)).1 h
    rw [hg,hg] at hu
    exact (not_lt.mpr hxy) hu
  exact ⟨f,hmo,hf,hg⟩

theorem exact_landing (hr : D.receives K V B s) (hm : D.registered S K V B s)
    (F : Flux c) (hq : c.Q = D.C.Q) :
    ∃ μ, D.lands V B s F μ ∧ ∀ᵐ z ∂(μ : Measure (Segment c.Q × ℝ)),
      B.register D.C.D D.P.R s z.2 = z.1.val := by
  obtain ⟨f,hmo,hf,hg⟩ := ideal_map hr hm hq
  let g (z : Segment c.Q) := (z,f z)
  have hme : Measurable g := measurable_id.prodMk hmo.measurable
  let ν := oriented F.plus F.minus s
  have ha : ∀ᵐ z ∂Measure.map g (ν : Measure (Segment c.Q)), z.2 = f z.1 :=
    (ae_map_iff hme.aemeasurable (measurableSet_eq_fun measurable_snd
      (hmo.measurable.comp measurable_fst))).mpr (ae_of_all _ fun _ => rfl)
  refine ⟨ν.map g,⟨?_,?_⟩,?_⟩
  · rw [FiniteMeasure.toMeasure_map,Measure.map_map measurable_fst hme]
    exact Measure.map_id
  · rw [FiniteMeasure.toMeasure_map]
    exact ha.mono fun z hz => by rw [hz]; exact hf z.1
  · rw [FiniteMeasure.toMeasure_map]
    exact ha.mono fun z hz => by rw [hz]; exact hg z.1

theorem landing_exists (hr : D.receives K V B s) (hm : D.registered S K V B s)
    (F : Flux c) (hq : c.Q = D.C.Q) : ∃ μ, D.lands V B s F μ := by
  obtain ⟨μ,hμ,_⟩ := exact_landing hr hm F hq
  exact ⟨μ,hμ⟩

theorem landing_lower (hr : D.receives K V B s) (hm : D.registered S K V B s)
    (hμ : D.lands V B s F μ) (ha : α ∈ D.slab K V B s) (hb : β ∈ D.slab K V B s) :
    F.openBand s (B.register D.C.D D.P.R s α + D.labelError V)
      (B.register D.C.D D.P.R s β - D.labelError V) ≤ openMass μ α β := by
  let ψ := B.register D.C.D D.P.R s
  have hme : MeasurableSet {z : Segment c.Q | ψ α + D.labelError V < z.val ∧
      z.val < ψ β - D.labelError V} :=
    (measurableSet_lt measurable_const measurable_subtypeVal).inter
      (measurableSet_lt measurable_subtypeVal measurable_const)
  unfold Flux.openBand openMass Measure.real
  rw [← hμ.1,Measure.map_apply measurable_fst hme]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hμ.2] with z hz
  obtain ⟨h₁,_,h₂⟩ := hr.2.1 _ _ hz
  have hh := registration_order hm
  intro h
  change ψ α + D.labelError V < z.1.val ∧ z.1.val < ψ β - D.labelError V at h
  change |ψ z.2 - z.1.val| ≤ D.labelError V at h₂
  exact ⟨(hh.lt_iff_lt ha h₁).mp (by change ψ α < ψ z.2; linarith [abs_le.mp h₂]),
    (hh.lt_iff_lt h₁ hb).mp (by change ψ z.2 < ψ β; linarith [abs_le.mp h₂])⟩

theorem landing_upper (hr : D.receives K V B s) (hm : D.registered S K V B s)
    (hμ : D.lands V B s F μ) (ha : α ∈ D.slab K V B s) (hb : β ∈ D.slab K V B s) :
    closedMass μ α β ≤ F.closedBand s (B.register D.C.D D.P.R s α - D.labelError V)
      (B.register D.C.D D.P.R s β + D.labelError V) := by
  let ψ := B.register D.C.D D.P.R s
  have hme : MeasurableSet {z : Segment c.Q | ψ α - D.labelError V ≤ z.val ∧
      z.val ≤ ψ β + D.labelError V} :=
    (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  unfold Flux.closedBand closedMass Measure.real
  rw [← hμ.1,Measure.map_apply measurable_fst hme]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hμ.2] with z hz
  obtain ⟨h₁,_,h₂⟩ := hr.2.1 _ _ hz
  have hh := (registration_order hm).monotoneOn
  rintro ⟨hl,hu⟩
  have he : ψ α ≤ ψ z.2 := hh ha h₁ hl
  have hf : ψ z.2 ≤ ψ β := hh h₁ hb hu
  change |ψ z.2 - z.1.val| ≤ D.labelError V at h₂
  change ψ α - D.labelError V ≤ z.1.val ∧ z.1.val ≤ ψ β + D.labelError V
  exact ⟨by linarith [abs_le.mp h₂],by linarith [abs_le.mp h₂]⟩

end Fusion.Geometry.Hardware
