module

public import Fusion.Geometry.PeakLanding
public import Mathlib.Topology.UnitInterval

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport MeasureTheory

variable {S : Section} {D : Hardware} {B : Magnet} {X : CoilLine} {K V k ξ u σ h : ℝ}
    {c : Cell} {F : Flux c} {μ : Landing c}

theorem register_bounds (hm : D.registered S K V B σ) {y z : ℝ}
    (hy : y ∈ D.slab K V B σ) (hz : z ∈ D.slab K V B σ) :
    let ψ := B.register D.C.D D.P.R σ
    D.lowerSlope S K V * |y-z| ≤ |ψ y - ψ z| ∧ |ψ y - ψ z| ≤ D.upperSlope S K V * |y-z| := by
  dsimp only
  rcases le_total z y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr
      ((registration_order hm).monotoneOn hz hy h))]
    exact hm.2.2 z hz y hy h
  rw [abs_sub_comm,abs_sub_comm _ (B.register D.C.D D.P.R σ z),
    abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr ((registration_order hm).monotoneOn hy hz h))]
  exact hm.2.2 y hy z hz h

theorem spot_arrival (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) (hσ : σ = 1 ∨ σ = -1) (hμ : D.resolved S X K V k ξ u h σ F μ)
    {z : ℝ} (hz : |z| ≤ D.C.Q) :
    let H := D.lowerSlope S K V * h / 2
    ∃ y, |y| ≤ D.C.B ∧ F.openBand σ (z-H) (z+H) ≤ openMass μ (y-h) (y+h) := by
  let H := D.lowerSlope S K V * h / 2
  obtain ⟨hw,hm⟩ := peak_arrival hr hk hξ hu hσ
  obtain ⟨y,hy,he⟩ := ideal_contact hw hz
  obtain ⟨hs,hb,_⟩ := hw.2.1 _ _ hy
  let ψ := (X.magnet S k ξ u).register D.C.D D.P.R σ
  have hme : MeasurableSet {q : Segment c.Q | z-H < q.val ∧ q.val < z+H} :=
    (measurableSet_lt measurable_const measurable_subtypeVal).inter
      (measurableSet_lt measurable_subtypeVal measurable_const)
  refine ⟨y,hb,?_⟩
  unfold Flux.openBand openMass Measure.real
  rw [← hμ.1.1,Measure.map_apply measurable_fst hme]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hμ.1.2,hμ.2] with p hp ha
  intro hi
  change z-H < p.1.val ∧ p.1.val < z+H at hi
  have h₁ : |p.1.val-z| < H := abs_lt.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have h₂ : D.lowerSlope S K V * |p.2-y| ≤ |ψ p.2-z| := by
    rw [← he]
    exact (register_bounds hm (hw.2.1 _ _ hp).1 hs).1
  have h₃ : |ψ p.2 - z| < H + H := (abs_sub_le _ p.1.val _).trans_lt (add_lt_add_of_le_of_lt ha h₁)
  have h₄ : |p.2-y| < h := by
    apply (mul_lt_mul_iff_right₀ hm.1).mp
    unfold H at h₃
    linarith
  exact ⟨by linarith [(abs_lt.mp h₄).1], by linarith [(abs_lt.mp h₄).2]⟩

theorem window_arrival (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hμ : D.resolved S X K V k ξ u h σ F μ) (y : ℝ) :
    let H := 2 * D.upperSlope S K V * h
    ∃ z, closedMass μ (y-h) (y+h) ≤ F.closedBand σ (z-H) (z+H) := by
  let H := 2 * D.upperSlope S K V * h
  obtain ⟨hw,hm⟩ := peak_arrival hr hk hξ hu hσ
  let B := X.magnet S k ξ u
  let ψ := B.register D.C.D D.P.R σ
  obtain ⟨e,he,_⟩ := ideal_contact hw (z := 0) (by rw [abs_zero]; exact D.depth.le)
  have he' := (hw.2.1 _ _ he).1
  let l := B.center D.C.D σ - D.stripHeight K V
  let r := B.center D.C.D σ + D.stripHeight K V
  have hlr : l ≤ r := he'.1.trans he'.2
  let y' := projIcc l r hlr y
  let z := ψ y'.val
  have hme : MeasurableSet {q : Segment c.Q | z-H ≤ q.val ∧ q.val ≤ z+H} :=
    (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  refine ⟨z,?_⟩
  unfold closedMass Flux.closedBand Measure.real
  rw [← hμ.1.1,Measure.map_apply measurable_fst hme]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hμ.1.2,hμ.2] with p hp ha
  intro hi
  change y-h ≤ p.2 ∧ p.2 ≤ y+h at hi
  have hs : p.2 ∈ Icc l r := (hw.2.1 _ _ hp).1
  have ht := Set.abs_projIcc_sub_projIcc (c := p.2) (d := y) hlr
  rw [projIcc_of_mem hlr hs] at ht
  have hd : |p.2-y'.val| ≤ h := ht.trans (abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩)
  obtain ⟨hl,hu'⟩ := peak_slope hr
  have hm' : |ψ p.2-z| ≤ D.upperSlope S K V * h :=
    (register_bounds hm hs y'.property).2.trans (mul_le_mul_of_nonneg_left hd (hl.le.trans hu'))
  have hx : |p.1.val - ψ p.2| ≤ D.lowerSlope S K V * h / 2 := by rw [abs_sub_comm]; exact ha
  have hf : |p.1.val-z| ≤ H := by
    refine (abs_sub_le _ (ψ p.2) _).trans ((add_le_add hx hm').trans ?_)
    unfold H
    linarith [mul_le_mul_of_nonneg_right hu' hh.le,mul_nonneg hl.le hh.le]
  change z-H ≤ p.1.val ∧ p.1.val ≤ z+H
  exact ⟨by linarith [(abs_le.mp hf).1], by linarith [(abs_le.mp hf).2]⟩

end Fusion.Geometry.Hardware
