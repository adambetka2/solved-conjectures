module

public import Fusion.Geometry.ScanDistance
public import Fusion.Geometry.PooledPower
public import Fusion.Transport.FaceReadings

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

theorem plate_scan : PlateScanTarget := by
  intro W n Ω ε hw hΩ hε
  let δ := ε / (4*((n:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨hr,hq,hθ,hmax,hl,hm,hw'⟩ := hw
  obtain ⟨B,hB,h⟩ := separate_report W.R W.Q W.Θ Ω W.aMax W.l W.m₀ W.w₀ δ
    hr hq hθ hΩ hmax hl hm hw' hd
  have he (Z : Query W n) : ∃ q, Z.reference B q := by
    obtain ⟨F,P,hf,hp⟩ := Rig.physical_record Z.covered.1 Z.sign hB.le 0
    exact ⟨Z.record F P,Z.record_unit hf hp,F,P,hf,hp,rfl⟩
  choose r h0 using he
  refine ⟨B,hB,r,?_,fun β _ g => opposite_error hΩ (g β r),fun ω hω => by simpa using hω⟩
  intro Z
  refine ⟨h0 Z,?_⟩
  intro β ω hb hω
  obtain ⟨ht,hR,hQ,hΘ,hA,hp,hm',hw⟩ := Z.covered
  have hb' := hB.le.trans hb
  refine ⟨Rig.physical_record ht Z.sign hb' ω,?_⟩
  intro G Q hg hq'
  obtain ⟨F,P,hf,hp',heq⟩ := (h0 Z).2
  have hf' := Rig.turning ht Z.sign hB.le (by simpa using hΩ : |(0:ℝ)| ≤ Ω) hf
  have hg' := Rig.turning ht Z.sign hb' hω hg
  have hh := h _ F G _ _ _ _ _ _ _ hR hQ hA (Rig.admissible ht) hΘ hp hm'
    (Rig.tilt ht).2 hw hf' hg' le_rfl hb
  rw [heq]
  exact (Z.record_distance hh hp' hq').trans_eq (mul_div_cancel₀ _ (by positivity))

end Fusion.Geometry
