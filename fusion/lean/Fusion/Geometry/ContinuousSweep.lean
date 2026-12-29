module

public import Fusion.Geometry.PowerMargin
public import Fusion.Geometry.SampleCommand

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport Diagnostic

namespace Hardware

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ν I J d b : ℝ} {Y : Type} {O : Diagnostic Y}

theorem sweep_near (t : ℝ) {u : ℝ → ℝ} (hu : waveform X I u) :
    ∃ ξ, |ξ| ≤ X.U ∧ |u ξ-ξ-t| ≤ max 0 (I-X.U+|t|) := by
  let w := fun x => u x-x-t
  let b := max 0 (I-X.U+|t|)
  have hh : I-X.U+|t| ≤ b := le_max_right _ _
  have hx : |-X.U| ≤ X.U := by rw [abs_neg,abs_of_nonneg X.size]
  have hy : |X.U| ≤ X.U := (abs_of_nonneg X.size).le
  have ha : -b ≤ w (-X.U) := by
    unfold w
    linarith [(abs_le.mp (hu.2 _ hx)).1,le_abs_self t]
  have hb : w X.U ≤ b := by
    unfold w
    linarith [(abs_le.mp (hu.2 _ hy)).2,neg_le_abs t]
  have hn : 0 ≤ b := le_max_left _ _
  by_cases h : w (-X.U) ≤ b
  · exact ⟨_,hx,abs_le.mpr ⟨ha,h⟩⟩
  by_cases h' : -b ≤ w X.U
  · exact ⟨_,hy,abs_le.mpr ⟨h',hb⟩⟩
  have hc : ContinuousOn w (Icc (-X.U) X.U) :=
    (hu.1.sub continuousOn_id).sub continuousOn_const
  obtain ⟨ξ,hξ,he⟩ := intermediate_value_Icc' (neg_le_self X.size) hc
    (show (0:ℝ) ∈ Icc (w X.U) (w (-X.U)) from ⟨by linarith, by linarith⟩)
  exact ⟨ξ,abs_le.mpr hξ,show |w ξ| ≤ b by rw [he,abs_zero]; exact hn⟩

theorem sweep_full (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    (hi : I ∈ Icc 0 S.I) (hp : D.sweepPass S X k I) :
    D.sweepCommand S X K V k ν I := by
  obtain ⟨H,C,h₀,hH,hC,hh,ht⟩ := cool_margin hr hk hν hp
  have hu := (reverse_size hi.1 (X.offset S D.P k)).le
  refine ⟨H,C,h₀,hH,hC,hh,?_⟩
  intro h hw a ha ζ hζ hₐ
  exact ⟨⟨continuousOn_const,fun _ _ => hu⟩,fun ξ hξ =>
    ht h hw a ha ζ hζ hₐ ξ _ hξ (hu.trans hi.2) (fixed_margin hi.1 hξ _)⟩

theorem sweep_failure (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    (hi : I ∈ Icc 0 S.I) (hp : ¬ D.sweepPass S X k I) :
    D.sweepWitness S X K V k ν I := by
  obtain ⟨G,C,h₀,hG,hC,hh,ht⟩ := heat_margin hr hk hν hp
  refine ⟨G,C,h₀,hG,hC,hh,?_⟩
  intro u hu
  obtain ⟨ξ,hξ,hb⟩ := sweep_near (X.offset S D.P k) hu
  refine ⟨ξ,hξ,?_⟩
  intro h hw
  obtain ⟨ε,hε,hl⟩ := ht h hw
  exact hl ξ (u ξ) hξ ((hu.2 ξ hξ).trans hi.2) (hb.trans (le_add_of_nonneg_right hε.le))

theorem sweep_exclusion (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    (hi : I ∈ Icc 0 S.I) (hw : D.sweepWitness S X K V k ν I) :
    ¬D.sweepChoice S X K V k ν I := by
  obtain ⟨G,C,r,hG,hC,hr',ht⟩ := hw
  rintro ⟨H,L,b,hH,hL,hb,hp⟩
  obtain ⟨h,a,hr₀,hb₀,ha,h₁,h₂,he⟩ := collision_scale hG hC hr' hH hL hb
  obtain ⟨u,hu,hc⟩ := hp h hb₀ a ha 0 le_rfl (by simpa using h₂)
  obtain ⟨ξ,hξ,hl⟩ := ht u hu
  exact no_overlap hr hk hν hξ ((hu.2 ξ hξ).trans hi.2) hr₀.1 he
    (hl h hr₀ a ha 0 le_rfl (by simpa using h₁)) (hc _ hξ)

end Hardware

theorem sweep_power : SweepPowerTarget := by
  intro D S X K V hr k hk ν hν I hi
  have hu := Hardware.sweep_full hr hk hν hi
  have hl := Hardware.sweep_failure hr hk hν hi
  refine ⟨⟨fun h => by_contra fun hn => Hardware.sweep_exclusion hr hk hν hi (hl hn) h,?_⟩,hu,hl⟩
  intro hp
  obtain ⟨H,C,h₀,hH,hC,hh,ht⟩ := hu hp
  exact ⟨H,C,h₀,hH,hC,hh,fun h hw a ha ζ hζ hₐ => ⟨_,ht h hw a ha ζ hζ hₐ⟩⟩

end Fusion.Geometry
