module

public import Fusion.Geometry.MovingStrip
public import Fusion.Geometry.CurrentPolicy
public import Fusion.Geometry.SweepPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport Island

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ν I J d b : ℝ} {Y : Type} {O : Diagnostic Y}

theorem cool_margin (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    (hb : D.clears S X k b) :
    D.permitted fun H h a ha ζ => ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
      b ≤ |u-ξ-X.offset S D.P k| → D.below S X K V k ξ u ν h (H*h) a ha ζ := by
  obtain ⟨_,_,_,_,_,_,ht,_⟩ := moving_peak D S X K V hr ν hν
  let f := X.radius S D.P k
  have he : 0 ≤ b-f ∧ (0 < b-f ∨ 0 < D.P.p) := by
    rcases hb with h|⟨hp,h⟩
    · exact ⟨sub_nonneg.mpr h.le,.inl (sub_pos.mpr h)⟩
    · exact ⟨sub_nonneg.mpr h,.inr hp⟩
  obtain ⟨hH,C,h₀,hC,hh,hu⟩ := ht _ he.1 he.2
  refine ⟨_,C,h₀,hH,hC,hh,?_⟩
  intro h hw a ha ζ hζ hₐ ξ u hξ hu' hs
  exact hu k hk ξ u hξ hu' (by rw [add_sub_cancel]; exact hs) h hw a ha ζ hζ hₐ

theorem heat_margin (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    (hb : ¬ D.clears S X k b) :
    ∃ G C h₀ : ℝ, 0 < G ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀,
      ∃ ε : ℝ, 0 < ε ∧ ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
        |u-ξ-X.offset S D.P k| ≤ max 0 b + ε →
          ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → C*(a+D.P.R*ζ) ≤ h →
            D.above S X K V k ξ u ν h G a ha ζ := by
  obtain ⟨_,_,_,_,_,_,_,ht,_⟩ := moving_peak D S X K V hr ν hν
  let f := X.radius S D.P k
  let v := (f-max 0 b)/2
  have hf : 0 < f := (device_radii hr hk).1
  have hu : b ≤ f := not_lt.mp (fun h => hb (Or.inl h))
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (max_le hf.le hu)) (by norm_num)
  have hc : 0 < v ∨ D.P.p = 0 := by
    by_cases hp : D.P.p = 0
    · exact Or.inr hp
    have hh : b < f := not_le.mp (fun h => hb (Or.inr ⟨Nat.pos_of_ne_zero hp,h⟩))
    exact Or.inl (half_pos (sub_pos.mpr (max_lt hf hh)))
  obtain ⟨hG,C,h₀,hC,hh,hl⟩ := ht v hv hc
  refine ⟨_,C,h₀,hG,hC,hh,?_⟩
  intro h hw
  refine ⟨v+D.rim S K V h,?_,?_⟩
  · rcases hc with hw'|hp
    · exact add_pos_of_pos_of_nonneg hw' (rim_nonneg _ _ _ _ _)
    · exact add_pos_of_nonneg_of_pos hv (rim_pos hr hp hw.1)
  intro ξ u hξ hu' hd
  refine hl k hk ξ u hξ hu' h hw ?_
  exact hd.trans_eq (by unfold v f; ring)

theorem no_overlap (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    {ξ u H G h a : ℝ} (hξ : |ξ| ≤ X.U) (hu : |u| ≤ S.I) (hh : 0 < h) {ha : 0 < a}
    (hi : H*h < G*√h) (hl : D.above S X K V k ξ u ν h G a ha 0)
    (hc : D.below S X K V k ξ u ν h (H*h) a ha 0) : False := by
  obtain ⟨⟨c,F,hf,_⟩,_,hs⟩ := operating_flow hr hν hk hξ hu a ha 0 le_rfl
  obtain ⟨μ,hμ⟩ := ((hs c F hf).2 1 (Or.inl rfl) h hh).1
  obtain ⟨z,_,hz⟩ := hl c F hf μ hμ
  have hz' := hc c F hf 1 (Or.inl rfl) μ hμ z
  apply (not_le.mpr hi) (hz.trans (le_trans _ hz'))
  exact MeasureTheory.measureReal_mono fun _ h => ⟨h.1.le,h.2.le⟩

end Fusion.Geometry.Hardware
