module

public import Fusion.Transport.BandEdges

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Geometry Island

variable {S : Cell} {F : Flux S} {k θ Θ ρ σ δ : ℝ}

theorem Island.window_estimate (ha : Island.admissible S k θ) (ht : θ ≤ Θ)
    (hs : F.curvedSteady k θ) (hρ : 0 < ρ) (hb : σ = 1 ∨ σ = -1)
    (α β : ℝ) (hδ : 0 < δ) :
    |trace (oriented F.plus F.minus σ) (window α β δ) -
      predicted S k θ σ (labelWindow S.R σ α β δ)| ≤
      S.curvedLabels k ρ + S.curvedCorners k ρ + stripCharge S.R S.Q Θ ρ*(1+S.Q/δ)^2*S.a^2 := by
  have he := mark_estimate ha ht hs hρ hb hδ (label_smooth S.R σ α β δ)
    (fun _ => window_range _ _ _ _) (label_rates S.span hb hδ α β)
  have hh : (fun y => labelWindow S.R σ α β δ (σ*S.R*y)) = window α β δ := by
    funext y
    rw [labelWindow,show σ*(σ*S.R*y)/S.R = y by
      have hp := S.span
      rcases hb with rfl | rfl <;> field_simp]
  rwa [hh] at he

theorem Flux.band_estimate (ha : Island.admissible S k θ) (ht : θ ≤ Θ)
    (hs : F.curvedSteady k θ) (hρ : 0 < ρ) (hb : σ = 1 ∨ σ = -1)
    (α β : ℝ) (hδ : 0 < δ) :
    let e := S.curvedLabels k ρ + S.curvedCorners k ρ + stripCharge S.R S.Q Θ ρ*(1+S.Q/δ)^2*S.a^2
    S.bentBand k θ σ (α+δ) (β-δ) - e ≤ F.openBand σ α β ∧
    F.openBand σ α β ≤ F.closedBand σ α β ∧
    F.closedBand σ α β ≤ S.bentBand k θ σ (α-δ) (β+δ) + e := by
  have hl := F.open_lower σ α β (Island.window_smooth α β δ).continuous
    (fun _ => (window_range _ _ _ _).2) (fun _ => window_out hδ)
  have hu := F.closed_upper σ α β (Island.window_smooth (α-δ) (β+δ) δ).continuous
    (fun _ => (window_range _ _ _ _).1) (fun _ h h' => window_full hδ (by linarith) (by linarith))
  have hd := (abs_le.mp (window_estimate ha ht hs hρ hb α β hδ)).1
  have he := (abs_le.mp (window_estimate ha ht hs hρ hb (α-δ) (β+δ) hδ)).2
  have hf := (strip_compare ha (branch_sign hb) α β hδ).1
  have hg := (strip_compare ha (branch_sign hb) (α-δ) (β+δ) hδ).2
  refine ⟨le_trans ?_ hl,F.band_mono _ _ _,hu.trans ?_⟩
  · linarith only [hf,hd]
  · linarith only [he,hg]

theorem band_bounds : BandTarget := by
  intro R Q Θ ρ _ _ _ hρ _
  refine ⟨stripCharge R Q Θ ρ,strip_nonnegative R Q Θ hρ,?_⟩
  intro S F k θ hr hq ha ht hs σ hb α β δ hδ
  subst R Q
  exact F.band_estimate ha ht hs hρ hb α β hδ

end Fusion.Transport
