module

public import Fusion.Geometry.CoilPlate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

theorem coil_design : CoilDesignTarget := by
  intro m L ℓ δ η p hm hL hℓ hδ hη
  obtain ⟨hm₀,hm₁⟩ := hm
  have hd : 0 < shear m * L := mul_pos (shear_pos hm₀) hL
  have ha : 0 < adjoint m := div_pos (sub_pos.mpr hm₁) (by positivity)
  have hg : 0 < gain m := by unfold gain; positivity
  have hh (U b w I : ℝ) (hw : designWidths m L U b w I) :
      installed m L ℓ δ η p U b w I := by
    obtain ⟨hU,hb,hb',hc,hi⟩ := hw
    have hw₀ := hb.trans_le hb'
    have hI : 0 < I := lt_trans (by positivity) hi
    let X : CoilLine := ⟨0,axial m * L,U,hU.le⟩
    let S : Section := ⟨L,m,adjoint m * U,|axial m * L| + gain m * U,I,hL,hm₀.le,hm₁,
      by positivity,by positivity,hI.le⟩
    have h₁ : X.baseX S = shear m * L := by
      simp only [CoilLine.baseX,Section.demand,S,X,shear,axial]
      field_simp
      ring
    have h₂ : X.baseY S = m * (shear m * L) := by
      simp only [CoilLine.baseY,S,X,shear,axial]
      field_simp
      ring
    have he : X.enclosed S := by simp [CoilLine.enclosed,S,X]
    obtain ⟨D,K,V,h₃,h₄,h₅,h₆,h₇,h₈,hr,ht⟩ := CoilLine.peak_hardware
      (S := S) (X := X) hm₀ hℓ hδ hη he hU (by rw [h₂,h₁])
      (by rw [h₂,h₁]; exact mul_le_of_le_one_left hd.le hm₁.le)
      hb hb' (by rw [h₂]; exact hc) p
    refine ⟨D,S,X,K,V,rfl,rfl,h₃,h₄,h₅,h₆,rfl,h₇,h₈,rfl,rfl,rfl,h₁,h₂,hr,?_⟩
    intro k hk
    exact ⟨ht k hk,fun J hJ => CoilLine.strict_thresholds hr hk (ht k hk)
      (by rw [h₇,h₈]; exact hi) hJ⟩
  let U := m * (shear m * L) / 16
  have hU : 0 < U := by unfold U; positivity
  have hx : designWidths m L U (U/2) (U/2) (4*U) := by
    refine ⟨hU,half_pos hU,le_rfl,?_,?_⟩
    · linarith [show 16*U = m*(shear m*L) by unfold U; ring]
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨hh,U,U/2,U/2,4*U,hx,hh _ _ _ _ hx⟩

end Fusion.Geometry
