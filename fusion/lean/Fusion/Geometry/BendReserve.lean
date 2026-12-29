module

public import Fusion.Geometry.PlateReserve
public import Fusion.Geometry.OddsFloor
public import Fusion.Geometry.Sizing

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Filter Topology Real

variable {S : Section} {P : Pulse} {ℓ δ η K₀ τ : ℝ}

theorem bend_reserve (hm : 0 < S.M) (hT : 0 < S.T)
    (hy : S.T + S.I + S.M * (S.F + S.M * S.T) < S.L)
    (hr : S.extreme S.M + S.I + S.M * S.T ≤ P.R) (hℓ : 0 < ℓ) (hδ : δ ∈ Ico 0 P.R)
    (hη : 0 ≤ η) (hb : P.b = S.M * S.T / 2) (hw : 0 < P.w) (hw' : 8 * P.w ≤ P.b)
    (ht : 0 < τ) (ht' : τ ≤ 1 / 64) (hc : 0 < K₀) :
    ∃ (D : Hardware) (K V : ℝ), D.P = P ∧ D.ℓ = ℓ ∧ D.C.δ = δ ∧ D.C.η = η ∧
      K ≤ K₀ ∧ D.bendFits S K ∧ D.legFits S K V ∧ D.planeError S K V < D.planeDistance S ∧
      D.distortion K < P.w ∧ D.farFloor S K P.w (1 - 2*τ) (1 - 4*τ) := by
  let Y := S.L + S.T + S.I + S.M * (S.F + P.w + P.b)
  obtain ⟨Q,hq,hu,hv⟩ := upper_aperture (Y + P.w) (1 - 2*τ) P.R ℓ S.M P.w η (by linarith)
  obtain ⟨D,V,hd,hℓ',hδ',hη',hq',hpl⟩ := mount P S hℓ hδ hη hq
  have hf : 0 < D.bendFloor S := by
    rw [bendFloor,hd]
    linarith [mul_le_mul_of_nonneg_left (show S.F + P.w + P.b ≤ S.F + S.M * S.T by linarith) hm.le]
  have he : ∀ᶠ K in 𝓝 (0 : ℝ), K * (D.P.R + D.C.Q) < 1 / 2 :=
    at_zero (by fun_prop) (by fun_prop) (by norm_num)
  have hl : ∀ᶠ K in 𝓝 (0 : ℝ), K < K₀ := at_zero continuous_id (by fun_prop) hc
  have hz : ∀ᶠ K in 𝓝 (0 : ℝ), D.distortion K < min P.w (D.bendFloor S) :=
    at_zero (by unfold distortion; fun_prop) (by fun_prop) (by simpa [distortion] using lt_min hw hf)
  obtain ⟨K,hK,hlg,he',hc',hz'⟩ := small_positive (hpl.and (he.and (hl.and hz)))
  obtain ⟨hV,hp⟩ := hlg hK
  obtain ⟨hdw,hdf⟩ := lt_min_iff.mp hz'
  have hy' : D.bendHeight S = Y := by rw [bendHeight,hd]
  have hlw := add_lt_add_right hdw Y
  have hY : D.bendHeight S + D.distortion K < D.C.Q := by rw [hy',hq']; exact hlw.trans hu
  have hX : D.sourceEnd S + D.distortion K ≤ D.P.R := by
    rw [sourceEnd,hd]
    linarith
  have h₀ : 1 - 2 * τ ∈ Ioc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hQ : 0 < D.C.Q := D.C.shrinking.trans_lt D.C.margin
  obtain ⟨h₁,_,h₂⟩ := ceiling_square (k := K) ⟨hK, le_rfl⟩ he'.le D.P.span hQ
  refine ⟨D,K,V,hd,hℓ',hδ',hη',hc'.le,⟨hm,hK,he'.le,hX,hY.le⟩,hV,hp,hdw,
    hdf,hY,hw,h₀,⟨by linarith,by linarith⟩,?_,?_⟩
  · rw [hy',hq',hd,hℓ']
    have hpos : 0 ≤ Y + D.distortion K := by
      have := S.normal
      have := S.lever
      have := S.reach
      have := P.width
      have := D.P.span
      unfold Y distortion
      positivity
    exact hv.trans (sub_le_sub_left (pow_le_pow_left₀ hpos hlw.le 2) _)
  · apply le_trans _ (odds_lower h₁ h₂ le_rfl h₀)
    rw [le_div_iff₀ (by linarith : 0 < 1 - 1 / 4 * (1 - 2 * τ))]
    nlinarith

end Fusion.Geometry.Hardware
