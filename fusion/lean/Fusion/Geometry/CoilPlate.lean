module

public import Fusion.Geometry.ThresholdOrder

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.CoilLine

open Set Filter Topology Real

variable {S : Section} {X : CoilLine} {ℓ δ η U b w I : ℝ}

theorem peak_hardware (hm : 0 < S.M) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (he : X.enclosed S) (hu : 0 < X.U) (hX : X.baseY S = S.M * X.baseX S)
    (hY : X.baseY S ≤ X.baseX S) (hb : 0 < b) (hw : b ≤ w)
    (hc : X.U + S.I + (w+b) < X.baseY S) (p : ℕ) :
    ∃ (D : Hardware) (K V : ℝ), D.ℓ = ℓ ∧ D.C.δ = δ ∧ D.C.η = η ∧ D.P.p = p ∧
      D.P.b = b ∧ D.P.w = w ∧ D.peakRange S X K V ∧
      ∀ k ∈ Ioc 0 K, |X.offset S D.P k| < X.U / 2 := by
  let l := (X.baseY S - (X.U + S.I + (w+b))) / 2
  have hl : 0 < l := half_pos (sub_pos.mpr hc)
  let r := X.baseX S + (X.U + S.I + (w+b)) + 2*l
  let e := S.extreme S.M + S.I + w + b
  let e' := S.L + S.T + S.I + S.M * (S.F+w+b)
  obtain ⟨R,hR⟩ := exists_gt (max δ (max r (e+l)))
  obtain ⟨Q,hQ⟩ := exists_gt (max η (max r (e'+l)))
  obtain ⟨hd,hR⟩ := max_lt_iff.mp hR
  obtain ⟨hq,hQ⟩ := max_lt_iff.mp hQ
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp hQ
  have hR₀ := hδ.trans_lt hd
  let P : Pulse := ⟨p,R,R,b,w,hR₀,hR₀,hb,(hb.trans_le hw).le⟩
  obtain ⟨K₀,hK₀,hoff⟩ := X.offset_control P hX hu
  obtain ⟨D,V,hP,hg,hd',hq',hQ',hpl⟩ :=
    Hardware.mount P S hℓ (δ := δ) ⟨hδ,hd⟩ hη hq
  have h₅ : ∀ᶠ K in 𝓝 (0 : ℝ), K < K₀ := Hardware.at_zero continuous_id (by fun_prop) hK₀
  have h₆ : ∀ᶠ K in 𝓝 (0 : ℝ), K * (D.P.R+D.C.Q) < 1 / 2 :=
    Hardware.at_zero (by fun_prop) (by fun_prop) (by norm_num)
  have h₇ : ∀ᶠ K in 𝓝 (0 : ℝ), D.distortion K < l :=
    Hardware.at_zero (by unfold Hardware.distortion; fun_prop) (by fun_prop)
      (by simpa [Hardware.distortion] using hl)
  obtain ⟨K,hK,hlg,hK',hKR,hΔ⟩ := Hardware.small_positive (hpl.and (h₅.and (h₆.and h₇)))
  obtain ⟨hV,hp⟩ := hlg hK
  have hf : D.bendFits S K := by
    refine ⟨hm,hK,hKR.le,?_,?_⟩
    · rw [Hardware.sourceEnd,hP]
      change e + D.distortion K ≤ R
      linarith
    · rw [Hardware.bendHeight,hP,hQ']
      change e' + D.distortion K ≤ Q
      linarith
  have hs : D.sheltered S X K l := by
    rw [Hardware.sheltered,hP,hQ']
    dsimp only [P]
    have h₈ := mul_le_of_le_one_left (show 0 ≤ w+b by linarith) S.small.le
    have h₉ : X.U + S.I + (w+b) + 2*l = X.baseY S := by unfold l; ring
    unfold r at h₁ h₃
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨D,K,V,hg,hd',hq',by rw [hP],by rw [hP],by rw [hP],
    ⟨hf,hV,hp,he,by rw [hP]; exact hw,l,hl,hs⟩,?_⟩
  intro k hk
  rw [hP]
  exact hoff k ⟨hk.1,hk.2.trans hK'.le⟩

end Fusion.Geometry.CoilLine
