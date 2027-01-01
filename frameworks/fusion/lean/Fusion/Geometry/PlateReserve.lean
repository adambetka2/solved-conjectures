module

public import Fusion.Geometry.CurvedFamily

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Filter Topology

theorem at_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
    ∀ᶠ k in 𝓝 (0 : ℝ), f k < g k :=
  hf.continuousAt.eventually_lt hg.continuousAt h

theorem small_positive {p : ℝ → Prop} (h : ∀ᶠ k in 𝓝 (0 : ℝ), p k) :
    ∃ k : ℝ, 0 < k ∧ p k := by
  obtain ⟨ε,he,ht⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2, by positivity, ht ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]
  linarith

theorem mount (P : Pulse) (S : Section) {ℓ δ η Q : ℝ} (hℓ : 0 < ℓ) (hδ : δ ∈ Ico 0 P.R)
    (hη : 0 ≤ η) (hQ : η < Q) :
    ∃ (D : Hardware) (V : ℝ), D.P = P ∧ D.ℓ = ℓ ∧ D.C.δ = δ ∧ D.C.η = η ∧ D.C.Q = Q ∧
      ∀ᶠ K in 𝓝 (0 : ℝ), 0 < K → D.legFits S K V ∧ D.planeError S K V < D.planeDistance S := by
  obtain ⟨d,h⟩ := exists_gt (max 0 (max (P.R + S.M * Q + S.dipoleCap) (S.dipoleCap + 2 * S.M * Q)))
  obtain ⟨hd,h⟩ := max_lt_iff.mp h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  obtain ⟨b,h⟩ := exists_gt (max 0 (S.M * d + S.M * S.F + S.T + S.I + Q))
  obtain ⟨hb,h₃⟩ := max_lt_iff.mp h
  let C : Plate := ⟨d,b,Q,δ,η,hd,hb,hδ.1,hη,hQ⟩
  let D : Hardware := ⟨P,C,ℓ,hℓ,hδ.2⟩
  have hd' : d ≤ D.planeDistance S := by
    change d ≤ (1 + S.M ^ 2) * d
    nlinarith [mul_nonneg (sq_nonneg S.M) hd.le]
  obtain ⟨V,h⟩ := exists_gt (max 1 ((D.planeDistance S + S.dipoleCap + S.M * Q) / (P.R - δ)))
  obtain ⟨hv,hr⟩ := max_lt_iff.mp h
  rw [div_lt_iff₀ (sub_pos.mpr hδ.2)] at hr
  refine ⟨D,V,rfl,rfl,rfl,rfl,rfl,?_⟩
  have hp : ∀ᶠ K in 𝓝 (0 : ℝ), K * D.legRange V < 1 / 2 :=
    at_zero (by fun_prop) (by fun_prop) (by norm_num)
  have he : ∀ᶠ K in 𝓝 (0 : ℝ), P.R + S.M * Q + S.dipoleCap + (1 - S.M) * D.legError K V <
      D.planeDistance S :=
    at_zero (by unfold legError; fun_prop) (by fun_prop) (by simpa [legError] using h₁.trans_le hd')
  have hf : ∀ᶠ K in 𝓝 (0 : ℝ), D.planeDistance S + S.dipoleCap + S.M * Q +
      (1 - S.M) * D.legError K V < (P.R - δ) * V + δ := by
    apply at_zero (by unfold legError; fun_prop) (by fun_prop)
    simp only [legError, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero]
    linarith [hδ.1]
  have hw : ∀ᶠ K in 𝓝 (0 : ℝ), S.M * d + S.M * S.F + S.T + S.I + D.stripHeight K V < b :=
    at_zero (by unfold stripHeight legError; fun_prop) (by fun_prop)
      (by simpa [stripHeight, legError, D, C] using h₃)
  have ha : ∀ᶠ K in 𝓝 (0 : ℝ), D.planeError S K V < D.planeDistance S :=
    at_zero (by unfold planeError phaseLength stripHeight legError; fun_prop) (by fun_prop)
      (by simpa [planeError, stripHeight, legError, D, C] using h₂.trans_le hd')
  filter_upwards [hp,he,hf,hw,ha] with K hK h₀ h₄ h₅ h₆ h₇
  exact ⟨⟨h₇,hv,hK.le,h₀,h₄.le,h₅.le⟩,h₆⟩

end Fusion.Geometry.Hardware
