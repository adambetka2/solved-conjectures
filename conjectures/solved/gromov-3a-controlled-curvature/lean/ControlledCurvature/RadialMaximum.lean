module

public import ControlledCurvature.FlatGauss
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

theorem second_nonpos {f d : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax f 0)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (d t) t) (hd : HasDerivAt d a 0) :
    a ≤ 0 := by
  by_contra! h
  have hz : d 0 = 0 := hm.hasDerivAt_eq_zero hf.self_of_nhds
  have hp := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds h)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < d t ∧ HasDerivAt f (d t) t ∧ f t ≤ f 0 := by
    filter_upwards [hp, self_mem_nhdsWithin, hf.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds]
      with t ht ht' hdt hmt
    change 0 < t at ht'
    change 0 < t⁻¹ • (d (0 + t) - d 0) at ht
    rw [zero_add,hz,sub_zero,smul_eq_mul] at ht
    exact ⟨pos_of_mul_pos_right ht (inv_nonneg.mpr ht'.le),hdt,hmt⟩
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨b,hb,hbu⟩ := exists_between (show 0 < u from hu)
  have hc : ContinuousOn f (Icc 0 b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht'
    · exact hf.self_of_nhds.continuousAt.continuousWithinAt
    exact (hsub ⟨ht',ht.2.trans_lt hbu⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,htd⟩ := exists_hasDerivAt_eq_slope f d hb hc
    (fun s hs => (hsub ⟨hs.1,hs.2.trans hbu⟩).2.1)
  have hpos := (hsub ⟨ht.1,ht.2.trans hbu⟩).1
  rw [htd] at hpos
  exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hsub ⟨hb,hbu⟩).2.2) (sub_nonneg.mpr hb.le))

variable {m q : ℕ} {F : R m → Eucl q} {x : R m}

theorem FlatAt.radial (h : FlatAt F x) (hm : ∀ y, ‖F y‖ ≤ ‖F x‖) (u : R m) :
    ⟪F x, field F u x⟫_ℝ = 0 ∧
    ⟪F x,field (field F u) u x⟫_ℝ + (u ⬝ᵥ u) ≤ 0 := by
  let L : ℝ → R m := fun t => x + t • u
  have hL (t : ℝ) : HasDerivAt L u t := by
    simpa [L] using ((hasDerivAt_id t).smul_const u).const_add x
  have h0 : L 0 = x := by simp [L]
  let f : ℝ → ℝ := fun t => ⟪F (L t), F (L t)⟫_ℝ
  let d : ℝ → ℝ := fun t => 2 * ⟪F (L t),field F u (L t)⟫_ℝ
  have hmax : IsLocalMax f 0 := by
    apply Eventually.of_forall
    intro t
    change f t ≤ f 0
    simp only [f,h0,real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm (L t)) 2
  have hx := h.self_of_nhds
  have htend : Tendsto L (𝓝 0) (𝓝 x) := h0 ▸ (hL 0).continuousAt
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t := by
    filter_upwards [htend.eventually h] with t ht
    have H := (ht.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hL t)
    refine (H.inner ℝ H).congr_deriv ?_
    change ⟪F (L t),field F u (L t)⟫_ℝ + ⟪field F u (L t),F (L t)⟫_ℝ = _
    rw [real_inner_comm (F (L t)),← two_mul]
  have hd0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  simp only [d,h0] at hd0
  have hF := (hx.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hL 0) h0.symm
  have hU := ((field_smooth hx.1 u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hL 0) h0.symm
  have he := second_nonpos hmax hd ((hF.inner ℝ hU).const_mul 2)
  change 2 * (⟪F (L 0),field (field F u) u x⟫_ℝ + ⟪field F u x,field F u (L 0)⟫_ℝ) ≤ 0 at he
  rw [h0,hx.2] at he
  constructor <;> linarith

end Gromov.Controlled
end
