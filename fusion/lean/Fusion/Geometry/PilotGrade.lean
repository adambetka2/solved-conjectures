module

public import Fusion.Geometry.PilotControl
public import Fusion.Geometry.CircuitBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

theorem blended (hp : shape b L φ) (hb : 0 < β) (hl : 2*(b*L) ≤ β) :
    graded (blend β φ) := by
  obtain ⟨hc,h₀,h₁,he⟩ := hp
  refine ⟨continuous_id.add (hc.continuous.div_const β),by simp [blend,h₀],by simp [blend,h₁],?_⟩
  intro x hx y hy hxy
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := φ) (fun z _ => hc.differentiable (by decide) z)
    (fun z hz => by rw [Real.norm_eq_abs]; exact (he z hz).2.1)
    (convex_Icc 0 1) hx hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
  have hg : |(φ y - φ x)/β| ≤ (y-x)/2 := by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hxy)])
  rw [sub_div] at hg
  unfold blend
  exact ⟨by linarith only [(abs_le.mp hg).1], by linarith only [(abs_le.mp hg).2]⟩

theorem graded.ordered (hg : graded ψ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) : ψ x ≤ ψ y :=
  sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr hxy) (by norm_num : (0:ℝ) ≤ 2)).trans (hg.2.2.2 _ hx _ hy hxy).1)

theorem graded.interval (hg : graded ψ) (hx : x ∈ Icc (0:ℝ) 1) : ψ x ∈ Icc (0:ℝ) 1 := by
  exact ⟨hg.2.1 ▸ hg.ordered (left_mem_Icc.mpr zero_le_one) hx hx.1,
    hg.2.2.1 ▸ hg.ordered hx (right_mem_Icc.mpr zero_le_one) hx.2⟩

theorem graded.plate (hg : graded ψ) (hr : T.ready) : grade (ψ ∘ resistor T) := by
  obtain ⟨hc,hm,hu⟩ := physical_grade hr
  exact ⟨hg.1.comp hc,fun a b h => hg.ordered (hu a) (hu b) (hm h),
    fun y => hg.interval (hu y)⟩

theorem added (hf : shape b L φ) (hg : shape u L ψ) : shape (b+u) L (φ+ψ) := by
  obtain ⟨ha,h₀,h₁,hf⟩ := hf
  obtain ⟨hb,k₀,k₁,hg⟩ := hg
  have hp : ContDiff ℝ 1 (deriv φ) := ha.deriv'
  have hq : ContDiff ℝ 1 (deriv ψ) := hb.deriv'
  have he : deriv (φ+ψ) = deriv φ + deriv ψ :=
    funext fun _ => deriv_add (ha.differentiable (by decide) _) (hb.differentiable (by decide) _)
  refine ⟨ha.add hb,by simp [h₀,k₀],by simp [h₁,k₁],?_⟩
  intro x hx
  obtain ⟨hu,hv,hw⟩ := hf x hx
  obtain ⟨hu',hv',hw'⟩ := hg x hx
  rw [he,deriv_add (hp.differentiable (by decide) _) (hq.differentiable (by decide) _),add_mul]
  exact ⟨(abs_add_le _ _).trans (add_le_add hu hu'),(abs_add_le _ _).trans (add_le_add hv hv'),
    (abs_add_le _ _).trans (add_le_add hw hw')⟩

end Fusion.Geometry.Pilot
