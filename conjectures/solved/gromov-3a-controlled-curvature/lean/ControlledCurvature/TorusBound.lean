module

public import ControlledCurvature.FlatMetrics
public import ControlledCurvature.SurfaceBound
public import Gromov.CurvedNonlinear.StatementAudit

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Gromov.LocalDecomp Gromov.LocalDecomp.Torus Gromov.Curved Gromov.CurvedNonlinear
open scoped CoordinateModels

variable {m q : ℕ}

lemma coordinate_field {F : R m → Eucl q} {x : R m} (h : ContDiffAt ℝ ∞ F x)
    (u : R m) :
    fderiv ℝ (coordinates q ∘ F) x u = coordinates q (field F u x) := by
  change fderiv ℝ ((coordinates q).toContinuousLinearMap ∘ F) x u = _
  rw [((coordinates q).toContinuousLinearMap.comp_hasFDerivAt
    (h.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma coordinate_second {F : R m → Eucl q} {x : R m}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y) (u v : R m) :
    second (coordinates q ∘ F) x u v = coordinates q (field (field F v) u x) := by
  have hc : ContDiffAt ℝ ∞ (coordinates q ∘ F) x :=
    (coordinates q).contDiff.contDiffAt.comp x h.self_of_nhds
  have hd := (hc.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  have hh : (fun y => fderiv ℝ (coordinates q ∘ F) y v) =ᶠ[𝓝 x]
      coordinates q ∘ field F v := h.mono fun _ hy => coordinate_field hy v
  rw [← coordinate_field (field_smooth h.self_of_nhds v),← hh.fderiv_eq,he.fderiv]
  simp [second]

variable {f : Torus m → Eucl q} {c : Chart m (Torus m)} {x : R m}

lemma in_domain (f : Torus m → Eucl q) (hx : x ∈ c.val.target) :
    x ∈ domain f c (frame q) := ⟨hx,mem_univ _⟩

lemma chart_smooth (hf : Smooth m q f) (hx : x ∈ c.val.target) :
    ContDiffAt ℝ ∞ (f ∘ c.val.symm) x := by
  have ho : IsOpen (domain f c (frame q)) := CurvedNonlinearAudit.domain_isOpen hf.1 _ _
  have hs : ContDiffAt ℝ ∞ (coordinates q ∘ (f ∘ c.val.symm)) x :=
    (hf.2 c (frame q)).contDiffAt (ho.mem_nhds (in_domain f hx))
  have he : (coordinates q).symm ∘ (coordinates q ∘ (f ∘ c.val.symm)) = f ∘ c.val.symm :=
    funext fun y => (coordinates q).symm_apply_apply _
  rw [← he]
  exact (coordinates q).symm.contDiff.contDiffAt.comp x hs

lemma chart_flat (hf : IsometricImmersion (angular m) (standard q) f) (hx : x ∈ c.val.target) :
    FlatAt (f ∘ c.val.symm) x := by
  filter_upwards [c.val.open_target.mem_nhds hx] with y hy
  have hs := chart_smooth hf.1 (c := c) hy
  refine ⟨hs,fun v w => ?_⟩
  have he := CurvedNonlinearAudit.pullback_bilinear (standard_metric q).1 hf.1 (in_domain f hy) v w
  rw [hf.2 c hy] at he
  change (∑ i, ∑ j, v i * w j * flatMetric m i j) =
    contract (flatMetric q) (fderiv ℝ (coordinates q ∘ (f ∘ c.val.symm)) y v)
      (fderiv ℝ (coordinates q ∘ (f ∘ c.val.symm)) y w) at he
  rw [flat_pair,coordinate_field hs,coordinate_field hs,flat_inner] at he
  exact he.symm

lemma chart_curvature {K : ℝ} (hf : Smooth m q f)
    (hk : CurvatureLE (angular m) (standard q) f K) (hx : x ∈ c.val.target) (v : R m) :
    let a := field (field (f ∘ c.val.symm) v) v x
    ⟪a,a⟫_ℝ ≤ K^2*(v ⬝ᵥ v)^2 := by
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (f ∘ c.val.symm) y :=
    (show ∀ᶠ y in 𝓝 x, y ∈ c.val.target from c.val.open_target.mem_nhds hx).mono
      fun _ hy => chart_smooth hf (c := c) hy
  have hb := hk.2 c (frame q) x (in_domain f hx) v
  have he : inCharts f c (frame q) = coordinates q ∘ (f ∘ c.val.symm) := rfl
  have ha : angular m c = fun _ => flatMetric m := rfl
  have hd : standard q (frame q) = fun _ => flatMetric q := rfl
  simp only [ha,hd,acceleration,flat_gamma,map_zero,sub_zero,add_zero,he,
    coordinate_second hs] at hb
  rw [flat_inner,flat_contract] at hb
  exact hb

theorem flat_torus_bound {F : Torus 2 → Eucl 4} {δ K : ℝ} (hδ : 0 < δ)
    (hf : IsometricImmersion (angular 2) (standard 4) F)
    (hclose : Approximates F (fun _ => 0) δ)
    (hk : CurvatureLE (angular 2) (standard 4) F K) :
    Real.sqrt 2 ≤ δ * K := by
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.1.1.norm.continuousOn
  let c : Chart 2 (Torus 2) := ⟨chartAt (R 2) p,chart_mem_atlas _ _⟩
  have hcp : p ∈ c.val.source := mem_chart_source _ _
  have hx := c.val.map_source hcp
  have hp (y : R 2) : ‖(F ∘ c.val.symm) y‖ ≤ ‖(F ∘ c.val.symm) (c.val p)‖ := by
    rw [Function.comp_apply,Function.comp_apply,c.val.left_inv hcp]
    exact hm (mem_univ _)
  have hb := surface_bound (chart_flat hf hx) hp (chart_curvature hf.1 hk hx)
  rw [Function.comp_apply,c.val.left_inv hcp] at hb
  have hle := hclose p
  rw [edist_dist,dist_zero_right,ENNReal.ofReal_le_ofReal_iff hδ.le] at hle
  exact (Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg _) hk.1,hb⟩).trans
    (mul_le_mul_of_nonneg_right hle hk.1)

theorem family_lower {C : ℝ} {extra : (Torus 2 → Eucl 4) → Prop}
    (h : Family (angular 2) (standard 4) (fun _ => 0) C extra) : Real.sqrt 2 ≤ C := by
  obtain ⟨F,hF,hK⟩ := h
  by_contra! hC
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hk⟩ := (hpos.and (hK ((Real.sqrt 2-C)/2) (by linarith))).exists
  have hd : 0 < δ := hδ
  have hb := flat_torus_bound hd (hF δ hd).1 (hF δ hd).2.1 hk
  rw [mul_div_cancel₀ _ hd.ne'] at hb
  linarith

theorem case_lower {C : ℝ} (h : Case3A 2 4 C) : Real.sqrt 2 ≤ C :=
  family_lower (h (Torus 2) (Eucl 4) (angular 2) (standard 4) (angular_metric 2)
    (standard_metric 4) (standard_distance 4) _ (constant_short 2 4))

theorem error_lower {Δ : ℕ → ℕ → ℝ} (h : Conjecture3A Δ) :
    Real.sqrt 2 - Real.sqrt (3/2) ≤ Δ 2 4 := by
  have hb := case_lower (h 2 4 (by decide))
  norm_num [baseline] at hb ⊢
  linarith

end Gromov.Controlled
end
