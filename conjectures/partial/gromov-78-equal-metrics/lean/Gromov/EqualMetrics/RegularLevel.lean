module

public import Gromov.EqualMetrics.CriticalImage
public import Gromov.EqualMetrics.SurfaceTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric Module

lemma regular_level {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    {x : R 2} {D : Set (R 2)} (hx : x ∈ D) (hd : IsOpen D) (hn : fderiv ℝ g x ≠ 0) :
    ∃ a ∈ D, ∀ y ∈ closedBall (0 : R 2) 1, g y = g a → fderiv ℝ g y ≠ 0 := by
  let K := closedBall (0 : R 2) 1 ∩ {y | fderiv ℝ g y = 0}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (hg.continuous_fderiv (by simp)) continuous_const)
  obtain ⟨v,hv⟩ := unit_direction hn
  have ho : Function.Surjective (fderiv ℝ g x) := fun t => ⟨t • v,by rw [map_smul,hv,smul_eq_mul,mul_one]⟩
  have he := (hg.contDiffAt (x := x)).hasStrictFDerivAt_fderiv (by simp)
  have hD : g '' D ∈ 𝓝 (g x) := by
    rw [← he.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr ho)]
    exact image_mem_map (hd.mem_nhds hx)
  by_contra! h
  have hi : g '' D ⊆ g '' K := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨y,hy,hy',hy''⟩ := h a ha
    exact ⟨y,⟨hy,hy''⟩,hy'⟩
  obtain ⟨y,hy,hh⟩ := regular_fiber _ le_rfl isOpen_univ (subset_univ _) hc hg.contDiffOn
    (contDiffOn_const (c := (0:ℝ))) (fun _ _ => rfl)
    ⟨g x,mem_interior_iff_mem_nhds.mpr (mem_of_superset hD hi)⟩
  obtain ⟨u,hu,_⟩ := hh 1
  rw [hy.2] at hu
  exact zero_ne_one hu

lemma rank_one_kernel {A : R 2 →L[ℝ] R 3} {L : R 2 →L[ℝ] ℝ}
    (hi : ¬ Function.Injective A) (hn : L ≠ 0) (h : ∀ v, A v = 0 → L v = 0) :
    ∀ v, L v = 0 → A v = 0 := by
  have hs : LinearMap.ker A.toLinearMap ≤ LinearMap.ker L.toLinearMap := fun _ hv => h _ hv
  have he : LinearMap.ker A.toLinearMap = LinearMap.ker L.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq hs
    have hu : LinearMap.ker L.toLinearMap ≠ ⊤ := by
      intro he
      apply hn
      exact ContinuousLinearMap.ext (fun v => LinearMap.mem_ker.mp (show v ∈ LinearMap.ker L.toLinearMap by
        rw [he]; trivial))
    have hb : (⊥ : Submodule ℝ (R 2)) < LinearMap.ker A.toLinearMap :=
      bot_lt_iff_ne_bot.mpr (fun hh => hi (LinearMap.ker_eq_bot.mp hh))
    have h₁ := Submodule.finrank_lt_finrank_of_lt hb
    have h₂ := Submodule.finrank_lt hu
    have h₃ := Submodule.finrank_mono hs
    rw [finrank_bot] at h₁
    rw [finrank_fin_fun] at h₂
    omega
  intro v hv
  exact LinearMap.mem_ker.mp (show v ∈ LinearMap.ker A.toLinearMap by rw [he]; exact hv)

lemma line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

end Gromov.EqualMetrics.Normal
end
