module

public import ControlledCurvature.ContactMetric
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Gromov.Curved

variable {x : Space} {p : Plane → Space} {V : Set Plane}

lemma radial_deriv (u : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • u) u t := by
  simpa using (hasDerivAt_id' t).smul_const u

lemma radial_velocity {u : Plane} {t : ℝ}
    (h : ContDiffAt ℝ ∞ p (t • u)) :
    HasDerivAt (fun s : ℝ => p (s • u)) (fderiv ℝ p (t • u) u) t :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (radial_deriv u t)

lemma radial_acceleration {u : Plane} {t : ℝ}
    (h : ContDiffAt ℝ ∞ p (t • u)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ p (s • u) u) (second p (t • u) u u) t := by
  have hd := (h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt t (radial_deriv u t)
  exact (ContinuousLinearMap.apply ℝ Space u).hasFDerivAt.comp_hasDerivAt t he

lemma radial_eq (h : ExponentialSlice contactMetric x p V)
    (u : Plane) (t : ℝ) (ht : t • u ∈ V) :
    second p (t • u) u u = -connection (p (t • u)) (fderiv ℝ p (t • u) u) := by
  obtain ⟨ho,h0,_,_,hp,_,_,hr⟩ := h
  have aux (s : ℝ) (hs : s • u ∈ V) (hne : s ≠ 0) :
      second p (s • u) u u + connection (p (s • u)) (fderiv ℝ p (s • u) u) = 0 := by
    have he := hr _ hs
    rw [contact_gamma,map_smul,connection_scale] at he
    have hh : second p (s • u) (s • u) (s • u) = s^2 • second p (s • u) u u := by
      unfold second
      rw [map_smul,map_smul,sq,← smul_smul]
      rfl
    rw [hh,← smul_add] at he
    exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ hne)
  apply eq_neg_of_add_eq_zero_left
  by_cases hn : t = 0
  swap
  · exact aux t ht hn
  subst t
  let G (s : ℝ) := second p (s • u) u u + connection (p (s • u)) (fderiv ℝ p (s • u) u)
  have hh := hp.contDiffAt (ho.mem_nhds ht)
  have hc : ContinuousAt G 0 := by
    have h₁ := hh.fderiv_right (by simp : ∞ + 1 ≤ ∞)
    have h₂ := h₁.fderiv_right (by simp : ∞ + 1 ≤ ∞)
    have ht' := (radial_deriv u 0).continuousAt
    have hp' := hh.continuousAt.comp (f := fun s : ℝ => s • u) ht'
    have h₁' := h₁.continuousAt.comp (f := fun s : ℝ => s • u) ht'
    have h₂' := h₂.continuousAt.comp (f := fun s : ℝ => s • u) ht'
    have hc' : Continuous (fun z : Space × Space => connection z.1 z.2) := by
      unfold connection eta lift tau turn axis
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact ((h₂'.clm_apply (continuousAt_const (y := u))).clm_apply (continuousAt_const (y := u))).add
      (hc'.continuousAt.comp (hp'.prodMk (h₁'.clm_apply (continuousAt_const (y := u)))))
  have he : G =ᶠ[𝓝[>] (0:ℝ)] 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((radial_deriv u 0).continuousAt (ho.mem_nhds ht))] with s hs hsu
    exact aux s hsu (ne_of_gt hs)
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' he.symm)

lemma slice_radial (h : ExponentialSlice contactMetric x p V) {u : Plane} (hu : u ∈ V) :
    ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => p (s • u)) (fderiv ℝ p (t • u) u) t ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ p (s • u) u)
        (-connection (p (t • u)) (fderiv ℝ p (t • u) u)) t := by
  intro t ht
  have hv := h.2.2.1.smul_mem hu ht.1 ht.2
  have hp := h.2.2.2.2.1.contDiffAt (h.1.mem_nhds hv)
  exact ⟨radial_velocity hp,(radial_eq h u t hv) ▸ radial_acceleration hp⟩

end Obstruction

end Gromov.Controlled
end
