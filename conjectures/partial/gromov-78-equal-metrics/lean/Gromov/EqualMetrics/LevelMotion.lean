module

public import Gromov.EqualMetrics.RegularLevel

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric

lemma line_constant {M : R 2 → R 3} {z v : R 2}
    (h : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ M y ∧ fderiv ℝ M y v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, M (z + t • v) = M z ∧ fderiv ℝ M (z + t • v) = fderiv ℝ M z := by
  have hn : ∀ᶠ w : ℝ × R 2 in 𝓝 (0,z),
      DifferentiableAt ℝ M (w.2 + w.1 • v) ∧ fderiv ℝ M (w.2 + w.1 • v) v = 0 := by
    have hc : Continuous (fun w : ℝ × R 2 => w.2 + w.1 • v) := by fun_prop
    have he : Tendsto (fun w : ℝ × R 2 => w.2 + w.1 • v) (𝓝 (0,z)) (𝓝 z) := by
      simpa using hc.tendsto (0,z)
    exact he.eventually h
  rw [nhds_prod_eq] at hn
  obtain ⟨U,hu,V,hv,hs⟩ := mem_prod_iff.mp hn
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [ball_mem_nhds (0:ℝ) hδ] with t ht
  have he : (fun y => M (y + t • v)) =ᶠ[𝓝 z] M := by
    filter_upwards [hv] with y hy
    let f (s : ℝ) := M (y + s • v)
    have hdf (s : ℝ) (hs' : s ∈ ball (0:ℝ) δ) : HasDerivAt f 0 s := by
      obtain ⟨ha,hb⟩ := hs (show (s,y) ∈ U ×ˢ V from ⟨hd hs',hy⟩)
      change fderiv ℝ M (y + s • v) v = 0 at hb
      rw [← hb]
      exact ha.hasFDerivAt.comp_hasDerivAt s (line_deriv y v s)
    have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) δ).isPreconnected
      (fun s hs => (hdf s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hdf s hs).deriv) ht (mem_ball_self hδ)
    simpa [f] using hh
  have df : DifferentiableAt ℝ M (z + t • v) :=
    (hs (show (t,z) ∈ U ×ˢ V from ⟨hd ht,mem_of_mem_nhds hv⟩)).1
  have d := df.hasFDerivAt.comp z ((hasFDerivAt_id z (𝕜 := ℝ)).add_const (t • v))
  exact ⟨he.eq_of_nhds,(d.congr_of_eventuallyEq he.symm).fderiv.symm⟩

lemma scalar_chart {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) {x : R 2}
    (hn : fderiv ℝ g x ≠ 0) :
    ∃ (P Q : R 2 → R 2), Differentiable ℝ P ∧ fderiv ℝ P x = 1 ∧
      (∀ y, fderiv ℝ g x (P y) = g y) ∧
      (∀ᶠ y in 𝓝 x, Q (P y) = y) ∧ (∀ᶠ z in 𝓝 (P x), DifferentiableAt ℝ Q z ∧ P (Q z) = z) := by
  let L := fderiv ℝ g x
  obtain ⟨v,hv⟩ := unit_direction hn
  change L v = 1 at hv
  let P (z : R 2) := z + (g z - L z) • v
  have hp : ContDiff ℝ ∞ P := contDiff_id.add ((hg.sub L.contDiff).smul contDiff_const)
  have he : fderiv ℝ P x = 1 := scalar_linearization isOpen_univ (mem_univ x) hg.contDiffOn v
  obtain ⟨Q,V,ho,_,hq,hl,hr⟩ := inverse_near isOpen_univ (mem_univ x) hp.contDiffOn he
  refine ⟨P,Q,hp.differentiable (by simp),he,?_,hr.mono (fun _ h => h.2),?_⟩
  · intro y
    change L (y + (g y - L y) • v) = _
    rw [map_add,map_smul,hv,smul_eq_mul,mul_one,add_sub_cancel]
  · filter_upwards [ho.mem_nhds (mem_of_mem_nhds hr).1] with y hy
    exact ⟨smooth_d hq ho hy,hl y hy⟩


lemma fixed_velocity {N : R 2 → R 3} {g : R 2 → ℝ} {x v : R 2} {W : R 3}
    (hN : Differentiable ℝ N) (hg : ContDiff ℝ ∞ g) (hn : fderiv ℝ g x ≠ 0)
    (hk : ∀ᶠ y in 𝓝 x, ∀ w, fderiv ℝ g y w = 0 → fderiv ℝ N y w = 0)
    (hw : ∀ w, fderiv ℝ N x w = fderiv ℝ g x w • W)
    (hv : fderiv ℝ g x v = 0) :
    ∃ c : ℝ → R 2, c 0 = x ∧ HasDerivAt c v 0 ∧
      ∀ᶠ t in 𝓝 0, N (c t) = N x ∧ ∀ w, fderiv ℝ N (c t) w = fderiv ℝ g (c t) w • W := by
  obtain ⟨P,Q,dp,hp,hgP,hl,hr⟩ := scalar_chart hg hn
  let z := P x
  let L := fderiv ℝ g x
  have hx : Q z = x := mem_of_mem_nhds hl
  have dq : DifferentiableAt ℝ Q z := (mem_of_mem_nhds hr).1
  have hid : Q ∘ P =ᶠ[𝓝 x] id := hl
  have hq : fderiv ℝ Q z = 1 := by
    have d := hid.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ dq (dp x),hp,fderiv_id] at d
    exact d
  let M := N ∘ Q
  have he : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ M y ∧ fderiv ℝ M y v = 0 := by
    have hq' : Tendsto Q (𝓝 z) (𝓝 x) := hx ▸ dq.continuousAt.tendsto
    have hl' : ∀ᶠ y in 𝓝 z, ∀ᶠ a in 𝓝 y, P (Q a) = a :=
      eventually_eventually_nhds.mpr (hr.mono fun _ h => h.2)
    filter_upwards [hr,hl',hq'.eventually hk] with y hy hy' hk'
    have hgy : g ∘ Q =ᶠ[𝓝 y] ⇑L := by
      filter_upwards [hy'] with a ha
      change g (Q a) = L a
      rw [← hgP,ha]
    have dh := hgy.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hg.differentiable (by simp) _) hy.1,L.fderiv] at dh
    refine ⟨(hN _).comp y hy.1,?_⟩
    rw [show M = N ∘ Q from rfl,fderiv_comp _ (hN _) hy.1,ContinuousLinearMap.comp_apply]
    apply hk'
    exact (congrArg (fun A : R 2 →L[ℝ] ℝ => A v) dh).trans hv
  have hM (w : R 2) : fderiv ℝ M z w = L w • W := by
    unfold M
    rw [fderiv_comp _ (hN _) dq,hq,hx]
    exact hw w
  let l (t : ℝ) := z + t • v
  have h0 : l 0 = z := by simp [l]
  have lt : Tendsto l (𝓝 0) (𝓝 z) := by
    rw [← h0]
    exact (line_deriv z v 0).continuousAt
  have hc : Tendsto (Q ∘ l) (𝓝 0) (𝓝 x) := by rw [← hx]; exact dq.continuousAt.tendsto.comp lt
  refine ⟨Q ∘ l,by rw [Function.comp_apply,h0,hx],?_,?_⟩
  · have hd := dq.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv z v 0) h0.symm
    rw [hq] at hd
    exact hd
  · have ha : M ∘ P =ᶠ[𝓝 x] N := hl.mono (fun _ h => congrArg N h)
    filter_upwards [line_constant he,lt.eventually hr,hc.eventually (eventually_eventually_nhds.mpr ha)]
      with t ht ht' ht''
    change M (l t) = N x ∧ ∀ w, _
    refine ⟨ht.1.trans (congrArg N hx),fun w => ?_⟩
    have hh : P ((Q ∘ l) t) = l t := ht'.2
    have dm : DifferentiableAt ℝ M (P ((Q ∘ l) t)) := by rw [hh]; exact (hN _).comp _ ht'.1
    have hp' : g = L ∘ P := funext (fun y => (hgP y).symm)
    have hh' : fderiv ℝ g ((Q ∘ l) t) = L.comp (fderiv ℝ P ((Q ∘ l) t)) := by
      rw [hp',fderiv_comp _ L.differentiableAt (dp _),L.fderiv]
    change M ∘ P =ᶠ[𝓝 ((Q ∘ l) t)] N at ht''
    rw [← ht''.fderiv_eq,fderiv_comp _ dm (dp _),hh,show fderiv ℝ M (l t) = _ from ht.2,
      ContinuousLinearMap.comp_apply,hM,hh']
    rfl

end Gromov.EqualMetrics.Normal
end
