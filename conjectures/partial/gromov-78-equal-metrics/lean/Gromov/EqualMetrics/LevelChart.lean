module

public import Gromov.EqualMetrics.FlatImage

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric Module
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ X]
open scoped NNReal ENNReal

omit [FiniteDimensional ℝ E] in
lemma unit_direction {L : E →L[ℝ] ℝ} (hl : L ≠ 0) : ∃ v, L v = 1 := by
  by_contra! h
  apply hl
  ext x
  by_contra hn
  change L x ≠ 0 at hn
  exact h ((L x)⁻¹ • x) (by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn])

lemma inverse_near {U : Set E} (hu : IsOpen U) {x : E} (hx : x ∈ U)
    {P : E → E} (hp : ContDiffOn ℝ ∞ P U) (hd : fderiv ℝ P x = 1) :
    ∃ (Q : E → E) (V : Set E), IsOpen V ∧ MapsTo Q V U ∧ ContDiffOn ℝ ∞ Q V ∧
      (∀ y ∈ V, P (Q y) = y) ∧ ∀ᶠ z in 𝓝 x, P z ∈ V ∧ Q (P z) = z := by
  let := FiniteDimensional.completeSpace ℝ E
  have ha := hp.contDiffAt (hu.mem_nhds hx)
  have he : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have hh := (ha.differentiableAt (by simp)).hasFDerivAt
    rw [hd] at hh
    exact hh
  let e := ha.toOpenPartialHomeomorph P he (by simp)
  have hxs : x ∈ e.source := ha.mem_toOpenPartialHomeomorph_source he (by simp)
  let W := interior {z | z ∈ U ∧ IsUnit (fderiv ℝ P z)}
  have hxw : x ∈ W := by
    apply mem_interior_iff_mem_nhds.mpr
    have hc := (ha.fderiv_right (m := ∞) (by simp)).continuousAt
    exact inter_mem (hu.mem_nhds hx) (hc (Units.isOpen.mem_nhds (by simp [hd])))
  let V := e.target ∩ e.symm ⁻¹' W
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (e.open_target.mem_nhds hz.1)
      ((e.symm.continuousAt hz.1) (isOpen_interior.mem_nhds hz.2))
  refine ⟨e.symm,V,ho,fun y hy => (show e.symm y ∈ U ∧ IsUnit (fderiv ℝ P (e.symm y))
    from interior_subset hy.2).1,?_,fun y hy => e.right_inv hy.1,?_⟩
  · intro y hy
    obtain ⟨hz,hi⟩ := (show e.symm y ∈ U ∧ IsUnit (fderiv ℝ P (e.symm y)) from interior_subset hy.2)
    obtain ⟨hi',hs⟩ := ContinuousLinearMap.isUnit_iff_bijective.mp hi
    let a := ContinuousLinearEquiv.ofBijective (fderiv ℝ P (e.symm y))
      (LinearMap.ker_eq_bot.mpr hi') (LinearMap.range_eq_top.mpr hs)
    have hh := hp.contDiffAt (hu.mem_nhds hz)
    exact (e.contDiffAt_symm (f₀' := a) hy.1
      (hh.differentiableAt (by simp)).hasFDerivAt hh).contDiffWithinAt
  · filter_upwards [e.open_source.mem_nhds hxs,isOpen_interior.mem_nhds hxw] with z hz hw
    exact ⟨⟨e.map_source hz,show e.symm (e z) ∈ W by rwa [e.left_inv hz]⟩,e.left_inv hz⟩

omit [FiniteDimensional ℝ E] in
lemma scalar_linearization {U : Set E} (hu : IsOpen U) {x : E} (hx : x ∈ U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) (v : E) :
    fderiv ℝ (fun z => z + (g z - fderiv ℝ g x z) • v) x = 1 := by
  let L := fderiv ℝ g x
  have ha := (hg.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hb := (hasFDerivAt_id x (𝕜 := ℝ)).add
    ((ha.hasFDerivAt.sub L.hasFDerivAt).smul_const v)
  change fderiv ℝ (id + fun y => (g - ⇑L) y • v) x = 1
  rw [hb.fderiv,show fderiv ℝ g x = L from rfl,sub_self]
  ext
  simp

lemma level_chart {U : Set E} (hu : IsOpen U) {x : E} (hx : x ∈ U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) (hd : fderiv ℝ g x ≠ 0) :
    ∃ (A : Submodule ℝ E) (_ : finrank ℝ A < finrank ℝ E) (p : E →L[ℝ] A) (D : Set E),
      D ∈ 𝓝 x ∧ ∀ t : ℝ, ∃ (V : Set A) (Q : A → E),
        IsOpen V ∧ MapsTo Q V U ∧ ContDiffOn ℝ ∞ Q V ∧ (∀ z ∈ V, g (Q z) = t) ∧
        ∀ y ∈ D, g y = t → p y ∈ V ∧ Q (p y) = y := by
  let L := fderiv ℝ g x
  obtain ⟨v,hv⟩ := unit_direction hd
  change L v = 1 at hv
  let P (z : E) := z + (g z - L z) • v
  have hp : ContDiffOn ℝ ∞ P U := contDiffOn_id.add ((hg.sub L.contDiff.contDiffOn).smul contDiffOn_const)
  have he : fderiv ℝ P x = 1 := scalar_linearization hu hx hg v
  obtain ⟨Q,V,ho,hm,hq,hl,hr⟩ := inverse_near hu hx hp he
  let p := L.projKerOfRightInverse ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
    (fun z => by change L (z • v) = z; rw [map_smul,hv,smul_eq_mul,mul_one])
  refine ⟨L.ker,Submodule.finrank_lt (fun h => ?_),p,_,hr,fun t => ?_⟩
  · have hh : L v = 0 := LinearMap.mem_ker.mp (show v ∈ L.ker by rw [h]; trivial)
    exact one_ne_zero (hv.symm.trans hh)
  · let a (z : L.ker) := z.val + t • v
    have ha : ContDiff ℝ ∞ a := L.ker.subtypeL.contDiff.add contDiff_const
    refine ⟨a ⁻¹' V,Q ∘ a,ho.preimage ha.continuous,fun _ hz => hm hz,
      hq.comp ha.contDiffOn (fun _ hz => hz),?_,?_⟩
    · intro z hz
      have hh := congrArg L (hl (a z) hz)
      simp only [P,map_add,map_smul,hv,smul_eq_mul,mul_one,a,
        show L z.val = 0 from z.property,zero_add] at hh
      change g (Q (a z)) = t
      unfold a
      linarith
    · intro y hy hy'
      have ee : a (p y) = P y := by
        change y - L y • v + t • v = y + (g y - L y) • v
        rw [hy',sub_smul]
        abel
      change a (p y) ∈ V ∧ Q (a (p y)) = y
      rwa [ee]

end Gromov.EqualMetrics.Normal
end
