module

public import Fusion.Geometry.GradeJoin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {f g : ℝ → ℝ} {e d : ℝ}

abbrev levels (O : Optic) := {z : ℝ // |z| ≤ O.H.R^2}

theorem finite_test (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (he : |e| = 1)
    (s : Finset O.levels) (hd : 0 < d) :
    ∃ f, O.residualTest f ∧ (∀ z ∈ s, ∀ x, O.supportAt j y e z.val x ≤ f x) ∧
      ∀ x, |x| ≤ O.H.R^2 → f x ≤ e*O.compensated j y x+d := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have hz : |(0:ℝ)| ≤ O.H.R^2 := by rw [abs_zero]; positivity
    refine ⟨O.supportAt j y e 0,support_test hj hy he hz,by simp,fun x hx => ?_⟩
    exact (support_below hj hy he hz hx).trans (le_add_of_nonneg_right hd.le)
  | @insert z s _ ih =>
    obtain ⟨f,hf,hf',hf''⟩ := ih (half_pos hd)
    let g := O.supportAt j y e z.val
    refine ⟨joint (d/2) f g,joint_test hf (support_test hj hy he z.property) (half_pos hd),?_,?_⟩
    · intro t ht x
      refine le_trans ?_ (joint_level (half_pos hd) f g x).1
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact le_max_right _ _
      exact (hf' t ht x).trans (le_max_left _ _)
    intro x hx
    refine (joint_level (half_pos hd) f g x).2.trans ?_
    have h : g x ≤ e*O.compensated j y x := support_below hj hy he z.property hx
    rw [← le_sub_iff_add_le,max_le_iff]
    constructor <;> linarith only [hf'' x hx,h,hd]

theorem grade_test (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (he : |e| = 1)
    (hd : 0 < d) :
    ∃ f, O.residualTest f ∧ ∀ x, |x| ≤ O.H.R^2 → |f x-e*O.compensated j y x| ≤ d := by
  let U := fun z : O.levels => {x | e*O.compensated j y x < O.supportAt j y e z.val x+d}
  have ho : ∀ z, IsOpen (U z) := fun z =>
    isOpen_lt (continuous_const.mul (compensated_cont hj y))
      ((support_test hj hy he z.property).smooth.continuous.add continuous_const)
  have hc : Icc (-(O.H.R^2)) (O.H.R^2) ⊆ ⋃ z, U z := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,abs_le.mpr hx⟩,?_⟩
    change e*O.compensated j y x < O.supportAt j y e x x+d
    simpa [supportAt] using hd
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  obtain ⟨f,hf,hl,hu⟩ := finite_test hj hy he s hd
  refine ⟨f,hf,fun x hx => abs_le.mpr ⟨?_,by linarith only [hu x hx]⟩⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hs (abs_le.mp hx))
  obtain ⟨hz',h⟩ := mem_iUnion.mp hz
  change e*O.compensated j y x < O.supportAt j y e z.val x+d at h
  linarith only [h,hl z hz' x]

end Fusion.Geometry.Optic
