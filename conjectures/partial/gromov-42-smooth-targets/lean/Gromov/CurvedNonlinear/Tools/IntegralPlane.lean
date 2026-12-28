module

public import Gromov.CurvedNonlinear.Remaining.SaturatedReduction
public import Gromov.CurvedNonlinear.Tools.NormalPlane

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Module Gromov.CurvedNonlinear.Specialization

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

structure ChartPlane (W : Submodule K (ι → K)) (N : ι → ι → K) : Prop where
  rows : ∀ i, N i ∈ W
  total : ∀ v ∈ W, sectionAt N v = v
  axes : ∀ i, N i = 0 ∨ ∀ j, N j i = if j = i then 1 else 0

variable {W : Submodule K (ι → K)} {N : ι → ι → K}

omit [DecidableEq ι] in
lemma section_sum (N : ι → ι → K) (v : ι → K) :
    sectionAt N v = ∑ i, v i • N i := by
  ext j
  simp only [sectionAt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit [DecidableEq ι] in
lemma section_sub (N : ι → ι → K) (v w : ι → K) (b : K) :
    sectionAt N (v - b • w) = sectionAt N v - b • sectionAt N w := by
  ext j
  simp only [sectionAt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]

lemma ChartPlane.pivot (h : ChartPlane W N) {i : ι} (hi : N i ≠ 0) (v : ι → K) :
    sectionAt N v i = v i := by
  simp [sectionAt,(h.axes i).resolve_left hi,mul_ite]

lemma ChartPlane.enlarge {i : ι} (h : ChartPlane (slice W i) N) (w : ι → K)
    (hw : w ∈ W) (hi : w i = 1) :
    ChartPlane W (fun j => N j + if j = i then w - sectionAt N w else 0) := by
  have hn (j : ι) : N j i = 0 := (h.rows j).2
  have hi' : N i = 0 := by
    rcases h.axes i with h'|h'
    · exact h'
    have hh := h' i
    simp [hn] at hh
  have he : sectionAt N w i = 0 := by simp [sectionAt,hn]
  refine ⟨fun j => W.add_mem (h.rows j).1 ?_,?_,?_⟩
  · split
    · apply W.sub_mem hw
      rw [section_sum]
      exact W.sum_mem fun k _ => W.smul_mem _ (h.rows k).1
    exact W.zero_mem
  · intro v hv
    have hz : v - v i • w ∈ slice W i :=
      ⟨W.sub_mem hv (W.smul_mem _ hw),show (v - v i • w) i = 0 by simp [hi]⟩
    have hh := h.total _ hz
    rw [section_sub] at hh
    rw [section_sum]
    simp only [smul_add,Finset.sum_add_distrib,smul_ite,smul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,← section_sum]
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mp hh |>.symm |> fun e => by
      rw [← add_sub_assoc,sub_eq_iff_eq_add]
      simpa only [add_comm,add_assoc,add_left_comm] using e.symm
  intro j
  by_cases hj : j = i
  · subst j
    right
    intro k
    by_cases hk : k = i <;> simp [hk,hn,hi,he]
  rcases h.axes j with h'|h'
  · left; simp [h',hj]
  right
  have hn' : N j ≠ 0 := by
    intro hh
    have he := h' j
    simp [hh] at he
  intro k
  by_cases hk : k = i <;> simp [hk,h.pivot hn',h',Ne.symm hj,hi']

theorem integral_plane (V : ValuationSubring K) (W : Submodule K (ι → K)) :
    ∃ N, ChartPlane W N ∧ ∀ i j, N i j ∈ V := by
  by_cases h : W = ⊥
  · subst W
    refine ⟨0,⟨fun i => Submodule.zero_mem _,?_,fun i => Or.inl rfl⟩,fun i j => V.zero_mem⟩
    intro v hv
    rw [show v = 0 from hv]
    simp [sectionAt,funext_iff]
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨u,t,i,hi,hu⟩ := Conormal.normalize V x (Function.ne_iff.mp hx')
  let w := fun j => (u j : K)
  have hw : w ∈ W := by
    rw [show w = t • x from funext hu]
    exact W.smul_mem _ hx
  have hi' : w i = 1 := by simp [w,hi]
  have hr := slice_rank W i w hw hi'
  obtain ⟨N,hN,he⟩ := integral_plane V (slice W i)
  refine ⟨_,hN.enlarge w hw hi',fun j k => ?_⟩
  rw [Pi.add_apply]
  apply V.toSubring.add_mem (he j k)
  split
  · change w k - sectionAt N w k ∈ V
    apply V.toSubring.sub_mem (u k).property
    exact V.toSubring.sum_mem fun l _ => V.toSubring.mul_mem (u l).property (he l k)
  exact V.zero_mem
termination_by finrank K W
decreasing_by omega

end Gromov.CurvedNonlinear.Characteristic.Simple
end
