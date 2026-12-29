module

public import Fusion.Geometry.PlateCurve

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}

theorem linear_value (hy : y ∈ O.extent) :
    O.linear y = Strip.part (3*O.H.R) y := by
  rw [linear,Geometry.trim,min_eq_right hy.2,max_eq_right (by linarith only [hy.1])]

theorem uniform_grade (O : Optic) : O.graded 0 O.linear := by
  have hr := O.H.span
  have ha : -3*O.H.R ≤ 3*O.H.R := by linarith
  have h : 0 < 3*O.H.R := by positivity
  refine ⟨⟨?_,?_,fun _ => Strip.part_range h (trim_range h.le _)⟩,?_,?_,fun _ _ => by simp⟩
  · unfold linear Strip.part Geometry.trim
    fun_prop
  · intro x y he
    unfold linear Strip.part Geometry.trim
    gcongr
  · rw [linear_value (O := O) ⟨le_rfl,ha⟩,Strip.part,neg_mul,neg_div,div_self h.ne']
    norm_num
  rw [linear_value (O := O) ⟨ha,le_rfl⟩,Strip.part,div_self h.ne']
  norm_num

theorem linear_difference (hx : x ∈ O.extent) (hy : y ∈ O.extent) :
    O.linear x-O.linear y = (x-y)/(6*O.H.R) := by
  rw [linear_value hx,linear_value hy,Strip.part_diff]
  ring

theorem linear_margin (hy : y ∈ Icc (-2*O.H.R) (2*O.H.R)) :
    O.linear y ∈ Icc (1/6) (5/6) := by
  have hr := O.H.span
  have hh : y ∈ O.extent := ⟨by linarith only [hr,hy.1],by linarith only [hr,hy.2]⟩
  have hm : -(2/3:ℝ) ≤ y/(3*O.H.R) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hy.1])
  have hp : y/(3*O.H.R) ≤ 2/3 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hy.2])
  rw [linear_value hh,Strip.part]
  constructor <;> linarith

end Fusion.Geometry.Optic
