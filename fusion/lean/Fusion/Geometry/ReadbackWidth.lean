module

public import Fusion.Geometry.EdgeGaps

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

theorem center_cost (A : Mount) (r J : ℝ) :
    A.c.m*A.W^2+r*A.L/2 ≤ A.readWidth r J := by
  have hh := (left_price A.center_mem (J-r)).trans
    (le_max_left _ (A.rightGap (J+r)))
  have hi := (right_price A.center_mem (J+r)).trans
    (le_max_right (A.leftGap (J-r)) _)
  rw [price_shift A (J-r) J] at hh
  rw [price_shift A (J+r) J] at hi
  unfold readWidth L
  linarith only [hh,hi,(A.curve J 0 (-A.W)).2,(A.curve J 0 A.W).2]

theorem width_floor (A : Mount) (r J : ℝ) :
    A.L*(|J-A.secant|+r) ≤ A.readWidth r J := by
  rcases le_total J A.secant with h|h
  · have hh := left_price A.end_mem (J-r)
    rw [chord] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_max_of_le_left (by linarith only [hh])
  have hh := right_price A.start_mem (J+r)
  rw [← neg_sub,chord] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact le_max_of_le_right (by linarith only [hh])

theorem common_cap (A : Mount) : A.leftGap A.secant ≤ A.W^2 := by
  obtain ⟨x,hx,he⟩ := (A.at_top A.secant).1
  have hl := (A.curve A.secant x (-A.W)).1
  have hu := (A.curve A.secant x A.W).1
  have hg := A.chord A.secant
  rw [sub_self,mul_zero] at hg
  rw [sub_eq_zero.mp hg] at hu
  rw [leftGap,← he,← mul_le_mul_iff_right₀ A.width_pos]
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hx.1),
    mul_nonneg A.width_pos.le (sq_nonneg x)]

theorem width_cap (A : Mount) (hr : 0 ≤ r) (J : ℝ) :
    A.readWidth r J ≤ A.W^2+A.L*(|J-A.secant|+r) := by
  have hh := A.common_cap
  have hz := add_nonneg (abs_nonneg (J-A.secant)) hr
  have h₀ := mul_nonneg A.span_pos.le hz
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (J-A.secant)) A.span_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (J-A.secant)) A.span_pos.le
  refine max_le ?_ ?_
  · rcases le_total (J-r) A.secant with h|h
    · linarith only [hh,(A.compare_left h).2,h₂]
    linarith only [hh,(A.compare_left h).1,h₀]
  rw [A.equal_gap] at hh
  rcases le_total (J+r) A.secant with h|h
  · linarith only [hh,(A.compare_right h).1,h₀]
  linarith only [hh,(A.compare_right h).2,h₁]

theorem width_pos_read (A : Mount) (hr : 0 ≤ r) (J : ℝ) : 0 < A.readWidth r J :=
  lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos A.slope (sq_pos_of_pos A.width_pos))
    (div_nonneg (mul_nonneg hr A.span_pos.le) zero_le_two)) (A.center_cost r J)

theorem read_smaller (hr : 0 ≤ r) (hj : A.balance r j) (hu : u < j) :
    A.leftGap (j-r) < A.leftGap (u-r) := by
  have hh := A.width_pos_read hr j
  rw [readWidth,← hj,max_self] at hh
  exact left_strict (by linarith only [hu]) hh

theorem read_larger (hr : 0 ≤ r) (hj : A.balance r j) (hu : j < u) :
    A.rightGap (j+r) < A.rightGap (u+r) := by
  have hh := A.width_pos_read hr j
  rw [readWidth,hj,max_self] at hh
  exact right_strict (by linarith only [hu]) hh

theorem read_minimal (hr : 0 ≤ r) (hj : A.balance r j) (hu : u ≠ j) :
    A.readWidth r j < A.readWidth r u := by
  rcases hu.lt_or_gt with h|h
  · rw [readWidth,← hj,max_self]
    exact lt_max_of_lt_left (read_smaller hr hj h)
  rw [readWidth,hj,max_self]
  exact lt_max_of_lt_right (read_larger hr hj h)

theorem balance_unique (hr : 0 ≤ r) (hj : A.balance r j) (hu : A.balance r u) : u = j := by
  by_contra ht
  exact (read_minimal hr hj ht).not_ge (read_minimal hr hu (Ne.symm ht)).le

theorem first_setting (hr : 0 ≤ r) (J : ℝ) : J-r ∈ settings J r :=
  ⟨le_rfl,by linarith⟩

theorem last_setting (hr : 0 ≤ r) (J : ℝ) : J+r ∈ settings J r :=
  ⟨by linarith,le_rfl⟩

theorem middle_setting (hr : 0 ≤ r) (J : ℝ) : J ∈ settings J r :=
  ⟨by linarith,by linarith⟩

theorem within (hu : u ∈ settings J r) (hx : x ∈ A.raw) (hy : y ∈ A.raw) :
    A.mark u x-A.mark u y ≤ A.readWidth r J := by
  refine (sub_le_sub (below hx u) (corners hy u)).trans ?_
  rw [← max_sub_sub_left]
  exact max_le_max (A.compare_left hu.1).1 (A.compare_right hu.2).1

theorem reading (A : Mount) (hr : 0 ≤ r) (J h : ℝ) :
    A.readCover r J h ↔ A.readWidth r J ≤ 2*h := by
  constructor
  · intro hm
    have hh (u : ℝ) (hu : u ∈ settings J r) (y : ℝ) (hy : y ∈ A.raw) :
        A.top u-A.mark u y ≤ 2*h := by
      obtain ⟨x,hx,he⟩ := (A.at_top u).1
      obtain ⟨t,ht⟩ := hm u hu
      linarith only [(abs_le.mp (ht x hx)).2,(abs_le.mp (ht y hy)).1,he]
    exact max_le (hh _ (first_setting hr J) _ A.start_mem) (hh _ (last_setting hr J) _ A.end_mem)
  intro hm u hu
  obtain ⟨x,hx,he⟩ := (A.at_top u).1
  refine ⟨A.top u-h,fun y hy => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [he,(within hu hx hy).trans hm]
  linarith only [below hy u]

end Fusion.Geometry.Mount
