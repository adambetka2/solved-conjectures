module

public import Fusion.Geometry.PeakPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

def skew (A : Mount) (J : ℝ) := |J+A.L|-|J-A.L|

theorem skew_low (A : Mount) (hj : J ≤ -A.L) : A.skew J = -2*A.L := by
  rw [skew,abs_of_nonpos (by linarith only [hj] : J+A.L ≤ 0),
    abs_of_nonpos (by linarith only [hj,A.span_pos] : J-A.L ≤ 0)]
  ring

theorem skew_center (A : Mount) (hl : -A.L ≤ J) (hu : J ≤ A.L) : A.skew J = 2*J := by
  rw [skew,abs_of_nonneg (by linarith only [hl] : 0 ≤ J+A.L),
    abs_of_nonpos (sub_nonpos.mpr hu)]
  ring

theorem skew_high (A : Mount) (hj : A.L ≤ J) : A.skew J = 2*A.L := by
  rw [skew,abs_of_nonneg (by linarith only [hj,A.span_pos] : 0 ≤ J+A.L),
    abs_of_nonneg (sub_nonneg.mpr hj)]
  ring

theorem skew_bounds (A : Mount) (J : ℝ) :
    -2*A.L ≤ A.skew J ∧ A.skew J ≤ 2*A.L := by
  have hh := abs_sub_abs_le_abs_sub (J+A.L) (J-A.L)
  have he := abs_sub_abs_le_abs_sub (J-A.L) (J+A.L)
  rw [show J+A.L-(J-A.L) = 2*A.L by ring,abs_of_pos (mul_pos zero_lt_two A.span_pos)] at hh
  rw [abs_sub_comm (J-A.L) (J+A.L),show J+A.L-(J-A.L) = 2*A.L by ring,
    abs_of_pos (mul_pos zero_lt_two A.span_pos)] at he
  exact ⟨by unfold skew; linarith only [he],hh⟩

theorem skew_mono (A : Mount) (hj : J ≤ K) : A.skew J ≤ A.skew K := by
  rcases le_total J (-A.L) with h|h
  · rw [A.skew_low h]
    exact (A.skew_bounds K).1
  rcases le_total A.L K with h'|h'
  · rw [A.skew_high h']
    exact (A.skew_bounds J).2
  rw [A.skew_center h (hj.trans h'),A.skew_center (h.trans hj) h']
  linarith

theorem dark_delta (A : Mount) (r J : ℝ) :
    A.darkest r J A.W-A.darkest r J (-A.W) = A.L*(A.secant-J)-r*A.skew J/2 := by
  rw [darkest,darkest,mul_neg,← sub_eq_add_neg,← chord,mark,mark,mul_neg,← sub_eq_add_neg]
  simp only [skew,L,add_sq,sq_abs]
  ring

theorem shift_range (A : Mount) (hr : 0 ≤ r) :
    A.L ≤ A.switch r → A.switch r+r ≤ A.secant := by
  intro hu
  by_cases h : A.L+r ≤ A.secant
  · rw [switch,ite_eq_left h]
    linarith
  rw [switch,ite_eq_right h] at hu
  have hl := add_pos_of_pos_of_nonneg A.span_pos hr
  rw [le_div_iff₀ hl] at hu
  linarith only [hu,mul_lt_mul_of_pos_left (lt_of_not_ge h) A.span_pos]

theorem switch_pos (A : Mount) (hr : 0 ≤ r) : 0 ≤ A.switch r := by
  rw [switch]
  split
  · linarith only [A.span_pos,‹A.L+r ≤ A.secant›]
  exact div_nonneg (mul_nonneg A.span_pos.le A.secant_nonneg)
    (add_nonneg A.span_pos.le hr)

theorem switch_eq (A : Mount) (hr : 0 ≤ r) :
    A.L*(A.secant-A.switch r)-r*A.skew (A.switch r)/2 = 0 := by
  have hh := A.switch_pos hr
  have hl := add_pos_of_pos_of_nonneg A.span_pos hr
  by_cases h : A.L+r ≤ A.secant
  · rw [switch,ite_eq_left h]
    rw [A.skew_high (by linarith only [h] : A.L ≤ A.secant-r)]
    ring
  rw [switch,ite_eq_right h] at hh ⊢
  have hu : A.L*A.secant/(A.L+r) ≤ A.L :=
    (div_le_iff₀ hl).mpr (mul_le_mul_of_nonneg_left (le_of_not_ge h) A.span_pos.le)
  rw [A.skew_center ((neg_nonpos.mpr A.span_pos.le).trans hh) hu]
  field_simp
  ring

theorem left_dark (hr : 0 ≤ r) (hj : J ≤ A.switch r) :
    A.lower r J = A.darkest r J (-A.W) := by
  rw [dark_corners,min_eq_left_iff,← sub_nonneg,dark_delta]
  linarith only [A.switch_eq hr,mul_le_mul_of_nonneg_left hj A.span_pos.le,
    mul_le_mul_of_nonneg_left (A.skew_mono hj) hr]

theorem right_dark (hr : 0 ≤ r) (hj : A.switch r ≤ J) :
    A.lower r J = A.darkest r J A.W := by
  rw [dark_corners,min_eq_right_iff,← sub_nonpos,dark_delta]
  linarith only [A.switch_eq hr,mul_le_mul_of_nonneg_left hj A.span_pos.le,
    mul_le_mul_of_nonneg_left (A.skew_mono hj) hr]

theorem first_contact (hr : 0 ≤ r) (hj : J ≤ A.switch r) (hl : J ≤ A.L) :
    A.mark (J-r) (-A.W) = A.lower r J := by
  rw [left_dark hr hj,darkest,mul_neg,← sub_eq_add_neg,← L,abs_of_nonpos (sub_nonpos.mpr hl),mark,L]
  ring

theorem middle_contact (hr : 0 ≤ r) (hj : J ≤ A.switch r) (hl : A.L ≤ J) :
    A.mark (J+r) (-A.W) = A.lower r J := by
  rw [left_dark hr hj,darkest,mul_neg,← sub_eq_add_neg,← L,abs_of_nonneg (sub_nonneg.mpr hl),mark,L]
  ring

theorem last_contact (hr : 0 ≤ r) (hj : A.switch r ≤ J) :
    A.mark (J+r) A.W = A.lower r J := by
  have hp := add_nonneg ((A.switch_pos hr).trans hj) A.span_pos.le
  rw [right_dark hr hj,darkest,← L,abs_of_nonneg hp,mark,L]
  ring

end Fusion.Geometry.Mount
