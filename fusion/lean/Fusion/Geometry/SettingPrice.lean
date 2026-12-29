module

public import Fusion.Geometry.PeakPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

theorem position_charge (A : Mount) (hr : 0 ≤ r) (J : ℝ) :
    r*(|J|+A.L) ≤ A.fixedWidth r J := by
  rcases le_total 0 J with h|h
  · have hh := width_witness (first_setting hr J) A.end_mem (last_setting hr J) A.end_mem
    rw [abs_of_nonneg h,L]
    unfold mark at hh
    linarith only [hh]
  have hh := width_witness (last_setting hr J) A.start_mem (first_setting hr J) A.start_mem
  rw [abs_of_nonpos h,L]
  unfold mark at hh
  linarith only [hh]

theorem square_charge (A : Mount) (hr : 0 ≤ r) (J : ℝ) :
    r^2/4 ≤ A.fixedWidth r J := by
  have hh := width_witness (middle_setting hr J) A.center_mem (last_setting hr J) A.center_mem
  have hg := width_witness (middle_setting hr J) A.center_mem (first_setting hr J) A.center_mem
  unfold mark at hh hg
  linarith only [hh,hg]

theorem mark_charge (hu : u ∈ settings J r) (hx : x ∈ A.raw) :
    |A.mark u x-A.mark J x| ≤ r*(|J|+A.L+r/2)/2 := by
  have hr : |u-J| ≤ r := abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hh : |J+A.n*x+(u-J)/2| ≤ |J|+A.L+r/2 := by
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl (abs_le.mpr (scale_mem hx)))) ?_)
    rw [abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right hr zero_le_two
  rw [show A.mark u x-A.mark J x = -(u-J)*(J+A.n*x+(u-J)/2)/2 by unfold mark; ring,
    abs_div,abs_mul,abs_neg,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul hr hh (abs_nonneg _)
      ((abs_nonneg _).trans hr)) zero_le_two

theorem position_cap (A : Mount) (hr : 0 ≤ r) (J : ℝ) :
    A.fixedWidth r J ≤ A.readWidth r J+r*(|J|+A.L+r/2) := by
  obtain ⟨x,hx,u,hu,he⟩ := A.high_exists hr J
  obtain ⟨y,hy,v,hv,hg⟩ := A.low_exists hr J
  rw [fixedWidth,← he,← hg]
  linarith only [within (middle_setting hr J) hx hy,
    (abs_le.mp (mark_charge hu hx)).2,(abs_le.mp (mark_charge hv hy)).1]

theorem price_bounds (A : Mount) (hr : 0 ≤ r) (J : ℝ) : A.prices r J :=
  ⟨max_le (A.center_cost r J) (A.width_floor r J),A.width_cap hr J,
    max_le (A.shared_ge hr J) (max_le (A.position_charge hr J) (A.square_charge hr J)),
    A.position_cap hr J⟩

end Fusion.Geometry.Mount
