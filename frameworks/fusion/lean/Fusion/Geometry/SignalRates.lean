module

public import Fusion.Geometry.PlateSandwich

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}
variable {B : FlightBox} {E M V : ℝ}

theorem spot_pos (O : Optic) (hs : 0 < s) (d : ℝ) : 0 < O.spotRate s d := by
  have := O.smear
  unfold spotRate
  positivity

theorem peak_pos (O : Optic) (hs : 0 < s) : 0 < O.peakRate s := by
  unfold peakRate
  positivity

theorem spot_boost (O : Optic) (hc : 1 ≤ C) (hs : 0 < s) (hd : 0 ≤ d) :
    O.spotRate (C*s) d ≤ C^2*O.spotRate s d := by
  have := O.smear
  have hp := zero_lt_one.trans_le hc
  have hu := le_mul_of_one_le_left hs.le hc
  rw [spotRate,spotRate,mul_pow,← mul_div_assoc]
  gcongr

theorem expand_ratio (hc : 0 < C) (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hh : v ≤ max 1 C*u) :
    C*contraction C*(s^2/(s+u)) ≤ (C*s)^2/(C*s+v) := by
  obtain ⟨hl,hr,he⟩ := contraction_range hc
  have hi := mul_le_mul_of_nonneg_left hh hl.le
  rw [← mul_assoc,he] at hi
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_of_le_one_left (mul_pos hc hs).le hr
  linarith only [mul_le_mul_of_nonneg_right (add_le_add ht hi)
    (by positivity : 0 ≤ C*s^2)]

theorem spot_expand (O : Optic) (hc : 0 < C) (hs : 0 < s) (hd : 0 ≤ d) :
    C*contraction C*O.spotRate s d ≤ O.spotRate (C*s) d := by
  have := O.smear
  apply expand_ratio hc hs (by positivity) (by positivity)
  have he : C*s+d ≤ max 1 C*(s+d) := by
    linarith only [mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C) hs.le,
      mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) C) hd]
  have hv := scale_root (zero_lt_one.trans_le (le_max_left (1:ℝ) C)) (s+d)
  rw [max_eq_right (le_max_left (1:ℝ) C)] at hv
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt he).trans hv) O.smear

theorem peak_expand (O : Optic) (hc : 0 < C) (hs : 0 < s) :
    C*contraction C*O.peakRate s ≤ O.peakRate (C*s) :=
  expand_ratio hc hs (sq_nonneg _) (sq_nonneg _)
    (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))

theorem contract_ratio (hs : 0 < s) (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : t ≤ K*s) (hh : t*u ≤ s*v) :
    t^2/(t+v) ≤ K*(s^2/(s+u)) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh ht.le,
    mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ s*(t+v))]

theorem peak_contract (O : Optic) (hs : 0 < s) (ht : 0 < t) (hK : K ≤ 1) (hk : t ≤ K*s) :
    O.peakRate t ≤ K*O.peakRate s :=
  contract_ratio hs ht (sq_nonneg _) (sq_nonneg _) hk (mul_le_mul_of_nonneg_right
    (hk.trans (mul_le_of_le_one_left hs.le hK)) (sq_nonneg _))

theorem spot_contract (O : Optic) (hs : 0 < s) (ht : 0 < t) (hK : K ≤ 1)
    (hk : t ≤ K*s) (hd : 0 ≤ d) :
    O.spotRate t d ≤ K*O.spotRate s d := by
  have hw := O.smear
  apply contract_ratio hs ht (by positivity) (by positivity) hk
  rw [mul_left_comm t,mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ hw
  apply le_of_sq_le_sq _ (by positivity)
  have he := hk.trans (mul_le_of_le_one_left hs.le hK)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos hs ht).le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le he 2) hd]

theorem spot_near (O : Optic) (hs : 0 < s) (hd : d ≤ O.w^2) :
    O.peakRate s ≤ 2*O.spotRate s d := by
  have hw := O.smear
  have he : O.w*√(s+d) ≤ s+O.w^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl hd)) hw) ?_
    have ht : O.w ≤ √(s+O.w^2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hs.le)
    exact (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
  rw [peakRate,spotRate,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg s),mul_nonneg (sq_nonneg O.w) (sq_nonneg s)]

end Fusion.Geometry.Optic
