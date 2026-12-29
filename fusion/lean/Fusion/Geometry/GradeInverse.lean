module

public import Fusion.Geometry.LinearGrade
public import Fusion.Geometry.PlateInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}

theorem reading_cont (hj : j ∈ Icc O.lo O.hi) : Continuous (O.reading j) :=
  O.uniform_grade.1.1.comp (foot_continuous hj)

theorem reading_margin (hj : j ∈ Icc O.lo O.hi) (x : ℝ) :
    O.reading j x ∈ Icc (1/6) (5/6) := linear_margin (foot_trim hj x).1

theorem reading_order (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (hx : |x| ≤ O.H.R^2) :
    (x ≤ O.plate j y → O.reading j x ≤ O.linear y) ∧
    (O.plate j y ≤ x → O.linear y ≤ O.reading j x) := by
  have he := foot_exact hj hx
  have hp := plate_strict hj
  exact ⟨fun h => O.uniform_grade.1.2.1 ((hp.le_iff_le (foot_mem hj x) hy).mp (he.trans_le h)),
    fun h => O.uniform_grade.1.2.1 ((hp.le_iff_le hy (foot_mem hj x)).mp (h.trans_eq he.symm))⟩

theorem reading_cost (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (hx : |x| ≤ O.H.R^2) :
    |O.linear y-O.reading j x| ≤ |O.plate j y-x|/O.H.R/(6*O.H.R) := by
  have hr := O.H.span
  rw [reading,linear_difference hy (foot_mem hj x),abs_div,abs_of_pos (by positivity : 0 < 6*O.H.R)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := plate_dist hj hy (foot_mem hj x)
  rwa [foot_exact hj hx] at he

theorem slope_range (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) :
    O.slopeFactor j y ∈ Icc (1/(36*O.H.R^2)) (1/(6*O.H.R^2)) := by
  have hr := O.H.span
  have h := plate_limits hj hy
  have hp := hr.trans_le h.1
  unfold slopeFactor
  constructor <;> apply one_div_le_one_div_of_le (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left h.2 hr.le,sq_nonneg O.H.R]
  linarith only [mul_le_mul_of_nonneg_left h.1 hr.le]

theorem reading_rest (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (hx : |x| ≤ O.H.R^2) :
    |O.reading j x-O.linear y-O.slopeFactor j y*(x-O.plate j y)| ≤
      1/(6*O.H.R^4)*(x-O.plate j y)^2 := by
  have hr := O.H.span
  have hs := slope_range hj hy
  have hp := hr.trans_le (plate_limits hj hy).1
  have hn : 0 ≤ O.slopeFactor j y := le_trans (by positivity) hs.1
  have hd := plate_dist hj (foot_mem hj x) hy
  have he := O.plate_rest j y (O.foot j x)
  rw [foot_exact hj hx] at hd he
  rw [reading,linear_difference (foot_mem hj x) hy]
  calc
    _ = O.slopeFactor j y*|x-O.plate j y-deriv (O.plate j) y*(O.foot j x-y)| := by
      conv_rhs => rw [← abs_of_nonneg hn,← abs_mul]
      rw [← abs_neg]
      congr 1
      unfold slopeFactor
      field_simp
      ring
    _ ≤ 1/(6*O.H.R^2)*(O.foot j x-y)^2 := mul_le_mul hs.2 he (abs_nonneg _) (by positivity)
    _ ≤ 1/(6*O.H.R^2)*(|x-O.plate j y|/O.H.R)^2 := by
      rw [← sq_abs (O.foot j x-y)]
      gcongr
    _ = _ := by rw [div_pow,sq_abs]; ring

end Fusion.Geometry.Optic
