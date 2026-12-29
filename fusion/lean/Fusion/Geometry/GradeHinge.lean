module

public import Fusion.Geometry.GradeInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}

def compensated (O : Optic) (j y x : ℝ) :=
  Strip.green (O.linear y) (O.reading j x)+O.slopeFactor j y*max (x-O.plate j y) 0

def gradientAt (O : Optic) (j y x : ℝ) :=
  if x ≤ O.plate j y then (1-O.linear y)*O.slopeFactor j (O.foot j x)
  else O.slopeFactor j y-O.linear y*O.slopeFactor j (O.foot j x)

theorem compensated_cont (hj : j ∈ Icc O.lo O.hi) (y : ℝ) :
    Continuous (O.compensated j y) := by
  have := reading_cont hj
  unfold compensated Strip.green
  fun_prop

theorem gradient_cap (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (x : ℝ) :
    |O.gradientAt j y x| ≤ 1/O.H.R^2 := by
  have hs := slope_range hj (foot_mem hj x)
  have ht := slope_range hj hy
  have hr := O.H.span
  have hn : 0 ≤ O.slopeFactor j (O.foot j x) := le_trans (by positivity) hs.1
  have hp : 0 ≤ O.slopeFactor j y := le_trans (by positivity) ht.1
  have hg := O.uniform_grade.1.2.2 y
  have hv := mul_nonneg hg.1 hn
  have hu := mul_le_of_le_one_left hn hg.2
  have hw : 1/(6*O.H.R^2) ≤ 1/O.H.R^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [sq_nonneg O.H.R]
  rw [gradientAt,abs_le]
  split <;> constructor <;> linarith only [hn,hp,hv,hu,hs.2,ht.2,hw]

theorem compensated_left (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (hx : |x| ≤ O.H.R^2)
    (h : x ≤ O.plate j y) :
    O.compensated j y x = O.reading j x-O.linear y*O.reading j x := by
  rw [compensated,Strip.green,min_eq_right ((reading_order hj hy hx).1 h),
    max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]

theorem compensated_right (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (hx : |x| ≤ O.H.R^2)
    (h : O.plate j y ≤ x) :
    O.compensated j y x = O.linear y-O.linear y*O.reading j x+
      O.slopeFactor j y*(x-O.plate j y) := by
  rw [compensated,Strip.green,min_eq_left ((reading_order hj hy hx).2 h),
    max_eq_left (sub_nonneg.mpr h)]

theorem grade_cross (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent)
    (hx : |x| ≤ O.H.R^2) (h : |x-O.plate j y| ≤ |x-z|) :
    |O.reading j x-O.linear y-O.slopeFactor j y*(x-O.plate j y)| ≤
      1/(6*O.H.R^4)*(x-z)^2 := by
  refine (reading_rest hj hy hx).trans ?_
  have hr := O.H.span
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr h) (by positivity)

theorem grade_rest (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent)
    (hx : |x| ≤ O.H.R^2) (hz : |z| ≤ O.H.R^2) :
    |O.compensated j y x-O.compensated j y z-O.gradientAt j y z*(x-z)| ≤
      1/O.H.R^4*(x-z)^2 := by
  have hr := O.H.span
  obtain ⟨hl,hu⟩ := O.uniform_grade.1.2.2 y
  have he := reading_rest hj (foot_mem hj z) hx
  rw [foot_exact hj hz,← reading] at he
  let E := 1/(6*O.H.R^4)*(x-z)^2
  have hn : 0 ≤ E := by unfold E; positivity
  have ht := abs_le.mp (show |O.linear y*(O.reading j x-O.reading j z-
      O.slopeFactor j (O.foot j z)*(x-z))| ≤ E by
    rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans he)
  have ht' := abs_le.mp (show |(1-O.linear y)*(O.reading j x-O.reading j z-
      O.slopeFactor j (O.foot j z)*(x-z))| ≤ E by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans he)
  rw [abs_le,show 1/O.H.R^4*(x-z)^2 = 6*E by unfold E; ring,gradientAt]
  by_cases h : z ≤ O.plate j y
  · rw [ite_eq_left h,compensated_left hj hy hz h]
    rcases le_total x (O.plate j y) with q|q
    · rw [compensated_left hj hy hx q]
      constructor <;> linarith only [hn,ht'.1,ht'.2]
    have hc := grade_cross (z := z) hj hy hx (by
      rw [abs_of_nonneg (sub_nonneg.mpr q)]
      exact (sub_le_sub_left h x).trans (le_abs_self _))
    rw [compensated_right hj hy hx q]
    change _ ≤ E at hc
    constructor <;> linarith only [hn,ht'.1,ht'.2,(abs_le.mp hc).1,(abs_le.mp hc).2]
  rw [ite_eq_right h,compensated_right hj hy hz (le_of_not_ge h)]
  rcases le_total (O.plate j y) x with q|q
  · rw [compensated_right hj hy hx q]
    constructor <;> linarith only [hn,ht.1,ht.2]
  have hc := grade_cross (z := z) hj hy hx (by
    rw [abs_of_nonpos (sub_nonpos.mpr q)]
    exact (neg_le_neg (sub_le_sub_left (le_of_not_ge h) x)).trans (neg_le_abs _))
  rw [compensated_left hj hy hx q]
  change _ ≤ E at hc
  constructor <;> linarith only [hn,ht.1,ht.2,(abs_le.mp hc).1,(abs_le.mp hc).2]

end Fusion.Geometry.Optic
