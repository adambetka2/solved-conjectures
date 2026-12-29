module

public import Fusion.Geometry.Thermometer

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}

def plateSum (O : Optic) (y : ℝ) := 91*O.H.R/32+5*y/4

def plateDiff (O : Optic) (j y : ℝ) := 123*O.H.R/32-3*y/4+j

theorem plate_form (O : Optic) (j y : ℝ) :
    O.plate j y = ((sin (O.k*O.plateSum y)/O.k)^2-(O.plateDiff j y)^2)/4 := by
  let B := O.field j
  let R := O.H.R
  have hs : B.X₀ (3*R) y+B.Y₀ (3*R) y = O.plateSum y := by
    simp only [B,R,Magnet.X₀,Magnet.Y₀,coordinate,stable,field,plateSum]
    ring
  have hd : B.X₀ (3*R) y-B.Y₀ (3*R) y = O.plateDiff j y := by
    simp only [B,R,Magnet.X₀,Magnet.Y₀,coordinate,stable,field,current,plateDiff]
    ring
  rw [← hs,← hd]
  change bentX O.k (B.X₀ (3*R) y) (B.Y₀ (3*R) y)*bentY O.k
    (B.X₀ (3*R) y) (B.Y₀ (3*R) y) = _
  unfold bentX bentY Geometry.bend
  ring

theorem sum_rate (O : Optic) (y : ℝ) : HasDerivAt O.plateSum (5/4) y := by
  simpa only [mul_one] using! (((hasDerivAt_id' y).const_mul 5).div_const 4).const_add (91*O.H.R/32)

theorem diff_rate (O : Optic) (j y : ℝ) : HasDerivAt (O.plateDiff j) (-(3/4)) y := by
  simpa only [mul_one] using! ((((hasDerivAt_id' y).const_mul 3).div_const 4).const_sub
    (123*O.H.R/32)).add_const j

theorem plate_rate (O : Optic) (j y : ℝ) : HasDerivAt (O.plate j)
    ((5*wave O.k (O.plateSum y)+3*O.plateDiff j y)/8) y := by
  rw [show O.plate j = _ from funext (O.plate_form j)]
  have hs := ((O.sum_rate y).const_mul O.k).sin.div_const O.k
  convert ((hs.fun_pow 2).sub ((O.diff_rate j y).fun_pow 2)).div_const 4 using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,wave]
  rw [mul_assoc (2:ℝ) O.k,Real.sin_two_mul]
  have := O.bend.1
  field_simp
  ring

theorem plate_second (O : Optic) (j y : ℝ) : HasDerivAt (deriv (O.plate j))
    ((25*cos (2*O.k*O.plateSum y)-9)/32) y := by
  rw [show deriv (O.plate j) = _ from funext fun y => (O.plate_rate j y).deriv]
  convert (((((wave_rate O.bend.1 _).comp y (O.sum_rate y)).const_mul 5).add
    ((O.diff_rate j y).const_mul 3))).div_const 8 using 1
  · rfl
  ring

theorem plate_smooth (O : Optic) (j : ℝ) : ContDiff ℝ 2 (O.plate j) := by
  rw [show O.plate j = _ from funext (O.plate_form j)]
  unfold plateSum plateDiff
  fun_prop

theorem plate_bow (hy : y ∈ O.extent) :
    |wave O.k (O.plateSum y)-O.plateSum y| ≤ O.H.R/8 ∧
    |sin (O.k*O.plateSum y)/O.k-O.plateSum y| ≤ O.H.R/8 := by
  have hr := O.H.span
  have hv : |O.plateSum y| ≤ 7*O.H.R := by
    unfold plateSum
    rw [abs_le]
    constructor <;> linarith only [hy.1,hy.2,hr]
  have h := O.third_cost (x := 7*O.H.R) (by positivity) (le_refl _)
  have hc := (wave_loss O.bend.1 (by positivity : 0 ≤ 7*O.H.R)).2
  have hw := bow_cap O.bend.1 hv
  have hb := bend_bound (x := O.plateSum y) (y := 0) O.bend (by simpa using hv : |O.plateSum y+0| ≤ 7*O.H.R)
  have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ O.bend.1.le O.bend.2 2)
    (by positivity : 0 ≤ (7*O.H.R)^3)
  simp only [bow,Geometry.bend,add_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hw hb
  constructor <;> linarith only [hw,hb,h,hc,hq,hr]

theorem plate_limits (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) :
    deriv (O.plate j) y ∈ Icc O.H.R (5*O.H.R) := by
  rw [(O.plate_rate j y).deriv]
  obtain ⟨hl,hu⟩ := abs_le.mp (plate_bow hy).1
  change j ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hj
  unfold plateSum plateDiff at *
  constructor <;> linarith only [hl,hu,hj.1,hj.2,hy.1,hy.2,O.H.span]

end Fusion.Geometry.Optic
