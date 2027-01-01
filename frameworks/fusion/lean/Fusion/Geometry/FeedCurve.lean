module

public import Fusion.Geometry.FeedAxis

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

theorem angle_le (hx : x ∈ A.raw) : |2*A.k*(A.P+(1-A.c.m)*x)| ≤ π/2 := by
  have hh : A.P+(1-A.c.m)*|x| ≤ A.c.R+A.c.Q := by
    have hu := A.c.insideY
    rw [abs_of_pos A.slope] at hu
    have hy : |x| ≤ A.c.w+A.c.b := abs_le.mpr hx
    unfold P
    nlinarith only [abs_add_le A.c.d A.c.c,A.c.insideX,hu,hy,
      mul_nonneg A.slope.le (abs_nonneg x),mul_nonneg A.slope.le A.c.thickness,
      mul_nonneg A.slope.le A.c.width.le]
  have hi := abs_add_le A.P ((1-A.c.m)*x)
  rw [abs_of_nonneg (show 0 ≤ A.P from abs_nonneg _),abs_mul,abs_of_nonneg
    (sub_nonneg.mpr A.tilt)] at hi
  rw [abs_mul,abs_of_pos (mul_pos zero_lt_two A.bend)]
  refine (mul_le_mul_of_nonneg_left (hi.trans hh) (mul_pos zero_lt_two A.bend).le).trans ?_
  linarith only [A.small,Real.two_le_pi]

theorem bend_sine (hx : x ∈ A.raw) (hy : y ∈ A.raw) (hd : x ≤ y) :
    sin (2*A.k*(A.P+(1-A.c.m)*x)) ≤ sin (2*A.k*(A.P+(1-A.c.m)*y)) := by
  refine sin_le_sin_of_le_of_le_pi_div_two (abs_le.mp (angle_le hx)).1
    (abs_le.mp (angle_le hy)).2 ?_
  gcongr
  · exact (mul_pos zero_lt_two A.bend).le
  exact sub_nonneg.mpr A.tilt

theorem secant_nonneg (A : Mount) : 0 ≤ A.secant := by
  have hl := abs_le.mp (angle_le A.start_mem)
  have hu := abs_le.mp (angle_le A.end_mem)
  let a := A.k*(A.P+(1-A.c.m)*(-A.W))
  let b := A.k*(A.P+(1-A.c.m)*A.W)
  have he : |sin a| ≤ sin b := by
    have hp : a ≤ b := by
      unfold a b
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (neg_le_self A.width_pos.le) (sub_nonneg.mpr A.tilt))) A.bend.le
    have hq : -a ≤ b := by
      unfold a b
      linarith only [mul_nonneg A.bend.le (show 0 ≤ A.P from abs_nonneg _)]
    rw [abs_le]
    constructor
    · rw [neg_le,← sin_neg]
      apply sin_le_sin_of_le_of_le_pi_div_two _ _ hq <;> simp only [a,b] <;>
        linarith only [hl.2,hu.2,pi_pos]
    apply sin_le_sin_of_le_of_le_pi_div_two _ _ hp <;> simp only [a,b] <;>
      linarith only [hl.1,hu.2,pi_pos]
  have hf := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hf
  unfold secant
  apply div_nonneg _ A.span_pos.le
  apply sub_nonneg.mpr
  unfold arc
  rw [div_pow,div_pow]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hf (sq_nonneg _)) (by norm_num)

theorem chord (A : Mount) (j : ℝ) :
    A.mark j A.W-A.mark j (-A.W) = A.L*(A.secant-j) := by
  rw [mul_sub,secant,mul_div_cancel₀ _ A.span_pos.ne',mark,mark,L]
  ring

theorem secant_start (A : Mount) : 0 < A.rate A.secant (-A.W) := by
  have h₁ := (A.curve A.secant (-A.W) A.W).2
  rw [chord,sub_self,mul_zero] at h₁
  have hp := sub_pos.mpr (neg_lt_self A.width_pos)
  exact pos_of_mul_pos_left (by linarith only [h₁,mul_pos A.slope (sq_pos_of_pos hp)] :
    0 < A.rate A.secant (-A.W)*(A.W- -A.W)) hp.le

theorem flattening (hx : x ∈ A.raw) (hj : j+A.n*x ≤ A.secant-A.L) :
    0 < A.rate j x := by
  have hi := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bend_sine A.start_mem hx hx.1) (sub_nonneg.mpr A.tilt))
    (mul_pos (by norm_num : (0:ℝ) < 4) A.bend).le
  have hh := mul_le_mul_of_nonneg_left hj A.pitch_pos.le
  have hu := A.secant_start
  unfold rate at hu ⊢
  unfold L at hh
  linarith only [hh,hi,hu]

theorem climb (hx : x ∈ A.raw) (hd : x < A.W) (hp : 0 < A.rate j x) :
    ∃ y ∈ A.raw, A.mark j x < A.mark j y := by
  let d := min (A.W-x) (A.rate j x/2)
  have he : 0 < d := lt_min (sub_pos.mpr hd) (half_pos hp)
  have ha : d ≤ A.W-x := min_le_left _ _
  have hb : d ≤ A.rate j x/2 := min_le_right _ _
  refine ⟨x+d,⟨by linarith only [hx.1,he],by linarith only [ha]⟩,?_⟩
  have hh := (A.curve j x (x+d)).1
  rw [add_sub_cancel_left] at hh
  linarith only [hh,mul_pos he (show 0 < A.rate j x-d by linarith only [hp,hb])]

end Fusion.Geometry.Mount
