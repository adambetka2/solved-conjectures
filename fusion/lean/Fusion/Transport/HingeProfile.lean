module

public import Fusion.Transport.Hinge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {x v d : ℝ}

def roundUp (x : ℝ) : ℝ := (rise 3 (x+1)-2*rise 3 x+rise 3 (x-1))/6

def rounding (x : ℝ) : ℝ := roundUp x-x*deriv roundUp x

def bentHinge (v d x : ℝ) : ℝ := d*roundUp ((x-v)/d)

theorem round_smooth : ContDiff ℝ 2 roundUp := by
  have hh : ContDiff ℝ 2 (rise 3) := rise_smooth le_rfl
  exact (((hh.comp (contDiff_id.add contDiff_const)).sub (contDiff_const.mul hh)).add
    (hh.comp (contDiff_id.sub contDiff_const))).div_const _

theorem round_first (x : ℝ) :
    deriv roundUp x = (rise 2 (x+1)-2*rise 2 x+rise 2 (x-1))/2 := by
  have h₁ := (rise_deriv 1 (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  have h₂ := (rise_deriv 1 (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
  have he := ((h₁.sub ((rise_deriv 1 x).const_mul 2)).add h₂).div_const 6
  refine he.deriv.trans ?_
  norm_num
  ring

theorem round_second (x : ℝ) :
    deriv (deriv roundUp) x = rise 1 (x+1)-2*rise 1 x+rise 1 (x-1) := by
  have h₁ := (rise_deriv 0 (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  have h₂ := (rise_deriv 0 (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
  have he := ((h₁.sub ((rise_deriv 0 x).const_mul 2)).add h₂).div_const 2
  rw [funext round_first]
  refine he.deriv.trans ?_
  norm_num
  ring

theorem round_formula (x : ℝ) :
    roundUp x = max x 0+rise 3 (1-|x|)/6 ∧
    rounding x = rise 2 (1-|x|)*(1+2*|x|)/6 ∧
    deriv (deriv roundUp) x = max (1-|x|) 0 ∧
    (x ≤ 0 → deriv roundUp x = rise 2 (1-|x|)/2) ∧
    (0 ≤ x → deriv roundUp x = 1-rise 2 (1-|x|)/2) := by
  rw [round_second,rounding,round_first]
  unfold roundUp rise
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx,max_eq_right hx,max_eq_right (by linarith only [hx] : x-1 ≤ 0)]
    rcases le_total (x+1) 0 with h|h
    · rw [max_eq_right h,max_eq_right (by linarith only [h] : 1- -x ≤ 0)]
      refine ⟨by ring,by ring,by ring,fun _ => by ring,fun h' => ?_⟩
      linarith only [h',h]
    rw [max_eq_left h,max_eq_left (by linarith only [h] : 0 ≤ 1- -x)]
    refine ⟨by ring,by ring,by ring,fun _ => by ring,fun h' => ?_⟩
    rw [le_antisymm hx h']
    ring
  rw [abs_of_nonneg hx,max_eq_left hx,max_eq_left (by linarith only [hx] : 0 ≤ x+1)]
  rcases le_total (x-1) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith only [h] : 0 ≤ 1-x)]
    refine ⟨by ring,by ring,by ring,fun h' => ?_,fun _ => by ring⟩
    rw [le_antisymm h' hx]
    ring
  rw [max_eq_left h,max_eq_right (by linarith only [h] : 1-x ≤ 0)]
  refine ⟨by ring,by ring,by ring,fun h' => ?_,fun _ => by ring⟩
  linarith only [h',h]

theorem round_range (x : ℝ) :
    0 ≤ deriv roundUp x ∧ deriv roundUp x ≤ 1 ∧ 0 ≤ rounding x ∧
      rounding x ≤ deriv (deriv roundUp) x ∧ 0 ≤ deriv (deriv roundUp) x := by
  obtain ⟨_,hg,he,hl,hr⟩ := round_formula x
  have hp := le_max_right (1-|x|) 0
  have hu : max (1-|x|) 0 ≤ 1 := max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  have hs : rise 2 (1-|x|) ≤ 1 := pow_le_one₀ hp hu
  have hn : 0 ≤ rise 2 (1-|x|) := sq_nonneg _
  rw [hg,he]
  refine ⟨?_,?_,div_nonneg (mul_nonneg hn (by positivity)) (by norm_num),?_,hp⟩
  · rcases le_total x 0 with h|h
    · rw [hl h]; positivity
    rw [hr h]; linarith only [hs]
  · rcases le_total x 0 with h|h
    · rw [hl h]; linarith only [hs]
    rw [hr h]; linarith only [hn]
  rcases le_total |x| 1 with h|h
  · have h₁ : rise 2 (1-|x|) ≤ max (1-|x|) 0 := by
      rw [rise,sq]
      exact mul_le_of_le_one_right hp hu
    linarith only [h₁,hp,mul_le_mul_of_nonneg_right h hn]
  simp [rise,max_eq_right (sub_nonpos.mpr h)]


theorem hinge_formula (hd : 0 < d) (v x : ℝ) :
    bentHinge v d x = max (x-v) 0 + d*(rise 3 (1-|(x-v)/d|)/6) := by
  rw [bentHinge,(round_formula _).1,mul_add,mul_max_of_nonneg _ _ hd.le,mul_zero,
    mul_div_cancel₀ _ hd.ne']

theorem hinge_gap (hd : 0 < d) (v x : ℝ) :
    max (x-v) 0 ≤ bentHinge v d x ∧ bentHinge v d x ≤ max (x-v) 0+d*kernel v d x := by
  have hh : 0 ≤ rise 3 (1-|(x-v)/d|) := pow_nonneg (le_max_right _ _) _
  rw [hinge_formula hd]
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ hd.le)⟩
  rcases le_total |x-v| d with hx|hx
  · have hs : rise 3 (1-|(x-v)/d|) ≤ 1 :=
      pow_le_one₀ (le_max_right _ _) (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one)
    linarith only [hs,kernel_half hd hx]
  have hx' : 1-|(x-v)/d| ≤ 0 := by
    rw [abs_div,abs_of_pos hd]
    exact sub_nonpos.mpr ((one_le_div hd).mpr hx)
  simpa only [rise,max_eq_right hx',ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div] using (kernel_pos v d x).le

theorem hinge_cap (hd : 0 < d) (v x : ℝ) : bentHinge v d x ≤ max (x-v) 0+d :=
  (hinge_gap hd v x).2.trans (add_le_add le_rfl (mul_le_of_le_one_right hd.le (kernel_one _ _ _)))

theorem hinge_spot {r : ℝ} (hr : 0 < r) (hd : r ≤ d) (v x : ℝ) :
    max (x-v) 0+r/48*lowLabel (r/4) (x-v) ≤ bentHinge v d x := by
  have hp := hr.trans_le hd
  rw [hinge_formula hp]
  apply add_le_add le_rfl
  rcases le_total |x-v| (2*(r/4)) with h|h
  · have he : |(x-v)/d| ≤ 1/2 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      linarith only [h,hd]
    have hn : (1/2)^3 ≤ rise 3 (1-|(x-v)/d|) :=
      pow_le_pow_left₀ (by norm_num) (le_max_of_le_left (by linarith only [he])) 3
    have hl := mul_le_of_le_one_right (show 0 ≤ r/48 by positivity) (lowLabel_range (r/4) (x-v)).2
    linarith only [hl,hd,mul_le_mul_of_nonneg_left hn hp.le]
  rw [lowLabel_zero (by positivity) h,mul_zero]
  unfold rise
  positivity

theorem hinge_smooth (v d : ℝ) : ContDiff ℝ 2 (bentHinge v d) :=
  contDiff_const.mul (round_smooth.comp ((contDiff_id.sub contDiff_const).div_const d))

theorem hinge_rates (hd : 0 < d) (v x : ℝ) :
    0 ≤ deriv (bentHinge v d) x ∧ deriv (bentHinge v d) x ≤ 1 ∧
    0 ≤ deriv (deriv (bentHinge v d)) x ∧
    deriv (deriv (bentHinge v d)) x ≤ 2*kernel v d x/d := by
  have hh (t : ℝ) := ((hasDerivAt_id' t).sub_const v).div_const d
  have h₁ (t : ℝ) : deriv (bentHinge v d) t = deriv roundUp ((t-v)/d) := by
    have he := ((round_smooth.differentiable (by decide) ((t-v)/d)).hasDerivAt.comp t (hh t)).const_mul d
    refine he.deriv.trans ?_
    field_simp
  have h₂ : deriv (deriv (bentHinge v d)) x = deriv (deriv roundUp) ((x-v)/d)/d := by
    rw [funext h₁]
    have he := (((deriv_smooth round_smooth).differentiable one_ne_zero ((x-v)/d)).hasDerivAt.comp x
      (hh x)).deriv
    exact he.trans (by ring)
  obtain ⟨hl,hu,_,_,hp⟩ := round_range ((x-v)/d)
  rw [h₂,h₁]
  refine ⟨hl,hu,div_nonneg hp hd.le,div_le_div_of_nonneg_right ?_ hd.le⟩
  rw [(round_formula _).2.2.1]
  rcases le_total |x-v| d with hx|hx
  · exact (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one).trans
      (by linarith only [kernel_half hd hx])
  have he : 1 ≤ |(x-v)/d| := by
    rw [abs_div,abs_of_pos hd]
    exact (one_le_div hd).mpr hx
  rw [max_eq_right (sub_nonpos.mpr he)]
  exact mul_nonneg (by norm_num) (kernel_pos _ _ _).le

end Island

end Fusion.Transport
