module

public import Fusion.Transport.CentralRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ β e ω Ω Θ K l x y R Q a : ℝ} {f g : ℝ → ℝ}

def root (a x : ℝ) : ℝ := √(a^2+x^2)

theorem root_smooth (ha : 0 < a) : ContDiff ℝ 2 (root a) :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun t => (show (0:ℝ) < a^2+t^2 by positivity).ne')

theorem root_pos (ha : 0 < a) (x : ℝ) : 0 < root a x := by unfold root; positivity

theorem root_sq (a x : ℝ) : (root a x)^2 = a^2+x^2 := sq_sqrt (by positivity)

theorem root_le (ha : 0 < a) (x : ℝ) :
    a ≤ root a x ∧ |x| ≤ root a x ∧ root a x ≤ a+|x| := by
  refine ⟨(le_sqrt ha.le (by positivity)).mpr (le_add_of_nonneg_right (by positivity)),
    abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)),(sqrt_le_left (by positivity)).mpr ?_⟩
  linarith only [sq_abs x,mul_nonneg ha.le (abs_nonneg x)]

theorem root_derivative (ha : 0 < a) (x : ℝ) : HasDerivAt (root a) (x/root a x) x := by
  have hv : HasDerivAt (fun t => a^2+t^2) (2*x) x := by
    simpa using (((hasDerivAt_id' x).fun_pow 2).const_add (a^2))
  have hh := hv.sqrt (show a^2+x^2 ≠ 0 by positivity)
  have hp := root_pos ha x
  change HasDerivAt (root a) (2*x/(2*root a x)) x at hh
  rwa [show 2*x/(2*root a x) = x/root a x by field_simp] at hh

theorem root_second (ha : 0 < a) (x : ℝ) : deriv (deriv (root a)) x = a^2/(root a x)^3 := by
  have hp := root_pos ha x
  have hh := ((hasDerivAt_id' x).div (root_derivative ha x) hp.ne').deriv
  rw [show deriv (root a) = (fun t => t) / root a from funext fun t => (root_derivative ha t).deriv,hh]
  field_simp
  linarith only [root_sq a x]

theorem root_run (ha : 0 < a) (k θ e β ω x y : ℝ) :
    axisRate k θ a e β ω (root a) x y =
      axisNoise k θ a x y*(a^2/(root a x)^3) +
      (alongRate k θ x y+change k θ x y+β*gain k θ x y)*(x^2/root a x) +
      (e*ω*gain k θ x y*y-a^2*k^2*(x+y))*(x/root a x) := by
  rw [axisRate,root_second ha,(root_derivative ha _).deriv,axisSpeed,axisResidual]
  ring

theorem root_upper (h : inBox S x y) (ha : admissible S k θ) :
    axisNoise k θ S.a x y*(S.a^2/(root S.a x)^3) ≤ S.a^2/root S.a x := by
  have hh := root_pos S.layer x
  have he := (h.noise ha).2.trans_eq (root_sq S.a x).symm
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ S.a^2/(root S.a x)^3)).trans_eq (by field_simp)

theorem root_lower (h : inBox S x y) (ha : admissible S k θ) :
    root S.a x/2 ≤ axisNoise k θ S.a x y*(S.a^2/(root S.a x)^3)+x^2/root S.a x := by
  have hh := root_pos S.layer x
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (h.noise ha).1
    (by positivity : 0 ≤ S.a^2/(root S.a x)^3)) le_rfl)
  field_simp
  rw [show root S.a x^4 = (S.a^2+x^2)^2 by rw [← root_sq]; ring,root_sq]
  linarith only [sq_nonneg (S.a^2),sq_nonneg (x^2)]

theorem root_abs (h : inBox S x y) (ha : admissible S k θ) (hk : S.a ≤ K)
    (he : |e| = 1) (ho : |ω| ≤ Ω) {A : ℝ} (hb : |β| ≤ A) :
    |axisRate k θ S.a e β ω (root S.a) x y| ≤
      K+(A*(S.R+S.Q)+velocityCap S.R S.Q Ω K) := by
  have hp := root_pos S.layer x
  have hl := (root_le S.layer x).1
  have hu : S.a^2/root S.a x ≤ S.a := (div_le_iff₀ hp).mpr
    (by simpa only [sq] using mul_le_mul_of_nonneg_left hl S.layer.le)
  have hv : |x/root S.a x| ≤ 1 := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr (root_le S.layer x).2.1
  rw [axisRate,root_second S.layer,(root_derivative S.layer _).deriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (mul_nonneg (h.cap ha hk).1 (by positivity))]
    exact (root_upper h ha).trans (hu.trans hk)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (h.speed ha hk he ho hb)

theorem root_error (ha : admissible S k θ) (h : inBox S x y)
    (he : |e| = 1) (ho : |ω| ≤ 1/100) (hc : k^2*S.a^2 ≤ 1/100) :
    |(e*ω*gain k θ x y*y-S.a^2*k^2*(x+y))*(x/root S.a x)| ≤ (|x|+|y|)/50 := by
  have hp := root_pos S.layer x
  have hv : |x/root S.a x| ≤ 1 := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr (root_le S.layer x).2.1
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (central_error ha h he ho hc)

theorem root_gradient (ha : admissible S k θ) (ht : θ ≤ Θ) (h : inBox S x y)
    (he : |e| = 1) (ho : |ω| ≤ 1/100) (hc : k^2*S.a^2 ≤ 1/100)
    (hb : 3/2 ≤ β) (hs : x^2+y^2 ≤ centralSize S.R S.Q Θ) :
    root S.a x/2-(|x|+|y|)/50 ≤ axisRate k θ S.a e β ω (root S.a) x y ∧
    axisRate k θ S.a e (-β) ω (root S.a) x y ≤
      (7/5*S.a-2/5*root S.a x)+(|x|+|y|)/50 := by
  have hp := root_pos S.layer x
  obtain ⟨hl,hu⟩ := central_rate ha ht hs
  obtain ⟨_,hg,hg',_⟩ := h.regular ha ht
  have hw := mul_le_mul hb (hl.trans hg) (by norm_num) (by linarith only [hb])
  have h₁ : 1 ≤ alongRate k θ x y+change k θ x y+β*gain k θ x y :=
    by linarith only [hl,(abs_le.mp hu).1,hw]
  have h₂ : alongRate k θ x y+change k θ x y+(-β)*gain k θ x y ≤ -(2/5) :=
    by linarith only [hg,hg',(abs_le.mp hu).2,hw]
  have he' := abs_le.mp (root_error ha h he ho hc)
  rw [root_run S.layer,root_run S.layer]
  constructor
  · linarith only [he'.1,root_lower h ha,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ x^2/root S.a x)]
  · have hj : S.a^2/root S.a x ≤ S.a := (div_le_iff₀ hp).mpr
      (by simpa only [sq] using mul_le_mul_of_nonneg_left (root_le S.layer x).1 S.layer.le)
    have hi : S.a^2/root S.a x+x^2/root S.a x = root S.a x := by
      rw [← add_div,← root_sq,sq,mul_div_cancel_right₀ _ hp.ne']
    linarith only [he'.2,hj,hi,root_upper h ha,
      mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ x^2/root S.a x)]

theorem axis_scale (k θ a e β ω : ℝ) (hf : ContDiff ℝ 2 f) (c x y : ℝ) :
    axisRate k θ a e β ω (fun t => c*f t) x y = c*axisRate k θ a e β ω f x y := by
  have hd : deriv (fun t => c*f t) = fun t => c*deriv f t :=
    funext fun _ => deriv_const_mul c (hf.differentiable (by decide) _)
  rw [axisRate,axisRate,hd,deriv_const_mul _ ((deriv_smooth hf).differentiable one_ne_zero _)]
  ring

end Island

end Fusion.Transport
