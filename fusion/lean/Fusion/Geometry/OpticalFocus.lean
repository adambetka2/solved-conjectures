module

public import Fusion.Geometry.OpticalPose

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Probe Imaging MeasureTheory

variable {O : Optic} {A : Mount} {j J r x y z u v t h s Ω : ℝ} {c : Cell}

theorem focus_span (O : Optic) : O.focus ∈ Icc (449*O.H.R/1000) (451*O.H.R/1000) := by
  have hh := O.H.span
  have ha := bend_bound (x := 3*O.H.R/2) (y := 0) O.bend
    (show |3*O.H.R/2+0| ≤ 3*O.H.R/2 by rw [add_zero,abs_of_pos (by positivity)])
  have he : O.H.K^2*(3*O.H.R/2)^3/12 = 9*O.H.R/80000 := by
    unfold Bench.K
    field_simp
    ring
  rw [he,Geometry.bend,add_zero,abs_le,show O.k*(3*O.H.R/2) = 3*O.k*O.H.R/2 by ring] at ha
  have hn := O.bend.1
  have ht : O.focus = 3/10*(sin (3*O.k*O.H.R/2)/O.k) := by
    unfold focus
    field_simp
    ring
  rw [ht]
  constructor <;> linarith only [ha.1,ha.2,hh]

theorem focus_mem (O : Optic) : O.focus ∈ Icc O.lo O.hi := by
  unfold lo hi
  constructor <;> linarith only [O.focus_span.1,O.focus_span.2,O.H.span]

theorem central_slope (hc : O.matched j c) :
    deriv (sampleLabel c O.k) c.d = 5*(O.focus-j)/8 := by
  obtain ⟨_,_,_,_,_,hm,hd,he⟩ := geometry hc
  rw [(sample_first _ O.bend.1 _).deriv,Cell.sourceY,sub_self,mul_zero,sub_zero,hd,he,hm,
    show 2*O.k*((3*O.H.R/4+j)/2+(3*O.H.R/4-j)/2) = 3*O.k*O.H.R/2 by ring,focus]
  have := O.bend.1
  field_simp
  ring

theorem focused (hc : O.matched O.focus c) :
    deriv (sampleLabel c O.k) c.d = 0 := by
  rw [central_slope hc,sub_self,mul_zero,zero_div]

theorem feed_span (hc : O.matched O.focus c) :
    feed c O.k (sampleLabel c O.k c.d-O.W^2/2) (O.W^2/2) := by
  intro x hx
  obtain ⟨_,_,_,hb,hw,hm,_⟩ := geometry hc
  rw [hb,hw] at hx
  have he := label_quadratic O.bend.1 (show 0 < c.m by rw [hm]; norm_num)
    (show c.m ≤ 1 by rw [hm]; norm_num) c.d x
  rw [focused hc,zero_mul,hm] at he
  have hi := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hi
  rw [abs_le,W]
  constructor <;> linarith only [he.1,he.2,hi,sq_nonneg (x-c.d)]

theorem transverse_min (hc : O.matched O.lo c) (hx : |x-c.d| ≤ c.w+c.b) :
    O.H.R/64 ≤ deriv (sampleLabel c O.k) x := by
  obtain ⟨_,_,_,hb,hw,hm,_⟩ := geometry hc
  have h₁ : 0 < c.m := by rw [hm]; norm_num
  have h₂ : c.m ≤ 1 := by rw [hm]; norm_num
  rw [hb,hw] at hx
  have hh : O.H.R/32 ≤ deriv (sampleLabel c O.k) c.d := by
    rw [central_slope hc,lo]
    linarith only [O.focus_span.1,O.H.span]
  rcases le_total c.d x with h|h
  · have hb := (slope_drop O.bend.1 h₁ h₂ h).2
    linarith only [hh,hb,(abs_le.mp hx).2,O.narrow]
  have hb := (slope_drop O.bend.1 h₁ h₂ h).1
  linarith only [hh,hb,mul_nonneg (mul_pos zero_lt_two h₁).le (sub_nonneg.mpr h),O.H.span]

theorem profiles (hc : O.matched j c) : O.aperture j c := by
  constructor
  · rintro rfl
    refine ⟨focused hc,feed_span hc,?_⟩
    intro ht
    obtain ⟨_,_,_,hb,hw,_⟩ := geometry hc
    rw [hw,hb,sub_self,abs_zero,add_zero]
    exact ⟨by linarith only [ht,O.arm],ht⟩
  rintro rfl x hx
  exact transverse_min hc hx

end Fusion.Geometry.Optic
