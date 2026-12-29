module

public import Fusion.Geometry.GreenCharge
public import Fusion.Transport.RootDrift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open MeasureTheory CellTest

variable {c : Cell} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {r : ℝ → ℝ}
    {β ω ρ t δ : ℝ}

variable {A : ℝ}

def profile (A t δ z : ℝ) : ℝ :=
  (t + part A z - root δ (part A z-t))/2 - t*part A z

theorem profile_smooth (hd : 0 < δ) (A t : ℝ) : ContDiff ℝ 2 (profile A t δ) := by
  have hp : ContDiff ℝ 2 (part A) := by unfold part; fun_prop
  have hr := root_smooth hd
  unfold profile
  fun_prop

theorem profile_round (hd : 0 < δ) (A t z : ℝ) :
    profile A t δ z ≤ green t (part A z) ∧ green t (part A z) ≤ profile A t δ z + δ/2 := by
  have he : min t (part A z) = (t + part A z - |part A z-t|)/2 := by
    rcases le_total t (part A z) with h|h
    · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  obtain ⟨hl,hu⟩ := (root_le hd (part A z-t)).2
  rw [green,he,profile]
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem part_rate (A x : ℝ) : HasDerivAt (part A) (1/(2*A)) x := by
  have hh := ((((hasDerivAt_id' x).div_const A).const_add 1).div_const 2)
  convert hh using 1
  · rfl
  ring

theorem green_rate (hd : 0 < δ) (A t z : ℝ) :
    deriv (profile A t δ) z =
      ((1-deriv (root δ) (part A z-t))/2-t) * (1/(2*A)) := by
  have hp := part_rate A z
  have hr := ((root_smooth hd).differentiable (by decide) (part A z-t)).hasDerivAt
  have hh := ((((hp.const_add t).sub (hr.comp z (hp.sub_const t))).div_const 2).sub
    (hp.const_mul t)).deriv
  convert hh using 1
  · rfl
  ring

theorem green_second (hd : 0 < δ) (A t z : ℝ) :
    deriv (deriv (profile A t δ)) z =
      -(δ^2/(root δ (part A z-t))^3)/(8*A^2) := by
  have hh : ContDiff ℝ 1 (deriv (root δ)) := (root_smooth hd).deriv'
  have hr := (hh.differentiable (by decide) (part A z-t)).hasDerivAt
  have he := (((((hr.comp z ((part_rate A z).sub_const t)).const_sub 1).div_const 2).sub_const
    t).mul_const (1/(2*A))).deriv
  rw [show deriv (profile A t δ) =
      fun x => ((1-deriv (root δ) (part A x-t))/2-t) * (1/(2*A)) from
    funext (green_rate hd A t)]
  rw [root_second hd] at he
  convert he using 1
  · rfl
  ring

theorem profile_rate (ha : 0 < A) (ht : t ∈ Icc (0:ℝ) 1) (hd : 0 < δ) (z : ℝ) :
    |deriv (profile A t δ) z| ≤ 1/(2*A) ∧
    -(1/(8*A^2*δ)) ≤ deriv (deriv (profile A t δ)) z ∧
    deriv (deriv (profile A t δ)) z ≤ 0 := by
  let y := part A z-t
  have hr := root_pos hd y
  obtain ⟨hl,hu,_⟩ := root_le hd y
  have he : |deriv (root δ) y| ≤ 1 := by
    rw [(root_derivative hd y).deriv,abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr hu
  rw [green_rate hd,green_second hd]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(2*A))]
    apply mul_le_of_le_one_left (by positivity)
    change |(1-deriv (root δ) y)/2-t| ≤ 1
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).2,ht.2],
      by linarith only [(abs_le.mp he).1,ht.1]⟩
  · change -(1/(8*A^2*δ)) ≤ -(δ^2/root δ y^3)/(8*A^2)
    rw [neg_div,neg_le_neg_iff]
    field_simp
    exact pow_le_pow_left₀ hd.le hl 3
  change -(δ^2/root δ y^3)/(8*A^2) ≤ 0
  rw [neg_div,neg_nonpos]
  positivity

end Fusion.Geometry.Strip
