module

public import Fusion.Geometry.CrestBand

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}

structure stationary (O : Optic) (j : ℝ) (c : Cell) (z : ℝ) : Prop extends O.centered j c where
  inside : |z-c.d| ≤ O.w/4
  still : deriv (sampleLabel c O.k) z = 0

theorem centered.slope (p : O.centered j c) : |deriv (sampleLabel c O.k) c.d| ≤ O.w/16 := by
  rw [central_slope p.matchCell,abs_div,abs_mul,abs_sub_comm]
  norm_num
  linarith only [p.small,O.smear]

theorem centered.zero (p : O.centered j c) : ∃ z, O.stationary j c z := by
  have hw := p.width
  have ht := abs_le.mp p.slope
  have hd : Continuous (deriv (sampleLabel c O.k)) :=
    continuous_iff_continuousAt.mpr fun x => (sample_second c O.bend.1 x).continuousAt
  have hl := (slope_drop O.bend.1 p.tilt p.shallow
    (show c.d-O.w/4 ≤ c.d by linarith)).1
  have hu := (slope_drop O.bend.1 p.tilt p.shallow
    (show c.d ≤ c.d+O.w/4 by linarith)).1
  rw [p.angle] at hl hu
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (show c.d-O.w/4 ≤ c.d+O.w/4 by linarith)
    hd.continuousOn (show 0 ∈ Icc (deriv (sampleLabel c O.k) (c.d+O.w/4))
      (deriv (sampleLabel c O.k) (c.d-O.w/4)) from ⟨by linarith,by linarith⟩)
  exact ⟨z,p,abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩,he⟩

theorem stationary.value (p : O.stationary j c z) : sampleLabel c O.k z = O.crest j := by
  have hw : |z-c.d| ≤ O.W := by unfold W; linarith only [p.inside,O.arm,O.smear]
  obtain ⟨x,_,he⟩ := (O.crest_at j).1
  have hh := (label_quadratic O.bend.1 p.tilt p.shallow z (c.d+x)).2
  rw [p.still,inlet_match p.matchCell,he] at hh
  refine le_antisymm ?_ (by linarith only [hh,mul_nonneg p.tilt.le (sq_nonneg (c.d+x-z))])
  rw [inlet_raw p.matchCell]
  exact (O.crest_at j).2 (mem_image_of_mem _ (abs_le.mp hw))

theorem stationary.quadratic (p : O.stationary j c z) (x : ℝ) :
    (x-z)^2/4 ≤ O.crest j-sampleLabel c O.k x ∧ O.crest j-sampleLabel c O.k x ≤ (x-z)^2 := by
  have hh := label_quadratic O.bend.1 p.tilt p.shallow z x
  rw [p.still,p.value,p.angle] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem stationary.tangent (p : O.stationary j c z) (x : ℝ) :
    |x-z|/2 ≤ |deriv (sampleLabel c O.k) x| ∧ |deriv (sampleLabel c O.k) x| ≤ 2*|x-z| := by
  rcases le_total x z with h|h
  · have hh := slope_drop O.bend.1 p.tilt p.shallow h
    rw [p.still,p.angle] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (by linarith only [h,hh.1] :
      0 ≤ deriv (sampleLabel c O.k) x)]
    constructor <;> linarith only [hh.1,hh.2]
  have hh := slope_drop O.bend.1 p.tilt p.shallow h
  rw [p.still,p.angle] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (by linarith only [h,hh.1] :
    deriv (sampleLabel c O.k) x ≤ 0)]
  constructor <;> linarith only [hh.1,hh.2]

end Fusion.Geometry.Optic
