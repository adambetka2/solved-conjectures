module

public import Fusion.Geometry.CrestRoot

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}

def fieldMass (O : Optic) (c : Cell) (v d : ℝ) :=
  bentInput c O.k (fun u w => lowLabel (d/4) (u*w-v))

theorem stationary.slice (p : O.stationary j c z)
    (hv : O.crest j-v ∈ Icc 0 (O.w^2/64)) :
    ∃ x, Strip.core c x ∧ sampleLabel c O.k x = v ∧
      |deriv (sampleLabel c O.k) x| ≤ 4*√|O.crest j-v| := by
  have hw := p.width
  have hh := (p.quadratic (z+O.w/2)).1
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show z ≤ z+O.w/2 by linarith)
    (label_continuous c O.k).continuousOn
    (show v ∈ Icc (sampleLabel c O.k (z+O.w/2)) (sampleLabel c O.k z) from
      ⟨by linarith only [hv.2,hh,sq_nonneg O.w],by rw [p.value]; linarith only [hv.1]⟩)
  have hr : |x-z| ≤ 2*√|O.crest j-v| := by
    have hu := (p.quadratic x).1
    rw [he] at hu
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (abs_nonneg _)]
    linarith only [hu,le_abs_self (O.crest j-v)]
  refine ⟨x,?_,he,by linarith only [hr,(p.tangent x).2]⟩
  have := c.width
  rw [Strip.core,p.jitter]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,(abs_le.mp p.inside).1,(abs_le.mp p.inside).2,hw]

theorem centered.near_scale (p : O.centered j c) (hd : 0 < d)
    (hg : 0 ≤ q) (hx : |deriv (sampleLabel c O.k) x| ≤ 4*√q) :
    O.spotRate d q ≤ 5*Strip.localScale c O.k x d := by
  have hw := p.width
  have h₁ : |deriv (sampleLabel c O.k) x|+√d ≤ 5*√(d+q) := by
    linarith only [hx,Real.sqrt_le_sqrt (le_add_of_nonneg_left hd.le : q ≤ d+q),
      Real.sqrt_le_sqrt (le_add_of_nonneg_right hg : d ≤ d+q)]
  rw [spotRate,Strip.localScale,p.jitter,← mul_assoc,mul_min_of_nonneg _ _ (by positivity),
    mul_one,le_min_iff]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg d,mul_nonneg hd.le (mul_nonneg hw.le (sqrt_nonneg (d+q)))]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ d^2*O.w),
    show 0 ≤ d^3 by positivity]

theorem centered.at_cut (p : O.centered j c)
    (hv : O.crest j-v ∈ Icc 0 (O.w^2/64)) (hd : 0 < d) :
    1/1280*O.spotRate d |O.crest j-v| ≤ d*O.fieldMass c v d := by
  obtain ⟨z,hz⟩ := p.zero
  obtain ⟨x,hx,he,hu⟩ := hz.slice hv
  have hh := (p.launch le_rfl).local_gain (by norm_num) hx hd
  rw [Strip.bandMass,Strip.cut_address,he] at hh
  unfold fieldMass
  linarith only [hh,p.near_scale hd (abs_nonneg _) hu]

end Fusion.Geometry.Optic
