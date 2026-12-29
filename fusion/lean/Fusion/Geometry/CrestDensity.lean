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

theorem stationary.steep (p : O.stationary j c z) (hd : 0 < d)
    (hg : 16*d ≤ |O.crest j-v|) (hx : inCore c O.k v d x) :
    √(d+|O.crest j-v|)/4 ≤ |deriv (sampleLabel c O.k) x| := by
  have hh := p.quadratic x
  have hn : 0 ≤ O.crest j-sampleLabel c O.k x := le_trans (by positivity) hh.1
  have ht := abs_sub_le (O.crest j) (sampleLabel c O.k x) v
  rw [abs_of_nonneg hn] at ht
  have hu : √(d+|O.crest j-v|) ≤ 2*|x-z| := by
    rw [Real.sqrt_le_iff,mul_pow,sq_abs]
    exact ⟨by positivity,by linarith only [ht,hg,hd,hx.2,hh.2]⟩
  linarith only [hu,(p.tangent x).1]

theorem stationary.short (p : O.stationary j c z) (hd : 0 < d)
    (hg : 16*d ≤ |O.crest j-v|) (hxy : x < y)
    (hx : inCore c O.k v d x) (hy : inCore c O.k v d y)
    (hh : 0 ≤ deriv (sampleLabel c O.k) x ↔ 0 ≤ deriv (sampleLabel c O.k) y) :
    y-x ≤ 64*d/√(d+|O.crest j-v|) := by
  rw [le_div_iff₀ (by positivity)]
  have he := (abs_le.mp (Island.core_span hy hx)).2
  have hl := (abs_le.mp (Island.core_span hx hy)).2
  by_cases hp : 0 ≤ deriv (sampleLabel c O.k) x
  · have hs := p.steep hd hg hy
    rw [abs_of_nonneg (hh.mp hp)] at hs
    linarith only [mul_le_mul_of_nonneg_right hs (sub_pos.mpr hxy).le,he,
      (label_quadratic O.bend.1 p.tilt p.shallow y x).2,
      mul_nonneg p.tilt.le (sq_nonneg (x-y))]
  have hs := p.steep hd hg hx
  rw [abs_of_neg (not_le.mp hp)] at hs
  linarith only [mul_le_mul_of_nonneg_right hs (sub_pos.mpr hxy).le,hl,
    (label_quadratic O.bend.1 p.tilt p.shallow x y).2,
    mul_nonneg p.tilt.le (sq_nonneg (y-x))]

theorem stationary.density (p : O.stationary j c z) (v : ℝ) (hd : 0 < d) :
    coreMass c O.k v d ≤ 512*d/(c.w*√(d+|O.crest j-v|)) := by
  have hw : 0 < c.w := p.jitter.symm ▸ p.width
  have hr : 0 < √(d+|O.crest j-v|) := by positivity
  rcases le_total (16*d) |O.crest j-v| with hg|hg
  · have he : labelWidth c (256*d/(c.w*√(d+|O.crest j-v|)))
        (2*(64*d/√(d+|O.crest j-v|))) := Or.inl (le_of_eq (by field_simp; ring))
    exact (core_double (P := fun x => 0 ≤ deriv (sampleLabel c O.k) x) hd
      (by positivity) (by positivity) he (fun _ _ => p.short hd hg)).trans_eq (by ring)
  have he : coversWidth c (√d) (√d/c.w) := Or.inl (le_of_eq (by field_simp))
  refine (fold_core O.bend.1 p.tilt p.shallow (by norm_num : (1:ℝ) ≤ 2)
    (by rw [p.angle]; norm_num) v hd (by positivity) he).trans ?_
  have hu : √(d+|O.crest j-v|) ≤ 5*√d := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hd.le]
    exact ⟨by positivity,by linarith⟩
  field_simp
  linarith only [hd,mul_le_mul_of_nonneg_right hu (sqrt_nonneg d),Real.mul_self_sqrt hd.le]

theorem centered.density (p : O.centered j c) (v : ℝ) (hd : 0 < d) :
    d*envelope c O.k v d ≤ 1025*O.spotRate d |O.crest j-v| := by
  obtain ⟨z,hz⟩ := p.zero
  have hw : 0 < c.w := p.jitter.symm ▸ p.width
  have ht := p.width
  let g := |O.crest j-v|
  have hg : 0 ≤ g := abs_nonneg _
  have he : envelope c O.k v d ≤ 2*(512*d/(c.w*√(d+g))) := by
    refine envelope_bound c O.k v (P := fun a b => b = 512*a/(c.w*√(a+g))) ?_ hd rfl
    rintro a _ ha rfl
    refine ⟨by positivity,hz.density v ha,_,?_,rfl⟩
    rw [← mul_div_assoc (4:ℝ),show 512*(4*a) = 4*(512*a) by ring]
    gcongr
    linarith
  rw [p.jitter,← mul_div_assoc (2:ℝ),le_div_iff₀ (by positivity)] at he
  rw [spotRate,← mul_div_assoc (1025:ℝ),le_div_iff₀ (by positivity)]
  unfold g at he
  linarith only [mul_le_mul_of_nonneg_right he hd.le,
    mul_le_mul_of_nonneg_right (envelope_range c O.k v d).2 (sq_nonneg d)]

end Fusion.Geometry.Optic
