module

public import Fusion.Transport.LengthShift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate Filter Topology

variable {k θ x y R Q ρ σ : ℝ} {S : Cell}

theorem height_derivative (k x y : ℝ) :
    HasDerivAt (fun t => heightSq k (x*exp t) (y*exp (-t))) (-2*k^2*(x^2-y^2)) 0 := by
  unfold heightSq
  convert ((((flow_left x 0).add (flow_right y 0)).pow 2).const_mul (k^2)).const_sub 1 using 1
  simp only [Pi.add_apply,neg_zero,exp_zero,mul_one]
  ring

theorem norm_derivative (k x y : ℝ) :
    HasDerivAt (fun t => Geometry.normSq k (x*exp t) (y*exp (-t)))
      (2*(x^2-y^2)*heightSq k x y) 0 := by
  unfold Geometry.normSq
  convert (flow_square x y 0).sub
    (((((flow_left x 0).add (flow_right y 0)).pow 4).const_mul (k^2)).div_const 2) using 1
  simp only [Pi.add_apply,neg_zero,exp_zero,mul_one,heightSq]
  ring

theorem along_derivative (hh : 3/4 ≤ heightSq k x y) (θ : ℝ) :
    deriv (alongWeight k θ x y) 0 =
      (θ*(2*(x^2-y^2)*heightSq k x y)*√(heightSq k x y) -
        (1+θ*Geometry.normSq k x y)*(-2*k^2*(x^2-y^2)/(2*√(heightSq k x y)))) /
        √(heightSq k x y)^2 := by
  have hh' : 1/2 < heightSq k x y := by linarith
  have he : 0 < heightSq k (x*exp 0) (y*exp (-0)) := by
    simp only [neg_zero,exp_zero,mul_one]
    linarith
  have hd := height_derivative k x y
  have hn := (norm_derivative k x y).const_mul θ
  have hl := (hn.const_add 1).div (hd.sqrt he.ne') (sqrt_pos_of_pos he).ne'
  have ht : 1/2 < heightSq k (x*exp 0) (y*exp (-0)) := by simpa using hh'
  have h : alongWeight k θ x y =ᶠ[𝓝 0] fun t =>
      lineWeight k θ (x*exp t) (y*exp (-t)) := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds ht)] with t h'
    rw [alongWeight,smoothWeight,lineWeight,level_eq (by norm_num) (le_of_lt h')]
  rw [h.deriv_eq]
  have h₀ := hl.deriv
  simp only [neg_zero,exp_zero,mul_one] at h₀
  exact h₀

private theorem current_cancel {g c B d : ℝ} (hg : 0 < g) (hc : 0 < c) (hb : B^2 = g)
    (θ k : ℝ) :
    g*(1/c)*((θ*(2*d*g)*B - c*(-2*k^2*d/(2*B)))/B^2) +
      (-(k^2)*d*(1/c) - 2*θ*(1/c)^2*g^2*d)*(c/B) = 0 := by
  have hn : B ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hb; linarith
  field_simp
  rw [← hb]
  ring

theorem along_equation (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2) (hθ : 0 ≤ θ)
    (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    heightSq k x y * strength k θ x y * deriv (alongWeight k θ x y) 0 +
      change k θ x y * alongWeight k θ x y 0 = 0 := by
  obtain ⟨hh,hp,_⟩ := metric_range hk hc hθ hx hy
  rw [along_derivative (height_range hk hc hx hy).1]
  rw [show alongWeight k θ x y 0 = lineWeight k θ x y by
    simpa [alongWeight] using weight_actual hk hc hx hy θ]
  exact current_cancel hh hp (sq_sqrt hh.le) θ k

theorem parallel_zero (ha : admissible S k θ) (hρ : 0 < ρ) (hs : branch σ)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) (ht : ρ/4 ≤ |pinch (S.R*S.Q) (x*y)|) :
    parallel k θ (test S.R S.Q ρ σ k θ) x y = 0 := by
  obtain ⟨hl,_,hp,_⟩ := Gate.active S ha.2.2.1 hρ (label_span hx hy) ht
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp (abs_pos.mp hl)
  obtain ⟨h₁,h₂⟩ := active_pair S hx hy hp
  have hr := length_shift S.span hρ hy' h₂ k θ S.Q x
  have hq := reverse_shift S.depth hρ hx' h₁ k θ S.R y
  have ht' : Tendsto (fun t => x*exp t) (𝓝 0) (𝓝 x) := by
    simpa using (flow_left x 0).continuousAt.tendsto
  have hs' := (pick_near S.depth hρ hs h₁).comp_tendsto ht'
  let a := Gate.cutoff (S.R*S.Q) ρ (x*y) * flag σ x /
    level (ρ/(32*(S.R*S.Q))) (length k θ S.R S.Q ρ x y + length k θ S.Q S.R ρ y x)
  let b := length k θ S.R S.Q ρ x y
  have he : orbit x y (test S.R S.Q ρ σ k θ) =ᶠ[𝓝 0]
      fun t => a*(b+accumulated k θ x y t) := by
    filter_upwards [hr,hq,hs'] with t h₃ h₄ h₅
    simp only [Function.comp_apply] at h₅
    dsimp only [orbit,test,fraction,a,b] at *
    rw [flow_label,h₅,h₃,h₄,show length k θ S.R S.Q ρ x y + accumulated k θ x y t +
      (length k θ S.Q S.R ρ y x - accumulated k θ x y t) =
        length k θ S.R S.Q ρ x y + length k θ S.Q S.R ρ y x by ring]
    ring
  have hd : deriv (fun t => a*(b+accumulated k θ x y t)) =
      fun t => a*alongWeight k θ x y t := by
    funext t
    have hu := along_continuous k θ x y
    have hw := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
    exact ((hw.const_add b).const_mul a).deriv
  have hu : DifferentiableAt ℝ (alongWeight k θ x y) 0 :=
    (weight_smooth contDiff_const contDiff_const (contDiff_const.mul contDiff_id.exp)
      (contDiff_const.mul contDiff_id.neg.exp)).differentiable (by decide) 0
  rw [parallel,he.deriv.deriv_eq,he.deriv_eq,hd,deriv_const_mul a hu]
  linarith only [congrArg (fun q => a*q) (along_equation ha.1.le ha.2.1 ha.2.2.1 hx hy)]

end Island

end Fusion.Transport
