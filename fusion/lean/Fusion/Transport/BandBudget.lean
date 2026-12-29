module

public import Fusion.Transport.BandCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate

variable {S : Cell} {F : Flux S} {k θ Θ ρ σ δ : ℝ} {f : ℝ → ℝ}

theorem branch_sign (hs : σ = 1 ∨ σ = -1) : branch σ := hs.imp_right Or.inl

theorem mark_bound_point (ha : admissible S k θ) (ht : θ ≤ Θ) (hρ : 0 < ρ)
    (hs : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    (hf : ContDiff ℝ 2 f) (h : ∀ t, |f t| ≤ 1 ∧ |deriv f t| ≤ 4*(1/(S.R*δ)) ∧
      |deriv (deriv f) t| ≤ 38*(1/(S.R*δ))^2) {x y : ℝ}
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    |perpendicular k (marked (test S.R S.Q ρ σ k θ) f) x y| ≤
      peakStrip S.R S.Q Θ ρ * (1+S.Q/δ)^2 := by
  obtain ⟨hl,hu,hv⟩ := h (x*y)
  have he := mark_bound S.span S.depth hρ ha.1.le ha.2.1 ha.2.2.1 ht hx hy hs
  rw [perpendicular_mark (test_smooth S.span S.depth hρ σ k θ) hf]
  exact (rate_cost S.span S.depth hδ hl hu hv).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

theorem mark_budget (ha : admissible S k θ) (ht : θ ≤ Θ) (hs : F.curvedSteady k θ)
    (hρ : 0 < ρ) (hb : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    (hf : ContDiff ℝ 2 f) (h : ∀ t, |f t| ≤ 1 ∧ |deriv f t| ≤ 4*(1/(S.R*δ)) ∧
      |deriv (deriv f) t| ≤ 38*(1/(S.R*δ))^2) :
    let u := marked (test S.R S.Q ρ σ k θ) f
    |F.output u - bentInput S k (fun x y => u (x,y))| ≤
      allowance S.R S.Q Θ ρ * (1+S.Q/δ)^2*S.a^2 := by
  have hu := test_smooth S.span S.depth hρ σ k θ
  have hp : 0 ≤ peakStrip S.R S.Q Θ ρ := le_max_left _ _
  have hn := mul_nonneg hp (sq_nonneg (1+S.Q/δ))
  have he := cost_bound ha ht hs hρ hn (marked_smooth hu hf)
    (fun x y hzero => by simp [marked,test,fraction,hzero])
    (fun x y hx hy hd => ⟨by
      rw [parallel_mark hu,parallel_zero ha hρ (branch_sign hb) hx hy hd,zero_mul],
      mark_bound_point ha ht hρ hb hδ hf h hx hy⟩)
  exact he.trans (le_of_eq (by unfold allowance; ring))

def predicted (S : Cell) (k θ σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  bentInput S k fun x y => curvedShare k θ S.R S.Q σ x y * f (x*y)

theorem marked_gap (ha : admissible S k θ) (hρ : 0 < ρ) (hb : branch σ)
    (hf : Continuous f) (hv : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    let u := marked (test S.R S.Q ρ σ k θ) f
    let d := predicted S k θ σ f - bentInput S k (fun x y => u (x,y))
    0 ≤ d ∧ d ≤ 1 - bentInput S k (fun x y => carriedCut S ρ (x,y)) := by
  let z (x : ℝ) := (bentX k x (S.sourceY x),bentY k x (S.sourceY x))
  have hz : Continuous z := S.bent_continuous k
  have hm := (S.curved_measurable k θ σ).mul (hf.comp (hz.fst.mul hz.snd)).measurable
  have hc := (cut_continuous S ρ).comp hz
  have hu : Continuous (fun x => marked (test S.R S.Q ρ σ k θ) f (z x)) :=
    ((test_smooth S.span S.depth hρ σ k θ).continuous.comp hz).mul (hf.comp (hz.fst.mul hz.snd))
  apply source_gap S hm hc hu
  intro x hx
  obtain ⟨hl,hr⟩ := ha.2.2.2 x hx
  obtain ⟨h₁,h₂⟩ := S.curved_at ha σ hb x hx
  refine ⟨cut_range S ρ _ _,⟨mul_nonneg h₁ (hv _).1,
    (mul_le_of_le_one_left (hv _).1 h₂).trans (hv _).2⟩,?_⟩
  simp only [Function.comp_apply,Pi.mul_apply,marked,z,cut_value,test_value ha hρ hb hl hr,mul_assoc]

end Island

end Fusion.Transport
