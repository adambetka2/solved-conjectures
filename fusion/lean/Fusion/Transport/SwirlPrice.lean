module

public import Fusion.Transport.LogBalance
public import Fusion.Transport.ContactLimit

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry

theorem variation_bounds : VariationTarget := by
  intro S k θ ν v w F ψ ha hc hw hs hi hp
  obtain ⟨G,hg,h⟩ := select_flow ha hc hw hs hi hp
  exact ⟨G,hg,Flux.distance_cost hs hg h,F.aligned_all G,h⟩

namespace Island

variable {S : Cell} {F : Flux S} {k θ β β' e ω ω' : ℝ}

def gapPrice (S : Cell) (d t : ℝ) (z : Rect S) : ℝ :=
  d^2/4 + (t^2/(4*S.a^2))*(z.1.val^2+z.2.val^2)

theorem gap_int (F : Flux S) (d t : ℝ) :
    Integrable (gapPrice S d t) (F.heat : Measure (Rect S)) ∧
    4*(∫ z, gapPrice S d t z ∂(F.heat : Measure (Rect S))) =
      d^2*load F.heat+(t^2/S.a^2)*F.weighted := by
  have ht := F.weighted_integrable.const_mul (t^2/(4*S.a^2))
  refine ⟨(integrable_const _).add ht,?_⟩
  unfold gapPrice
  rw [integral_add (integrable_const _) ht,integral_const,smul_eq_mul,integral_const_mul]
  unfold load Flux.weighted
  ring

private theorem split_estimate {h r a g : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hr : 0 < r)
    (hr' : r ≤ 1) (ha : 0 < a) (hg : g^2 = h*r^2) (d t x y : ℝ) :
    (g*d)^2/(4*h*r)+(g*t*y-g*t*x)^2/(8*a^2)+(g*t*y+g*t*x)^2/(8*a^2*h) ≤
      d^2/4 + (t^2/(4*a^2))*(x^2+y^2) := by
  calc
    _ ≤ (g*d)^2/(4*h*r)+(g*t*y-g*t*x)^2/(8*a^2*h)+(g*t*y+g*t*x)^2/(8*a^2*h) := by
      exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _)
        (by positivity) (mul_le_of_le_one_right (by positivity) hh'))) le_rfl
    _ = r*(d^2/4)+r^2*((t^2/(4*a^2))*(x^2+y^2)) := by
      rw [show (g*d)^2 = g^2*d^2 by ring, show (g*t*y-g*t*x)^2 = g^2*(t*y-t*x)^2 by ring,
        show (g*t*y+g*t*x)^2 = g^2*(t*y+t*x)^2 by ring,hg]
      field_simp
      ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (by positivity) hr')
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr.le hr'))

theorem swirl_price (ha : admissible S k θ) (he : |e| = 1) (β β' ω ω' : ℝ) :
    priced k θ (swirl S k θ e β ω) (swirl S k θ e β' ω') (gapPrice S (β-β') (ω-ω')) := by
  intro z
  let g := e*gain k θ z.1 z.2
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hh,hp,_,hr⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  have hg : g^2 = heightSq k z.1 z.2*strength k θ z.1 z.2^2 := by
    unfold g gain
    rw [mul_pow,← sq_abs e,he,one_pow,one_mul,mul_pow,Real.sq_sqrt hh.le]
  refine ⟨g*(β-β'),?_⟩
  simp only [swirl_form]
  change (g*(β-β'))^2/(4*heightSq k z.1 z.2*strength k θ z.1 z.2) +
      (g*(β*z.1.val+ω*z.2.val)-g*(β'*z.1.val+ω'*z.2.val)-g*(β-β')*z.1.val -
       (g*(ω*z.1.val-β*z.2.val)-g*(ω'*z.1.val-β'*z.2.val)+g*(β-β')*z.2.val))^2/(8*S.a^2) +
      (g*(β*z.1.val+ω*z.2.val)-g*(β'*z.1.val+ω'*z.2.val)-g*(β-β')*z.1.val +
       (g*(ω*z.1.val-β*z.2.val)-g*(ω'*z.1.val-β'*z.2.val)+g*(β-β')*z.2.val))^2/
       (8*S.a^2*heightSq k z.1 z.2) ≤ _
  rw [show g*(β*z.1.val+ω*z.2.val)-g*(β'*z.1.val+ω'*z.2.val)-g*(β-β')*z.1.val =
        g*(ω-ω')*z.2.val by ring,
    show g*(ω*z.1.val-β*z.2.val)-g*(ω'*z.1.val-β'*z.2.val)+g*(β-β')*z.2.val =
        g*(ω-ω')*z.1.val by ring]
  exact split_estimate hh (height_range ha.1.le ha.2.1 hx hy).2
    (show 0 < strength k θ z.1 z.2 from one_div_pos.mpr hp) hr S.layer hg _ _ _ _

end Island

theorem swirl_distance : SwirlDistanceTarget := by
  intro S k θ e β β' ω ω' F ha he _ hb hs
  obtain ⟨hi,hp⟩ := gap_int F (β-β') (ω-ω')
  obtain ⟨G,hg,hd,hr,_⟩ := variation_bounds S k θ (β'+|ω'|) _ _ F _ ha
    (swirl_continuous ha _ _ _) (swirl_limited ha he hb ω') hs hi
    (swirl_price ha he β β' ω ω')
  exact ⟨G,hg,hr,by linarith only [hd,hp]⟩

end Fusion.Transport
