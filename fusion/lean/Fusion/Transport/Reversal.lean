module

public import Fusion.Transport.DriftPolarity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

variable {S : Cell} {F : Flux S} {k θ A B : ℝ} {v : Flow S}

theorem Flux.moment_bracket (hs : F.movingSteady k θ v)
    (h : ∀ z : Rect S, A*(z.1.val^2+z.2.val^2) ≤ current k v z ∧
      current k v z ≤ B*(z.1.val^2+z.2.val^2)) :
    A*F.weighted ≤ F.labelMoment-S.labelInput k ∧
      F.labelMoment-S.labelInput k ≤ B*F.weighted := by
  obtain ⟨hi,hl⟩ := F.moment_law hs
  have he := integral_mono (F.weighted_integrable.const_mul A) hi (fun z => (h z).1)
  have ht := integral_mono hi (F.weighted_integrable.const_mul B) (fun z => (h z).2)
  rw [integral_const_mul] at he ht
  rw [hl]
  exact ⟨he,ht⟩

theorem reversal_bounds : ReversalTarget := by
  intro S k θ ω η v w ha ho hv hw F G hF hG ν g α b hb hc hg
  have hv' : limited v ν := by
    simpa only [abs_of_nonneg ho] using residual_limited ha hv
  have hw' : limited w ν := by
    simpa only [abs_neg,abs_of_nonneg ho] using residual_limited ha hw
  have hl := F.moving_lower ha hv' hF
  have hl' := G.moving_lower ha hw' hG
  have hu := F.moving_weight ha hv' hF hb hc
  have hu' := G.moving_weight ha hw' hG hb hc
  have hi := polarity_interval ha ho hv hw
  obtain ⟨hf,hf'⟩ := F.moment_bracket (A := g-4*α) (B := ν) hF
    (fun z => ⟨(hi z).1,(hi z).2.1⟩)
  obtain ⟨hj,hj'⟩ := G.moment_bracket (A := -(ν+4*α)) (B := -g) hG
    (fun z => (hi z).2.2)
  have ha' : 0 ≤ α := by unfold α; positivity
  have hν := hv'.1
  constructor
  · have hg' := (by linarith only [ha',hg] : 0 ≤ g)
    linarith only [hf,hj',mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hg),
      mul_le_mul_of_nonneg_left hl' hg']
  · rw [mul_div_assoc]
    linarith only [hf',hj,mul_le_mul_of_nonneg_left hu hν,
      mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ ν+4*α)]

end Fusion.Transport
