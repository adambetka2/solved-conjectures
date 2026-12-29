module

public import Fusion.Transport.DriftTest
public import Fusion.Transport.Reversal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry

variable {S : Cell} {F G : Flux S} {k θ ω η ν d ξ : ℝ} {v w : Flow S}

theorem Cell.boost_zero (ha : Island.admissible S k θ) :
    0 ≤ S.boost k 0 ∧ S.boost k 0 ≤ S.diameterSq+k^2*S.diameterSq^2 := by
  let L := S.diameterSq+k^2*S.diameterSq^2
  have he := S.incident_compare ((potential_smooth k).continuous.comp (S.bent_continuous k))
    (continuous_const (y := L)) fun x hx =>
      radius_cap k (ha.2.2.2 x hx).1 (ha.2.2.2 x hx).2
  rw [S.incident_const] at he
  simp only [boost,neg_zero,probe,↓reduceIte,bentInput]
  exact ⟨sub_nonneg.mpr he,sub_le_self _ (S.incident_nonneg fun _ => by
    unfold Island.radius
    positivity)⟩

theorem Cell.gain_positive (ha : Island.admissible S k θ) : 0 < S.minimumGain k θ := by
  have ht := (curvature_small ha.1.le ha.2.1 S.span S.depth).2
  exact div_pos (sqrt_pos_of_pos (by linarith only [ht]))
    (zero_lt_one.trans_le (S.factor_one ha.2.2.1))

theorem Flux.moment_free (hv : limited v ν) (hs : F.movingSteady k θ v) :
    (-(ν+4*(k^2*S.a^2)))*F.weighted ≤ F.labelMoment-S.labelInput k ∧
      F.labelMoment-S.labelInput k ≤ ν*F.weighted := by
  apply F.moment_bracket hs
  intro z
  have hu : (z.1.val+z.2.val)^2 ≤ 2*(z.1.val^2+z.2.val^2) := by
    linarith only [sq_nonneg (z.1.val-z.2.val)]
  obtain ⟨hl,hh⟩ := abs_le.mp (flow_cross hv z)
  unfold current
  exact ⟨by linarith only [hl,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ k^2*S.a^2)],
    by linarith only [hh,show 0 ≤ k^2*S.a^2*(z.1.val+z.2.val)^2 by positivity]⟩

theorem Flux.contrast_cap (ha : Island.admissible S k θ)
    (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w)
    (hv : limited v ν) (hw : limited w ν) (hc : 0 < rate S θ ν 0) :
    |F.contrast G| ≤ (ν+2*(k^2*S.a^2))*S.boost k 0/rate S θ ν 0 := by
  have hν := hv.1
  obtain ⟨hl,hu⟩ := F.moment_free hv hF
  obtain ⟨hl',hu'⟩ := G.moment_free hw hG
  have hp := F.moving_weight ha hv hF le_rfl hc
  have hm := G.moving_weight ha hw hG le_rfl hc
  have ht : 0 ≤ ν+4*(k^2*S.a^2) := by positivity
  rw [abs_le,contrast,mul_div_assoc]
  constructor
  · linarith only [hl,hu',mul_le_mul_of_nonneg_left hp ht,mul_le_mul_of_nonneg_left hm hν]
  · linarith only [hl',hu,mul_le_mul_of_nonneg_left hm ht,mul_le_mul_of_nonneg_left hp hν]

theorem Flux.reading_lower (ha : Island.admissible S k θ)
    (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w) (hd : F.reading G d ξ)
    (hv : limited v ν) (hw : limited w ν) :
    (3/S.factor θ^2-3*ν)*max 0 (|d|-ξ) ≤ (ν+2*(k^2*S.a^2))*S.boost k 0 := by
  have he : max 0 (|d|-ξ) ≤ |F.contrast G| := by
    refine max_le (abs_nonneg _) ?_
    have ht := (abs_sub_abs_le_abs_sub d (F.contrast G)).trans hd.2
    linarith
  rw [show 3/S.factor θ^2-3*ν = rate S θ ν 0 by simp [rate]]
  rcases le_or_gt (rate S θ ν 0) 0 with hc|hc
  · have hn := hv.1
    exact (mul_nonpos_of_nonpos_of_nonneg hc (le_max_left _ _)).trans
      (mul_nonneg (by positivity) (Cell.boost_zero ha).1)
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (he.trans (F.contrast_cap ha hF hG hv hw hc))

theorem Flux.crossed_signal (ha : Island.admissible S k θ)
    (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w)
    (ho : 0 ≤ ω) (hv : limited (v-crossed S k θ ω) η)
    (hw : limited (w-crossed S k θ (-ω)) η)
    (hg : 4*(k^2*S.a^2) ≤ ω*S.minimumGain k θ-η) :
    (ω*S.minimumGain k θ-η-2*(k^2*S.a^2))*S.insetMean k ≤
      F.contrast G*capacity S (ω+η) := by
  have hc := capacity_positive S (add_nonneg ho hv.1)
  have he := reversal_bounds S k θ ω η v w ha ho hv hw F G hF hG
    ((ω+η)/S.a^2) (div_nonneg (add_nonneg ho hv.1) (sq_nonneg _))
    (full_rate S θ (ω+η) ha.2.2.1)
  rw [Cell.minimumGain,← mul_div_assoc] at hg ⊢
  rw [← div_le_iff₀ hc,mul_div_assoc]
  exact (he hg).1

theorem drift_inverse : DriftInverseTarget := by
  intro S k θ v w F G d ξ ha hF hG hd α J l K z
  refine ⟨fun _ => F.reading_lower ha hF hG hd,?_⟩
  intro ω η ho hv hw hz
  rcases le_or_gt (4*α) (ω*l-η) with hg|hg
  · apply le_max_of_le_right
    rw [le_div_iff₀ (sub_pos.mpr hz)]
    have he := F.crossed_signal ha hF hG ho hv hw hg
    have hu : F.contrast G ≤ z := le_max_of_le_right (by
      linarith only [(abs_le.mp hd.2).1])
    have hc := mul_le_mul_of_nonneg_right hu (capacity_positive S (add_nonneg ho hv.1)).le
    have eq : capacity S (ω+η) = capacity S η + ω*K := by
      unfold K Cell.driftCharge capacity
      ring
    rw [eq] at he hc
    change (ω*l-η-2*α)*J ≤ _ at he
    linarith only [he,hc]
  · exact le_max_of_le_left ((le_div_iff₀ (Cell.gain_positive ha)).mpr
      (by change ω*l ≤ η+4*α; linarith only [hg]))

end Fusion.Transport
