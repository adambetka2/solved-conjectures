module

public import Fusion.Geometry.ChannelWidth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Transport

namespace Detector

variable (J : Detector)

theorem score_error (q t : J.Counts) :
    |J.score q - J.score t| ≤ J.span * J.distance q t := by
  rw [score,score,← Finset.sum_sub_distrib,distance,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (J.weight_bound i) (abs_nonneg _)

variable {α : Type} [MeasurableSpace α] {μ : FiniteMeasure α} {l t : α → ℝ}

theorem bin_integral (μ : FiniteMeasure α) (ht : Measurable t) (w : J.Channel → ℝ) :
    Integrable (fun z => w (J.index (t z))) (μ : Measure α) ∧
    (∑ i, J.bins μ t i * w i) = ∫ z, w (J.index (t z)) ∂(μ : Measure α) := by
  let S (i : J.Channel) := {z | J.index (t z) = i}
  have hs (i : J.Channel) : MeasurableSet (S i) :=
    measurableSet_eq_fun (J.index_measurable.comp ht) measurable_const
  have he (z : α) : w (J.index (t z)) =
      ∑ i, (S i).indicator (fun _ => w i) z := by
    simp [S, Set.indicator]
  have hi (i : J.Channel) (_ : i ∈ Finset.univ) :
      Integrable ((S i).indicator (fun _ => w i)) (μ : Measure α) :=
    (integrable_const _).indicator (hs i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hs i),smul_eq_mul]
  rfl

theorem bin_error (hl : Measurable l) (ht : Measurable t)
    (h : ∀ᵐ z ∂(μ : Measure α), |l z| ≤ J.A ∧ |t z-l z| ≤ J.δ) :
    |J.score (J.bins μ t) - ∫ z, l z ∂(μ : Measure α)| ≤ J.bias * load μ := by
  have hi : Integrable l (μ : Measure α) := Integrable.of_bound hl.aestronglyMeasurable J.A
    (h.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz.1)
  obtain ⟨hj,he⟩ := J.bin_integral μ ht J.weight
  simp_rw [mul_comm (J.bins μ t _) _] at he
  rw [score,he,← integral_sub hj hi,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (h.mono fun z hz => by rw [Real.norm_eq_abs]; exact J.indexed hz.1 hz.2)

end Detector

theorem channel_power : DetectorTarget := by
  intro J
  refine ⟨J.index_mono,J.index_measurable,J.weight_bound,fun _ _ => J.indexed,?_⟩
  intro α _ μ l t hl ht h q d m
  have hb : |J.score q-m| ≤ J.bias * load μ + J.span * d := by
    rw [add_comm]
    exact (abs_sub_le _ (J.score (J.bins μ t)) _).trans
      (add_le_add (J.score_error _ _) (J.bin_error hl ht h))
  refine ⟨hb, fun h₁ h₂ => hb.trans ?_⟩
  rw [h₁,mul_one,J.budget]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h₂ J.span_nonneg) _

end Fusion.Geometry
