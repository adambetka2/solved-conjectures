module

public import Fusion.Geometry.ProbePower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Detector

open Set MeasureTheory Transport

variable {α : Type} [MeasurableSpace α] {J : Detector} {l t : α → ℝ}
  (μ : FiniteMeasure α)

theorem true_integral (hl : ∀ x, |l x| ≤ J.A) {g : ℝ → ℝ} (hg : ProbeClass J.A g)
    (hm : Measurable (fun z => g (l z))) :
    Integrable (fun z => g (l z)) (μ : Measure α) :=
  Integrable.of_bound hm.aestronglyMeasurable J.A (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]
    exact (hg.limit (hl z)).trans (hl z))

theorem face_image (hl : ∀ x, |l x| ≤ J.A)
    (hm : ∀ g, ProbeClass J.A g → Measurable (fun z => g (l z))) (ht : Measurable t)
    (h : ∀ᵐ z ∂(μ : Measure α), |t z-l z| ≤ J.δ) :
    J.Encloses (J.bins μ t) 0 (load μ) (fun g => ∫ z, g (l z) ∂(μ : Measure α)) := by
  refine ⟨le_rfl,fun _ => measureReal_nonneg,?_,?_⟩
  · have hb := (J.bin_integral μ ht (fun _ => 1)).2
    simpa [integral_const,load] using hb
  intro g hg
  have hi := true_integral μ hl hg (hm g hg)
  obtain ⟨hw,he⟩ := J.bin_integral μ ht (fun i => g (J.weight i))
  have hh := h.mono fun z hz => J.indexed (hl z) hz
  constructor
  · rw [transform,he,← integral_sub hw hi,← Real.norm_eq_abs,mul_zero,add_zero]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hh] with z hz
    rw [Real.norm_eq_abs]
    exact (hg.2 _ _ (J.weight_size _) (hl z)).trans hz
  intro hg'
  obtain ⟨hl',el⟩ := J.bin_integral μ ht (fun i => g (J.weight i-J.bias))
  obtain ⟨hu',eu⟩ := J.bin_integral μ ht (fun i => g (J.weight i+J.bias))
  rw [lower,upper,zero_mul,zero_mul,add_zero,add_zero,el,eu]
  constructor
  · refine integral_mono_ae hl' hi ?_
    filter_upwards [hh] with z hz
    exact hg' (by linarith [(abs_le.mp hz).2] : J.weight (J.index (t z))-J.bias ≤ l z)
  · refine integral_mono_ae hi hu' ?_
    filter_upwards [hh] with z hz
    exact hg' (by linarith [(abs_le.mp hz).1] : l z ≤ J.weight (J.index (t z))+J.bias)

theorem hidden_image (hl : ∀ x, |l x| ≤ J.A)
    (hm : ∀ g, ProbeClass J.A g → Measurable (fun z => g (l z))) :
    J.Encloses 0 (load μ) (load μ) (fun g => ∫ z, g (l z) ∂(μ : Measure α)) := by
  refine ⟨measureReal_nonneg,fun _ => le_rfl,by simp,?_⟩
  intro g hg
  have hi := true_integral μ hl hg (hm g hg)
  constructor
  · simp only [transform,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_sub,abs_neg]
    rw [← add_mul, bias,sub_add_cancel,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (hg.limit (hl z)).trans (hl z)
  intro hg'
  have ha := integral_mono_ae (integrable_const (g (-J.A))) hi
    (ae_of_all _ fun z => hg' (abs_le.mp (hl z)).1)
  have hb := integral_mono_ae hi (integrable_const (g J.A))
    (ae_of_all _ fun z => hg' (abs_le.mp (hl z)).2)
  simpa [lower,upper,integral_const,load] using And.intro ha hb

end Fusion.Geometry.Detector
