module

public import Fusion.Transport.WaveGain

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry Wave

theorem wave_slope : WaveSlopeTarget := by
  intro B
  obtain ⟨C,hC,hc⟩ := finite_paths B
  obtain ⟨A,hA,h⟩ := wave_bound B 1 zero_le_one
  obtain ⟨hδ,hδ'⟩ := cone_range B hC
  refine ⟨cone B C,minimumSlope B C,max (maximumSlope B C) (2*A),hδ,hδ',min_pos B C,
    lt_max_of_lt_left (Wave.max_pos B C),?_⟩
  intro S k θ β p t ω₁ ω₂ hb hu hp ht ha ho hw₁ hw₂ h₁ h₂
  have he := gain_interval hb hC hc hu hp ht ha ho h₁ h₂
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left (maximumSlope B C) (2*A)) hp.le) (sub_nonneg.mpr ho)
  refine ⟨he.1,he.2.trans hl,?_⟩
  intro F G hf hg
  have hβ := zero_lt_one.trans_le hu
  have hn := (scales hb hu hp hδ' ha).2.1
  have h₀ := mul_le_mul_of_nonneg_right hδ' hβ.le
  have h₃ := h S F k θ β ω₁ p t hb ⟨abs_one,hβ.le,hw₁,hf⟩ hu hn (h₁.trans h₀)
  have h₄ := h S G k θ β ω₂ p t hb ⟨abs_one,hβ.le,hw₂,hg⟩ hu hn (h₂.trans h₀)
  rw [← abs_of_pos hβ,← abs_mul,abs_le,abs_of_pos hβ] at h₃ h₄
  have hx := le_max_right (maximumSlope B C) (2*A)
  constructor
  · linarith only [he.1,hx,h₃,h₄]
  · linarith only [he.2.trans hl,hx,h₃,h₄]

end Fusion.Transport
