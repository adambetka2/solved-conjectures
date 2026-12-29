module

public import Fusion.Transport.SwirlPrice

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

variable {S : Cell} {F : Flux S} {k θ Θ K e β ω₀ : ℝ}

theorem Flux.drive_report (ha : Island.admissible S k θ) (ht : θ ≤ Θ) (hk : S.a ≤ K)
    (he : |e| = 1) (hb : rapidFloor S.R S.Q Θ K ≤ β)
    (hs : F.movingSteady k θ (swirl S k θ e β ω₀)) (ω : ℝ) :
    ∃ G : Flux S, G.movingSteady k θ (swirl S k θ e β ω) ∧ F.aligned G ∧
      β*gainFloor S.R S.Q Θ*S.a^2*F.distance G ^ 2 ≤ S.diameterSq*(ω-ω₀)^2 := by
  have hn := ha.2.2.1.trans ht
  have hc := gain_floor_pos S.R S.Q hn
  have hp := (rapid_floor_pos _ _ _ hn).trans_le hb
  have hf : F.turns k θ e β ω₀ |ω₀| := ⟨he,hp.le,le_rfl,hs⟩
  have h₁ := (le_div_iff₀ hc).mp (rapid_weight ha ht hk hf hb)
  change β*F.weighted*gainFloor S.R S.Q Θ ≤ 2*S.diameterSq at h₁
  obtain ⟨G,hg,hr,h⟩ := swirl_distance S k θ e β β ω₀ ω F ha he hp.le hp.le hs
  refine ⟨G,hg,hr,?_⟩
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,div_mul_eq_mul_div,
    le_div_iff₀ (sq_pos_of_pos S.layer),show (ω₀-ω)^2 = (ω-ω₀)^2 by ring] at h
  have h₂ := mul_le_mul_of_nonneg_left h (mul_pos hp hc).le
  have h₃ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (ω-ω₀))
  linarith only [h₂,h₃]

theorem detector_report : DetectorTarget := by
  intro S k θ Θ K e β ω₀ ha ht hk he hb
  have hn := ha.2.2.1.trans ht
  have hp := (rapid_floor_pos _ _ _ hn).trans_le hb
  refine ⟨(fast_flow S k θ e β ω₀ ha he hp.le).2.2,?_⟩
  intro F hs ω ε hε h
  obtain ⟨G,hg,hr,hd⟩ := F.drive_report ha ht hk he hb hs ω
  have hc := mul_pos (mul_pos hp (gain_floor_pos S.R S.Q hn)) (sq_pos_of_pos S.layer)
  exact ⟨G,hg,hr,le_of_sq_le_sq (le_of_mul_le_mul_left (hd.trans h) hc) hε⟩

end Fusion.Transport
