module

public import Fusion.Transport.FaceCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Set

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l : ℝ}

def rapidFloor (R Q Θ K : ℝ) : ℝ := streamCost R Q K/gainFloor R Q Θ

def rapidCap (R Q Θ : ℝ) : ℝ := 2*(R^2+Q^2)/gainFloor R Q Θ

theorem rapid_floor_pos (R Q K : ℝ) (ht : 0 ≤ Θ) : 0 < rapidFloor R Q Θ K := by
  have hh := gain_floor_pos R Q ht
  unfold rapidFloor streamCost
  positivity

theorem rapid_cap_pos {R Q : ℝ} (hr : 0 < R) (ht : 0 ≤ Θ) : 0 < rapidCap R Q Θ := by
  have hh := gain_floor_pos R Q ht
  unfold rapidCap
  positivity

theorem rapid_weight (ha : admissible S k θ) (ht : θ ≤ Θ) (hm : S.a ≤ K)
    (hf : F.turns k θ e β ω Ω) (hb : rapidFloor S.R S.Q Θ K ≤ β) :
    β*F.weighted ≤ rapidCap S.R S.Q Θ := by
  have hh := gain_floor_pos S.R S.Q (ha.2.2.1.trans ht)
  have hc := (div_le_iff₀ hh).mp hb
  have hr := stream_regular S e
  have hs := hf.2.2.2
  obtain ⟨hi,he⟩ := hs (stream S e) hr
  have ho := F.output_compare (continuous_const (y := 0)) hr.continuous
    fun _ _ hx hy => (stream_range hf.1 hx hy).1
  rw [F.moving_const hs,he] at ho
  have h₁ : bentInput S k (fun x y => stream S e (x,y)) ≤ 2*S.diameterSq := by
    refine (S.incident_compare (hr.continuous.comp (S.bent_continuous k))
      (continuous_const (y := 2*S.diameterSq)) ?_).trans_eq (S.incident_const _)
    intro x hx
    obtain ⟨hl,hu⟩ := ha.2.2.2 x hx
    exact (stream_range hf.1 hl hu).2
  have h₂ := integral_mono hi (F.weighted_integrable.const_mul _)
    (stream_bound ha ht hm hf.1 hf.2.1 ω)
  rw [integral_const_mul] at h₂
  change _ ≤ (streamCost S.R S.Q K-2*β*gainFloor S.R S.Q Θ)*F.weighted at h₂
  have hp : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  rw [rapidCap,le_div_iff₀ hh]
  change _ ≤ 2*S.diameterSq
  linarith only [mul_le_mul_of_nonneg_right hc hp,ho,h₁,h₂]

theorem rapid_leak (ha : admissible S k θ) (ht : θ ≤ Θ) (hm : S.a ≤ K)
    (hl : 0 < l) (hp : S.insidePad k l)
    (hf : F.turns k θ e β ω Ω) (hb : rapidFloor S.R S.Q Θ K ≤ β) :
    β*(1-F.leader e) ≤ faceScale S.R S.Q Ω K l*rapidCap S.R S.Q Θ := by
  refine (mul_le_mul_of_nonneg_left (leader_weight ha hm hl hp hf) hf.2.1).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (rapid_weight ha ht hm hf hb) (face_scale_pos _ _ _ _ hl).le

end Island

end Fusion.Transport
