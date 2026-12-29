module

public import Fusion.Geometry.ChannelPower
public import Fusion.Geometry.CalibrationPair

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

namespace Detector

variable {J : Detector} {D : Hardware} {V : ℝ} {B : Magnet}

theorem split_score (p : J.Encoder) (f : Flash) :
    J.score (J.idealCounts p f) =
      J.weight (p f.1.seen) * (1-J.ε) + J.weight (p f.2.seen) * J.ε := by
  simp [score,idealCounts,mul_add,Finset.sum_add_distrib,mul_ite]

theorem spot_bias (ha : J.A = D.P.R * D.C.Q) {s : Spot} (hs : J.possible D V B s) :
    |J.weight (J.optimal D B s.seen) - D.P.R*s.z| ≤ J.bias := by
  apply J.indexed _ hs.2.2
  rw [ha,abs_mul,abs_of_pos D.P.span]
  exact mul_le_mul_of_nonneg_left hs.1.1 D.P.span.le

theorem calibration_error (ha : J.A = D.P.R * D.C.Q) {f : Flash} {q : J.Counts}
    (hf : J.certified D V B (J.optimal D B) f q) :
    |J.score q - J.light D f| ≤ J.allowance := by
  have hp := sub_nonneg.mpr J.noise.2
  have hq := (J.score_error q _).trans (mul_le_mul_of_nonneg_left hf.2.2.2.2 J.span_nonneg)
  have he := abs_le.mp hq
  have h₁ := abs_le.mp (spot_bias ha hf.1)
  have h₂ := abs_le.mp (spot_bias ha hf.2.1)
  rw [split_score] at he
  rw [J.budget,light,abs_le]
  constructor
  · linarith [he.1,mul_le_mul_of_nonneg_left h₁.1 hp,mul_le_mul_of_nonneg_left h₂.1 J.noise.1]
  · linarith [he.2,mul_le_mul_of_nonneg_left h₁.2 hp,mul_le_mul_of_nonneg_left h₂.2 J.noise.1]

theorem contrast_distance {m a b x y u : ℝ} (h₁ : |x-a| ≤ m) (h₂ : |y-b| ≤ u) :
    |(x-y)/2-(a-b)/2| ≤ (m+u)/2 := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

end Detector

theorem calibration_cost : CalibrationTarget := by
  intro D S K V h hp k hk A Z u ht hu J ha
  have hr := (physical_arrival D S K V h k hk A Z u 1 ht hu abs_one).1
  refine ⟨Detector.calibration_floor hr ha,?_⟩
  intro f g q r hf hg
  exact (Detector.contrast_distance (Detector.calibration_error ha hf)
    (Detector.calibration_error ha hg)).trans_eq (by ring)

end Fusion.Geometry
