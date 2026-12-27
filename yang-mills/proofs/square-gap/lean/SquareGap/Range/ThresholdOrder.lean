module

public import SquareGap.Range.MagneticThreshold


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic

variable {a b : ℝ}

def rationalFloor (x y : ℝ) :=
  1 + 768*x^6 + (max ((192*x)^2-48) 0)^2 /
    (12 / y^4 + 4296 / x^8 + 72 / x^6 + 216 / (x^6 * y))

lemma rational_mono {x y u v : ℝ} (px : 0 < x) (py : 0 < y)
    (hx : x ≤ u) (hy : y ≤ v) : rationalFloor x y ≤ rationalFloor u v := by
  have pu := px.trans_le hx
  have pv := py.trans_le hy
  unfold rationalFloor
  gcongr

lemma floor_pos (hb : 0 ≤ b) : 0 < squareFloor b :=
  lt_of_lt_of_le (by positivity) (square_improvement hb)

lemma ratio_order (ha : 0 ≤ a) (hb : a ≤ b) :
    su2WilsonRatio a 2 ≤ su2WilsonRatio b 2 := by
  have c := ha.trans hb
  rw [Ball.step_mul 1 ha,Ball.step_mul 1 c,Ball.first_coeff,Ball.first_coeff]
  exact mul_le_mul (Ball.mean_ordered ha hb) (Ball.step_mono _ ha c hb)
    (Ball.step_nn _ ha) (Ball.mean_nn c)

theorem floor_order : FloorOrder := by
  intro a b ha hb
  rcases ha.eq_or_lt with h|h
  · rw [← h,squareFloor,Ball.mean_zero]
    norm_num
    exact le_trans (le_add_of_nonneg_right (by positivity)) (square_improvement (ha.trans hb))
  exact rational_mono (Sheet.mean_pos h) (second_positive h)
    (Ball.mean_ordered ha hb) (ratio_order ha hb)

def stepFloor (n : ℕ) (b : ℝ) :=
  b / (2*((n:ℝ)+2) + b * Ball.upperStep (n+1) b)

lemma step_lower (n : ℕ) (hb : 0 < b) : stepFloor n b ≤ Ball.step n b := by
  have p := Ball.step_pos (n+1) hb
  have e : Ball.step n b = b / (2*((n:ℝ)+2) + b * Ball.step (n+1) b) :=
    (eq_div_iff (by positivity)).mpr (Ball.step_id n hb.le)
  unfold stepFloor
  rw [e]
  exact div_le_div_of_nonneg_left hb.le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Ball.step_upper (n+1) hb) hb.le))

def threshold (b : ℝ) := 3/1000 * (rationalFloor (stepFloor 0 b) (stepFloor 0 b * stepFloor 1 b))^3

lemma threshold_le (ha : 0 < a) (h : a ≤ b) : threshold a ≤ 3/1000 * squareFloor b ^ 3 := by
  have p (n : ℕ) : 0 < stepFloor n a := by unfold stepFloor Ball.upperStep; positivity
  have s := step_lower 0 ha
  rw [Ball.step_first ha.le] at s
  have t : stepFloor 0 a * stepFloor 1 a ≤ su2WilsonRatio a 2 := by
    rw [Ball.step_mul 1 ha.le,Ball.first_coeff]
    exact mul_le_mul s (step_lower 1 ha) (p 1).le (Ball.mean_nn ha.le)
  have f : rationalFloor (stepFloor 0 a) (stepFloor 0 a * stepFloor 1 a) ≤ squareFloor a :=
    rational_mono (p _) (mul_pos (p _) (p _)) s t
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by have := p 0; have := p 1; unfold rationalFloor; positivity)
      (f.trans (floor_order ha.le h)) 3) (by norm_num)

theorem cost_threshold : CostThreshold := by
  constructor
  · intro b h
    refine le_trans ?_ (threshold_le (by norm_num) h)
    norm_num [threshold,rationalFloor,stepFloor,Ball.upperStep,max_def]
  intro b h
  refine le_trans ?_ (threshold_le (by norm_num) h)
  norm_num [threshold,rationalFloor,stepFloor,Ball.upperStep,max_def]

end Results.YMSquareBound.Range.Cubic
