module

public import Fusion.Geometry.LabelPower
public import Fusion.Geometry.HiddenDistance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

theorem Pair.comparison (hp : Pair B F G k θ e β ω ω' C) (hc : B.contains c k θ)
    (hb : 0 < β) {A : ℝ} (hd : 0 < δ) (ha : 0 < A) (hh : 0 ≤ h)
    (hf : F.output (gauge (δ/width B c β h) (focus c k e β ω) (carried id)) ≤ A)
    (hg : G.output (gauge (δ/width B c β h) (focus c k e β ω') (carried id)) ≤ A)
    (L : NNReal) (f : ℝ → ℝ) (hl : LipschitzWith L f) :
    |F.output (carried f)-G.output (carried f)| ≤
      multiplier B (spanFee B δ A)*(L:ℝ)*stepSize B c β ω ω' h := by
  let m₀ := focus c k e β ω
  let u := Marks.restrict c (centered_continuous hl.continuous m₀)
  let d := |ω-ω'|/β
  let w := width B c β h
  have hw : 0 < w := width_pos B c hb hh
  have ht : 0 ≤ d := by unfold d; positivity
  have hl' : 0 ≤ (L:ℝ) := L.coe_nonneg
  have hc' := spanFee_pos B hd ha
  have hi := hp.control hb u hc' (by positivity : 0 ≤ (L:ℝ)*(w+d))
    ((add_le_add (centered_square hp.left hd hw hf L f hl m₀)
      (centered_square hp.right hd hw hg L f hl m₀)).trans
        (square_allowance hd ha hw ht (focus_distance hc hp.left.1 hb ω ω')))
  unfold u at hi
  rw [centered_mean hp.left hl.continuous,centered_mean hp.right hl.continuous,sub_sub_sub_cancel_right] at hi
  have hs : (w+d)*min 1 (ratio c β ω ω') ≤ stepSize B c β ω ω' h := by
    rw [add_mul,add_comm]
    exact add_le_add (mul_le_of_le_one_right ht (min_le_left _ _)) le_rfl
  refine hi.trans ?_
  rw [← mul_assoc,mul_assoc (multiplier B (spanFee B δ A)*(L:ℝ))]
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg (multiplier_pos B hc').le hl')

theorem step_nonneg (B : FlightBox) (c : Cell) (hb : 0 < β) (hh : 0 ≤ h) (ω ω' : ℝ) :
    0 ≤ stepSize B c β ω ω' h :=
  add_nonneg (by positivity) (mul_nonneg (width_pos B c hb hh).le
    (le_min zero_le_one (ratio_nonneg _ _ _ _)))

theorem obscurity_nonneg (B : FlightBox) (c : Cell) (β ω ω' : ℝ) :
    0 ≤ obscurity B c β ω ω' :=
  mul_nonneg (exp_pos _).le (le_min zero_le_one (ratio_nonneg _ _ _ _))

end Fusion.Geometry.Beam

namespace Fusion.Geometry

open Beam Transport Island Real

theorem exit_stability : ExitStabilityTarget := by
  intro B
  obtain ⟨δ,A,b₀,hd,ha,hb,hc⟩ := centered_exit B
  let L₁ := Beam.multiplier B (2*leakage B)
  let L₂ := Beam.multiplier B (spanFee B δ A)
  have hl := (decay_pos B).2.1
  have hp : 0 < L₁ := Beam.multiplier_pos B (by positivity)
  refine ⟨max L₁ L₂,max b₀ (max (threshold B) (rapidFloor B.R B.Q B.Θ B.K)),
    lt_max_of_lt_left hp,lt_max_of_lt_left hb,?_⟩
  intro c F k θ e β ω ω' hv ht hr hw
  obtain ⟨hi,hj⟩ := max_le_iff.mp hr
  obtain ⟨hu,hg⟩ := max_le_iff.mp hj
  have hβ := hb.trans_le hi
  obtain ⟨G,C,h⟩ := pair_exists hv ht hg hw
  refine ⟨G,h.right,h.aligned,h.distance hβ,(h.hidden hv hu).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (obscurity_nonneg _ _ _ _ _)),?_⟩
  intro t w he hf L f hm
  have hy := (hc c F k θ e β ω t w hv ht hi he hf).2
  have hz := (hc c G k θ e β ω' t w hv h.right hi he hf).2
  exact (h.comparison hv hβ hd ha he hy hz L f hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) L.coe_nonneg) (step_nonneg B c hβ he ω ω'))

end Fusion.Geometry
