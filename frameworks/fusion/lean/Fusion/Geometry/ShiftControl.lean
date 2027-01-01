module

public import Fusion.Geometry.ShiftPair
public import Fusion.Geometry.ShiftCharge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

def multiplier (B : FlightBox) (D : ℝ) : ℝ := √(4*allowance B*D)

theorem multiplier_pos (B : FlightBox) {D : ℝ} (hd : 0 < D) : 0 < multiplier B D := by
  have := zero_lt_one.trans_le (allowance_one B)
  unfold multiplier
  positivity

theorem Pair.control (hp : Pair B F G k θ e β ω ω' C) (hb : 0 < β) (f : Marks c)
    {D : ℝ} (hd : 0 < D) (hs : 0 ≤ s)
    (hi : F.score (power f)+G.score (power f) ≤ D*s^2) :
    |F.score f-G.score f| ≤ multiplier B D*s*min 1 (ratio c β ω ω') := by
  have hj : 0 ≤ min 1 (ratio c β ω ω') := le_min zero_le_one (ratio_nonneg c β ω ω')
  have hv := multiplier_pos B hd
  have ht := zero_lt_one.trans_le (allowance_one B)
  have hn := add_nonneg ((sq_nonneg _).trans (power_floor hp.left f))
    ((sq_nonneg _).trans (power_floor hp.right f))
  have hg := mul_le_mul (mul_le_mul_of_nonneg_left (hp.small hb) (by norm_num : (0:ℝ) ≤ 4))
    hi hn (by positivity)
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  refine ((power_price hp.left hp.right hp.charge f).trans hg).trans_eq ?_
  rw [mul_pow,mul_pow,multiplier,sq_sqrt (by positivity)]
  ring

end Fusion.Geometry.Beam
