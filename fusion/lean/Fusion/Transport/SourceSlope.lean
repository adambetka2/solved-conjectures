module

public import Fusion.Transport.Resolution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry

variable (S : Cell) {k : ℝ}

theorem sample_product (k x : ℝ) :
    sampleLabel S k x = ((sin (k*(x+S.sourceY x))/k)^2 - (x-S.sourceY x)^2)/4 := by
  unfold sampleLabel bentX bentY Geometry.bend
  ring

theorem transverse_rate (x : ℝ) : HasDerivAt S.sourceY (-S.m) x := by
  unfold Cell.sourceY
  simpa only [mul_one] using (((hasDerivAt_id' x).sub_const S.d).const_mul S.m).const_sub S.c

theorem sample_first (hk : 0 < k) (x : ℝ) :
    HasDerivAt (sampleLabel S k) ((1-S.m)*sin (2*k*(x+S.sourceY x))/(4*k) -
      (1+S.m)*(x-S.sourceY x)/2) x := by
  rw [show sampleLabel S k = _ from funext (sample_product S k)]
  have he := (hasDerivAt_id' x).add (transverse_rate S x)
  have ho := (hasDerivAt_id' x).sub (transverse_rate S x)
  convert ((((he.const_mul k).sin.div_const k).fun_pow 2).sub (ho.fun_pow 2)).div_const 4 using 1
  simp only [Pi.add_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [mul_assoc (2:ℝ) k,Real.sin_two_mul]
  field_simp
  ring

theorem sample_second (hk : 0 < k) (x : ℝ) :
    HasDerivAt (deriv (sampleLabel S k))
      (((1-S.m)^2*cos (2*k*(x+S.sourceY x))-(1+S.m)^2)/2) x := by
  rw [show deriv (sampleLabel S k) = fun y =>
    (1-S.m)*sin (2*k*(y+S.sourceY y))/(4*k)-(1+S.m)*(y-S.sourceY y)/2 from
    funext fun y => (sample_first S hk y).deriv]
  have he := (hasDerivAt_id' x).add (transverse_rate S x)
  have ho := (hasDerivAt_id' x).sub (transverse_rate S x)
  convert ((((he.const_mul (2*k)).sin.const_mul (1-S.m)).div_const (4*k))).sub
    ((ho.const_mul (1+S.m)).div_const 2) using 1
  simp only [Pi.add_apply]
  field_simp
  ring

end Island

end Fusion.Transport
