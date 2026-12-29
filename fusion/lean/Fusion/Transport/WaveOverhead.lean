module

public import Fusion.Transport.WaveBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle} {C e : ℝ}

theorem shape_cap (hb : B.contains S k θ) (z : Rect S) :
    |Geometry.normSq k z.1 z.2| ≤ z.1.val^2+z.2.val^2 := by
  have ha := hb.2.2.2.1
  have hn := norm_nonnegative (metric_range ha.1.le ha.2.1 ha.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).1
  rw [abs_of_nonneg hn]
  exact (norm_range _ _ _).2

theorem reduced_cap (hb : B.contains S k θ) (h : Tuning S.a β ω p q r b)
    (hw : |ω| ≤ B.Ω) (U : Bundle) (z : ℝ × ℝ) :
    |β*(-b*gradient k (angleShift B q r b (k,θ)) z*U (q,r,b) (k,θ) z)| ≤
      correction B U ((q,r,b),((k,θ),z)) := by
  rw [neg_mul,neg_mul,mul_neg,abs_neg,← mul_assoc,← mul_assoc,reduced h,abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_)
    (abs_nonneg _)) (abs_nonneg _)
  simp only [abs_mul,abs_of_nonneg (sq_nonneg S.a)]
  exact add_le_add (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S.layer.le hb.2.2.1 2) (abs_nonneg _))

private theorem sum_bound {g s u v j m t : ℝ} (hg : |g| ≤ 1) (hm : |m| ≤ s)
    (he : |e| = 1) :
    |g*j-q*m*u+e*(r*g*s*v+b*t)| ≤ |j|+|q| *s*|u|+|r| *s*|v|+|b| *|t| := by
  have hs := (abs_nonneg _).trans hm
  rw [add_assoc (_+_) (_*_*_)]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · simp only [abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hg)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) (abs_nonneg _))
  rw [abs_mul,he,one_mul]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul,abs_of_nonneg hs]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) hg) hs) (abs_nonneg _)) le_rfl

theorem rest_cap (hb : B.contains S k θ) (he : |e| = 1) (U V : Bundle) (z : Rect S)
    (hc : price B U V ((q,r,b),((k,θ),point z)) ≤ C) :
    |rest k θ q r b e (U (q,r,b) (k,θ)) (V (q,r,b) (k,θ)) (point z)| ≤ C := by
  have hg : |Island.gain k θ z.1 z.2| ≤ 1 := by
    rw [abs_of_pos (gain_pos hb.2.2.2.1 z)]
    exact (gain_range hb.2.2.2.1 z).2
  simp only [price,max_le_iff] at hc
  exact (sum_bound hg (shape_cap hb z) he).trans hc.2.2.2.2.2

theorem leading_cap (hb : B.contains S k θ) (h : Tuning S.a β ω p q r b)
    (hw : |ω| ≤ B.Ω) (he : |e| = 1) (U V : Bundle) (z : Rect S)
    (hc : price B U V ((q,r,b),((k,θ),point z)) ≤ C)
    (hi : B.l^2/2 < z.1.val*z.2.val →
      rest k θ q r b e (U (q,r,b) (k,θ)) (V (q,r,b) (k,θ)) (point z) =
        -b*gradient k (angleShift B q r b (k,θ)) (point z)*U (q,r,b) (k,θ) (point z)) :
    |β*rest k θ q r b e (U (q,r,b) (k,θ)) (V (q,r,b) (k,θ)) (point z)| ≤
      if z.1.val*z.2.val ≤ B.l^2/2 then β*C else C := by
  split
  next =>
    rw [abs_mul,abs_of_pos h.positive]
    exact mul_le_mul_of_nonneg_left (rest_cap hb he U V z hc) h.positive.le
  next hz =>
    rw [hi (not_le.mp hz)]
    simp only [price,max_le_iff] at hc
    exact (reduced_cap hb h hw U _).trans hc.2.2.2.2.1

end Wave

end Fusion.Transport
