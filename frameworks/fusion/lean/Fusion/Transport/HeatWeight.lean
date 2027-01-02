module

public import Fusion.Transport.HeatBarrier

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ t d : ℝ} {u : Test}

def density (t d : ℝ) (z : Rect S) : ℝ :=
  (z.1.val^2+z.2.val^2)*kernel t d (z.1.val*z.2.val)

theorem density_pos (t d : ℝ) (z : Rect S) : 0 ≤ density t d z :=
  mul_nonneg (by positivity) (kernel_pos _ _ _).le

theorem focus_smooth (t d : ℝ) : ContDiff ℝ 2 (focus t d) :=
  (kernel_smooth _ _).comp (contDiff_fst.mul contDiff_snd)

theorem marked_error (hu : ContDiff ℝ 2 u) (k θ t : ℝ) (hd : 0 < d) (z : Rect S) :
    |generator k θ (marked u (kernel t d)) z -
      generator k θ u z*kernel t d (z.1.val*z.2.val)| ≤
      S.a^2/d^2 * (|slopeCost k u z.1 z.2| *d +
      6*|Geometry.normSq k z.1 z.2*u (point z)|)*kernel t d (z.1.val*z.2.val) := by
  let v := z.1.val*z.2.val
  let C := slopeCost k u z.1 z.2
  let A := Geometry.normSq k z.1 z.2*u (point z)
  have he : generator k θ (marked u (kernel t d)) z - generator k θ u z*kernel t d v =
      S.a^2*(C*deriv (kernel t d) v+A*deriv (deriv (kernel t d)) v) := by
    rw [generator,generator,parallel_mark hu,perpendicular_mark hu (kernel_smooth _ _)]
    dsimp [C,A,v,point]
    ring
  obtain ⟨hl,hr⟩ := kernel_rates hd t v
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg C))
    (mul_le_mul_of_nonneg_left hr (abs_nonneg A))) (sq_nonneg _)).trans ?_
  change S.a^2*(|C| *(kernel t d v/d)+|A| *(6*kernel t d v/d^2)) ≤
    S.a^2/d^2*(|C| *d+6*|A|)*kernel t d v
  exact le_of_eq (by field_simp)

theorem focus_error (ha : admissible S k θ) (t : ℝ) (hd : 0 < d) (hm : d ≤ S.diameterSq)
    (z : Rect S) : |generator k θ (focus t d) z| ≤ (7*S.a^2/d^2)*density t d z := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hn := norm_nonnegative (metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy).1
  have he : marked (fun _ => 1) (kernel t d) = focus t d := by ext; simp [marked,focus]
  have hi := marked_error (u := fun _ => 1) contDiff_const k θ t hd z
  rw [he,generator_const,zero_mul,sub_zero,mul_one,abs_of_nonneg hn] at hi
  have hs := (mul_le_mul_of_nonneg_left hm
    (abs_nonneg (slopeCost k (fun _ => 1) z.1 z.2))).trans (constant_slope ha _ _)
  have hp := add_le_add hs (mul_le_mul_of_nonneg_left (norm_range k z.1 z.2).2
    (by norm_num : (0:ℝ) ≤ 6))
  refine hi.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ S.a^2/d^2)) (kernel_pos t d (z.1.val*z.2.val)).le).trans ?_)
  exact le_of_eq (by unfold density; ring)

theorem barrier_error (ha : admissible S k θ) (t : ℝ) (hd : 0 < d) (hm : d ≤ S.diameterSq)
    (hc : 32*(S.factor θ^2*S.diameterSq)*S.a^2 ≤ d^2) (z : Rect S) :
    generator k θ (marked (barrier S k) (kernel t d)) z ≤
      -(2/S.factor θ^2)*density t d z := by
  let X := z.1.val^2+z.2.val^2
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hp := size_pos S
  have hf := zero_lt_one.trans_le (S.factor_one ha.2.2.1)
  have hn := norm_nonnegative (metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy).1
  obtain ⟨hl,hu⟩ := barrier_value ha hx hy
  have hn' := mul_le_mul (norm_range k z.1 z.2).2 hu hl (by positivity)
  have hc' : |slopeCost k (barrier S k) z.1 z.2| * d +
      6*|Geometry.normSq k z.1 z.2*barrier S k (point z)| ≤ 20*S.diameterSq*X := by
    dsimp [X,point]
    rw [abs_of_nonneg (mul_nonneg hn hl)]
    linarith only [hn',mul_le_mul (barrier_slope ha hx hy) hm hd.le (by positivity)]
  have he : S.a^2/d^2 * (20*S.diameterSq) ≤ 1/S.factor θ^2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hc,show 0 ≤ S.factor θ^2*S.diameterSq*S.a^2 by positivity]
  have hi := (le_abs_self _).trans (marked_error (barrier_smooth S k) k θ t hd z)
  have h₁ : _ ≤ 1/S.factor θ^2*X := (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ S.a^2/d^2)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by unfold X; positivity))
  have hv := (kernel_pos t d (z.1.val*z.2.val)).le
  have h₂ := hi.trans (mul_le_mul_of_nonneg_right h₁ hv)
  unfold X at h₂
  unfold density
  have h₃ := mul_le_mul_of_nonneg_right (barrier_floor ha z) hv
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem density_integrable (F : Flux S) (t d : ℝ) :
    Integrable (density t d) (F.heat : Measure (Rect S)) := by
  have hc : Continuous (density t d (S := S)) :=
    ((continuous_fst.subtypeVal.pow 2).add (continuous_snd.subtypeVal.pow 2)).mul
      ((kernel_smooth _ _).continuous.comp (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Island

end Fusion.Transport
