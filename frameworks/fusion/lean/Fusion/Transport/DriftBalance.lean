module

public import Fusion.Transport.DriftRadius

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ ν b : ℝ} {v : Island.Flow S}

namespace Island

def gauge (k b : ℝ) : Test := fun p => probe (-b) (potential k p)

theorem gauge_smooth (k b : ℝ) : ContDiff ℝ 2 (gauge k b) :=
  (probe_smooth (-b)).comp (potential_smooth k)

theorem gauge_cap {x y : ℝ} (k b : ℝ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    gauge k b (x,y) ≤ probe (-b) (S.diameterSq+k^2*S.diameterSq^2) :=
  (probe_mono (-b)).monotone (radius_cap k hx hy)

theorem moving_barrier (ha : admissible S k θ) (hv : limited v ν) :
    ∃ w : Test, ContDiff ℝ 2 w ∧ ∀ z : Rect S, 1 ≤ w (point z) ∧ moving k θ v w z ≤ -1 := by
  let c := 3*S.a^2
  let t := ν/S.a^2
  let A := probe (-t) (S.diameterSq+k^2*S.diameterSq^2)
  have hc : 0 < c := mul_pos (by norm_num) (sq_pos_of_pos S.layer)
  have ht : 0 ≤ t := div_nonneg hv.1 (sq_nonneg _)
  have hr := full_rate S θ ν ha.2.2.1
  have he := cmp_scale (gauge_smooth k t) (-1/c)
  refine ⟨(fun _ => 1+A/c) + (-1/c) • (gauge k t),contDiff_const.add he,fun z => ⟨?_,?_⟩⟩
  · have hh : gauge k t (point z) ≤ A := gauge_cap k t (abs_le.mpr z.1.property)
      (abs_le.mpr z.2.property)
    change 1 ≤ 1+A/c+(-1/c)*gauge k t (point z)
    field_simp
    linarith
  · have hh : c ≤ moving k θ v (gauge k t) z :=
      (le_add_of_nonneg_right (by positivity)).trans (boosted_radius ha hv ht hr.le z)
    rw [moving_add k θ v contDiff_const he,moving_const,moving_scale k θ v (gauge_smooth k t)]
    field_simp
    linarith

def movingLaw (ha : admissible S k θ) (hv : limited v ν) : HeatLaw S where
  sample := (curvedLaw ha).sample
  regular := (curvedLaw ha).regular
  visible := (curvedLaw ha).visible
  run := moving k θ v
  adds := moving_add k θ v
  scales := moving_scale k θ v
  zero := moving_const k θ v 0
  floor := moving_floor ha v
  barrier := moving_barrier ha hv

theorem moving_exists (ha : admissible S k θ) (hv : limited v ν) (hc : Continuous v) :
    ∃ F : Flux S, F.movingSteady k θ v := by
  obtain ⟨F,hF⟩ := (movingLaw ha hv).realize
  exact ⟨F,fun u hu => hF u hu (moving_continuous ha hc hu)⟩

end Island

open Island

theorem Flux.moving_radial (ha : Island.admissible S k θ) (hv : limited v ν)
    (hs : F.movingSteady k θ v) (hb : 0 ≤ b) (hc : 0 ≤ rate S θ ν b) :
    3*S.a^2*load F.heat + rate S θ ν b*F.weighted ≤ S.boost k b := by
  obtain ⟨hi,h⟩ := hs (gauge k b) (gauge_smooth k b)
  have he := F.output_compare (gauge_smooth k b).continuous
    (continuous_const (y := probe (-b) (S.diameterSq+k^2*S.diameterSq^2)))
    fun _ _ hx hy => gauge_cap k b hx hy
  rw [h,F.moving_const hs] at he
  have hf := integrable_const (μ := (F.heat : Measure (Rect S))) (3*S.a^2)
  have hw := F.weighted_integrable.const_mul (rate S θ ν b)
  have hm := integral_mono (hf.add hw) hi (boosted_radius ha hv hb hc)
  simp only [Pi.add_apply] at hm
  rw [integral_add hf hw,integral_const,smul_eq_mul,integral_const_mul] at hm
  change load F.heat * (3*S.a^2) + rate S θ ν b*F.weighted ≤ _ at hm
  rw [mul_comm (load F.heat)] at hm
  exact hm.trans (le_sub_iff_add_le'.mpr he)

theorem Flux.moving_weight (ha : Island.admissible S k θ) (hv : limited v ν)
    (hs : F.movingSteady k θ v) (hb : 0 ≤ b) (hc : 0 < rate S θ ν b) :
    F.weighted ≤ S.boost k b/rate S θ ν b := by
  rw [le_div_iff₀ hc,mul_comm]
  exact (le_add_of_nonneg_left (mul_nonneg (by positivity) (load_nonneg _))).trans
    (F.moving_radial ha hv hs hb hc.le)

end Fusion.Transport
