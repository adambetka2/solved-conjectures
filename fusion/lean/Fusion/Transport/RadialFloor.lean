module

public import Fusion.Transport.IslandRadius

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ : ℝ}

theorem radius_span {x y R Q : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    x^2 + y^2 ≤ R^2 + Q^2 :=
  add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_le_sq.mpr (hy.trans (le_abs_self _)))

theorem radius_cap {x y R Q : ℝ} (k : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    radius k x y ≤ R^2+Q^2+k^2*(R^2+Q^2)^2 :=
  add_le_add (radius_span hx hy) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (radius_span hx hy) 2) (sq_nonneg _))

private theorem parallel_floor {u h r s d m D : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hd : d^2 ≤ s^2) (hc : u*s ≤ 1/4) (hh : 3/4 ≤ h) (hm : h*s ≤ m)
    (hθ : 0 ≤ θ) (hr : r = 1/(1+θ*m)) (hp : 0 < D) (hD : 1/D ≤ r) :
    3/D^2*s ≤ h*r*((1+2*u*s)*(4*s) + 2*u*(2*d)^2) +
      (-u*d*r-2*θ*r^2*h^2*d)*((1+2*u*s)*(2*d)) := by
  have hh' : 0 < h := by linarith
  have hm' := (mul_nonneg hh'.le hs).trans hm
  have hr' : 0 < r := (one_div_pos.mpr hp).trans_le hD
  have he : r*s - r^2*s = θ*r^2*(m*s) := by
    rw [hr]
    field_simp
    ring
  have hd' : h*d^2 ≤ m*s := (mul_le_mul_of_nonneg_left hd hh'.le).trans (by
    simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_right hm hs)
  have hc' : r^2*s ≤ r*s - θ*r^2*(h*d^2) := by
    linarith only [he,mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ θ*r^2)]
  have hw : 1 ≤ 1+2*u*s := le_add_of_nonneg_right (by positivity)
  have hL : 3 ≤ 4*h*(1+2*u*s) :=
    (by linarith only [hh] : 3 ≤ 4*h).trans (le_mul_of_one_le_right (by positivity) hw)
  have hn : 0 ≤ 8*h-2*(1+2*u*s) := by linarith only [hc,hh]
  have hδ := mul_nonneg hn (show 0 ≤ u*r*d^2 by positivity)
  calc
    3/D^2*s = 3*((1/D)^2*s) := by ring
    _ ≤ 3*(r^2*s) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2) hs) (by norm_num)
    _ ≤ 4*h*(1+2*u*s)*(r*s - θ*r^2*(h*d^2)) :=
      mul_le_mul hL hc' (by positivity) (by positivity)
    _ ≤ _ := by linarith only [hδ]

theorem generator_radius (ha : admissible S k θ) (z : Rect S) :
    3*S.a^2 + 3/S.factor θ^2*(z.1.val^2+z.2.val^2) ≤ generator k θ (potential k) z := by
  obtain ⟨hk,hc,ht,_⟩ := ha
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hh := (height_range hk.le hc hx hy).1
  have hr := (metric_range hk.le hc ht hx hy).2.2.1
  have hs : k^2*(z.1.val^2+z.2.val^2) ≤ 1/4 := by
    have hu : z.1.val^2+z.2.val^2 ≤ (S.R+S.Q)^2 := by
      linarith only [radius_span hx hy,mul_pos S.span S.depth]
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg k)).trans (curvature_small hk.le hc S.span S.depth).2
  have hp : 0 < S.factor θ := zero_lt_one.trans_le (S.factor_one ht)
  have hl : 3/S.factor θ^2*(z.1.val^2+z.2.val^2) ≤ parallel k θ (potential k) z.1 z.2 := by
    rw [parallel,(orbit_radius _ _ _).1,(orbit_radius _ _ _).2]
    exact parallel_floor (d := z.1.val^2-z.2.val^2) (sq_nonneg _) (by positivity)
      (by linarith only [show 0 ≤ z.1.val^2*z.2.val^2 by positivity]) hs hh
      (norm_range _ _ _).1 ht rfl hp hr
  have hb : 3 ≤ perpendicular k (potential k) z.1 z.2 := by
    rw [radial_transverse]
    have he : 0 ≤ heightSq k z.1 z.2 := by linarith only [hh]
    have hw : 1 ≤ 1+2*k^2*(z.1.val^2+z.2.val^2) := le_add_of_nonneg_right (by positivity)
    exact ((by linarith only [hh] : 3 ≤ 4*heightSq k z.1 z.2).trans
      (le_mul_of_one_le_right (by positivity) hw)).trans (le_add_of_nonneg_right (by positivity))
  rw [generator]
  linarith only [hl,mul_le_mul_of_nonneg_left hb (sq_nonneg S.a)]

end Island

end Fusion.Transport
