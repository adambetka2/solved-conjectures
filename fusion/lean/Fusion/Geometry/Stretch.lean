module

public import Fusion.Geometry.ReturnChart

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real

variable {K V k v s z : ℝ} {S : Section} {D : Hardware} {U Y : ℝ → ℝ}

theorem stretch_range (D : Hardware) (hr : D.C.ray D.P.R U Y) (hv : v ∈ Icc 1 V) :
    0 < U v ∧ U v ≤ (D.P.R + D.C.δ) * V ∧ |Y v| ≤ D.C.Q := by
  obtain ⟨hl,hu,hy⟩ := Plate.ray_bounds hr hv.1
  have hh := D.C.growing
  have h₀ := D.P.span
  have h₁ := mul_le_mul_of_nonneg_left hv.1 (sub_nonneg.mpr D.outward.le)
  unfold Plate.fast at hu
  exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left hv.2 (add_nonneg h₀.le hh)],hy⟩

theorem leg_span (hs : |s| = 1) (hr : D.C.ray D.P.R U Y) (hv : v ∈ Icc 1 V) :
    |s * U v + Y v| ≤ D.legRange V := by
  obtain ⟨hp,hu,hy⟩ := D.stretch_range hr hv
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hs, one_mul, abs_of_pos hp]
  exact add_le_add hu hy

theorem leg_chart {A Z u : ℝ} (hb : D.legFits S K V) (hk : k ∈ Ioc 0 K) (hs : |s| = 1)
    (hr : D.C.ray D.P.R U Y) (hv : v ∈ Icc 1 V) :
    let B := Magnet.mk k S.M A Z u
    let X := s * U v
    let x := B.backX X (Y v)
    let y := B.backY X (Y v)
    B.X x y = X ∧ B.Y x y = Y v ∧ 0 < B.h x y :=
  (Magnet.mk k S.M A Z u).back_chart hk.1
    (branch_range hk hb.2.2.1 (leg_span hs hr hv))

theorem exact_leg (D : Hardware) (hz : |z| ≤ D.C.Q) :
    D.C.ray D.P.R (fun v => D.P.R * v) (fun v => z / v) := by
  refine ⟨by simp, by simpa using hz,?_⟩
  intro t ht
  have hp := zero_lt_one.trans_le ht
  have hu : HasDerivAt (fun v => D.P.R * v) D.P.R t := by
    simpa using (hasDerivAt_id' t).const_mul D.P.R
  have hy : HasDerivAt (fun v => z / v) (-z / t ^ 2) t := by
    simpa using! (hasDerivAt_const t z).div (hasDerivAt_id' t) hp.ne'
  refine ⟨hu.differentiableAt,hy.differentiableAt,?_,?_⟩
  · rw [hu.deriv,mul_comm,sub_self,abs_zero]
    exact D.C.growing
  · rw [hy.deriv,show t * (-z / t ^ 2) + z / t = 0 by field_simp; ring,abs_zero]
    exact D.C.shrinking

theorem label_motion (hr : D.C.ray D.P.R U Y) (hv : v ∈ Icc 1 V) :
    |U v * Y v - D.P.R * Y 1| ≤
      (V - 1) * (D.C.δ * D.C.Q + (D.P.R + D.C.δ) * D.C.η) := by
  have hd (t : ℝ) (ht : t ∈ Icc (1:ℝ) V) :
      HasDerivAt (U * Y) (deriv U t * Y t + U t * deriv Y t) t :=
    (hr.2.2 t ht.1).1.hasDerivAt.mul (hr.2.2 t ht.1).2.1.hasDerivAt
  let L := D.C.δ * D.C.Q + (D.P.R + D.C.δ) * D.C.η
  have hb (t : ℝ) (ht : t ∈ interior (Icc (1:ℝ) V)) :
      |deriv (U * Y) t| ≤ L := by
    have hi := interior_subset ht
    have hp := zero_lt_one.trans_le hi.1
    obtain ⟨hu,hh,hy⟩ := D.stretch_range hr (show t ∈ Icc (1:ℝ) t from ⟨hi.1,le_rfl⟩)
    obtain ⟨_,_,h₁,h₂⟩ := hr.2.2 t hi.1
    have hw := mul_le_mul h₁ hy (abs_nonneg _) D.C.growing
    have ha := mul_le_mul hh h₂ (abs_nonneg _) (hu.le.trans hh)
    rw [← abs_mul] at hw
    rw [← abs_of_pos hu, ← abs_mul] at ha
    rw [(hd t hi).deriv]
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul]
    simp only [abs_of_pos hp]
    rw [show t * (deriv U t * Y t + U t * deriv Y t) =
      (t * deriv U t - U t) * Y t + U t * (t * deriv Y t + Y t) by ring]
    apply (abs_add_le _ _).trans
    unfold L
    linarith only [hw,ha,mul_le_mul_of_nonneg_right hi.1 (mul_nonneg D.C.growing D.depth.le)]
  have he : ContinuousOn (U * Y) (Icc (1:ℝ) V) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have he' : DifferentiableOn ℝ (U * Y) (interior (Icc (1:ℝ) V)) := fun t ht =>
    (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hl := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv he he'
    (fun t ht => (abs_le.mp (hb t ht)).1) 1 ⟨le_rfl,hv.1.trans hv.2⟩ v hv hv.1
  have hu := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le he he'
    (fun t ht => (abs_le.mp (hb t ht)).2) 1 ⟨le_rfl,hv.1.trans hv.2⟩ v hv hv.1
  simp only [Pi.mul_apply,hr.1] at hl hu
  have hL : 0 ≤ L := add_nonneg (mul_nonneg D.C.growing D.depth.le)
    (mul_nonneg (add_nonneg D.P.span.le D.C.growing) D.C.shrinking)
  change _ ≤ (V - 1) * L
  have hm := mul_le_mul_of_nonneg_right hv.2 hL
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Fusion.Geometry.Hardware
