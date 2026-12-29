module

public import Fusion.Transport.ModeProfile

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}
    {q v A u y L : ℝ}

theorem fold_ratio (hw : 0 < w) (hp : 0 < P) (hv : v ∈ Icc (0:ℝ) 1) (hl : v^2*P ≤ p) :
    v*fold w p ≤ fold w P := by
  have ha := hv.1
  have he : v*√P ≤ √|p| := by
    have hh := Real.sqrt_le_sqrt (hl.trans (le_abs_self _))
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha] at hh
  rw [fold,fold,abs_of_pos hp,← mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,mul_max_of_nonneg _ _ ha,mul_one]
  refine max_le (hv.2.trans (le_max_left _ _)) (le_max_of_le_right ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he hw.le

theorem ModeControl.coefficient_bound (hc : ModeControl B S k m₀ C)
    (hb : B.contains S k θ) (hp : 0 < p) (z : ℝ) :
    coefficient B S k z p ≤ slopeCost B m₀ C*fold S.w p := by
  rw [← sensitivity_base B S k z p θ]
  exact (le_abs_self _).trans (hc.bound (setting_zero hb) hp z)

theorem ModeControl.density_bound (h : ModeControl B S k m₀ C)
    (hb : B.contains S k θ) (hc : 0 < C) (hp : 0 < P) (z : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    density B S k z P v ≤ 2*slopeCost B m₀ C*fold S.w P := by
  have ht := slopeCost_pos B h.track.tilt hc
  have hm := fold_pos S.w P
  by_cases hh : v = 0
  · rw [density,hh,mul_zero,mul_zero]
    positivity
  have hl := lt_of_le_of_ne hv.1 (Ne.symm hh)
  have he : 0 < P*v^2 := by positivity
  have hn := fold_pos S.w (P*v^2)
  have hu : v^2 ≤ 1 := pow_le_one₀ hv.1 hv.2
  have ha := h.coefficient_bound hb he z
  have hi := fold_ratio h.track.aperture hp hv (mul_comm (v^2) P).le
  unfold density spectrum
  calc
    _ ≤ (1-v^2)*(slopeCost B m₀ C*fold S.w (P*v^2))*(2*v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu))
        (by positivity)
    _ ≤ slopeCost B m₀ C*fold S.w (P*v^2)*(2*v) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (sub_le_self 1 (sq_nonneg _))) (by positivity)
    _ = 2*slopeCost B m₀ C*(v*fold S.w (P*v^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

theorem density_missing (hd : 0 < d) (hp : 0 < P)
    (hv : v ∈ Icc u 1) (hu : 0 < u) (hn : ¬∃ p, tuned B S k z (u^2) d P p) :
    density B S k z P v ≤ 2*d*fold S.w P := by
  have hl := hu.trans_le hv.1
  have ha : v^2 ≤ 1 := pow_le_one₀ hl.le hv.2
  have hb : u^2*P ≤ P*v^2 := by rw [mul_comm P]; gcongr; exact hv.1
  have ht := fold_pos S.w P
  have hc : coefficient B S k z (P*v^2) ≤ d*fold S.w P := le_of_not_gt fun h =>
    hn ⟨_,hb,mul_le_of_le_one_right hp.le ha,h.le⟩
  unfold density spectrum
  have hi := (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ha)).trans
    (mul_le_of_le_one_left (by positivity) (sub_le_self 1 (sq_nonneg _)))
  exact (mul_le_mul hi (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) hv.2)
    (by positivity) (by positivity)).trans_eq (by ring)


def cutoff (B : FlightBox) (m₀ C : ℝ) :=
  min 1 (meanFloor B/(8*slopeCost B m₀ C))

theorem cutoff_range (B : FlightBox) (hm : 0 < m₀) (hc : 0 < C) :
    0 < cutoff B m₀ C ∧ cutoff B m₀ C ≤ 1 ∧
    cutoff B m₀ C*(8*slopeCost B m₀ C) ≤ meanFloor B := by
  have ha := meanFloor_pos B
  have hn := slopeCost_pos B hm hc
  exact ⟨by unfold cutoff; positivity,min_le_left _ _,
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩

theorem ModeControl.select (h : ModeControl B S k m₀ C)
    (hb : B.contains S k θ) (hc : 0 < C) (hl : m₀ ≤ S.m) (hs : S.m ≤ 1)
    (hz : focused S k z) (hp : 0 < P) :
    ∃ p, tuned B S k z ((cutoff B m₀ C)^2) (meanFloor B/8) P p := by
  by_contra hn
  obtain ⟨hu,hu',hu''⟩ := cutoff_range B h.track.tilt hc
  let u := cutoff B m₀ C
  have ha := meanFloor_pos B
  have hf := fold_pos S.w P
  have hd := (density_mean B S k z P).1
  have hr := hz.mean hb (h.track.tilt.trans_le hl) hs hp
  have hx := intervalIntegral.integral_mono_on (μ := volume) hu.le (hd.intervalIntegrable _ _)
    intervalIntegrable_const (fun v hv => h.density_bound hb hc hp z ⟨hv.1,hv.2.trans hu'⟩)
  have hy := intervalIntegral.integral_mono_on (μ := volume) hu' (hd.intervalIntegrable _ _)
    intervalIntegrable_const (fun v hv => density_missing (by positivity) hp hv hu hn)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd.intervalIntegrable 0 u)
    (hd.intervalIntegrable u 1)] at hr
  rw [intervalIntegral.integral_const,smul_eq_mul] at hx hy
  dsimp only [u] at hr
  linarith only [hx,hy,hr,mul_le_mul_of_nonneg_right hu'' hf.le,
    mul_pos ha hf,mul_pos hu (mul_pos ha hf)]

end Angular

end Fusion.Transport
