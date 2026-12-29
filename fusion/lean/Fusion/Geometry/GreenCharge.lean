module

public import Fusion.Geometry.CircuitPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open MeasureTheory CellTest

variable {c : Cell} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {r : ℝ → ℝ}
    {β ω ρ t δ : ℝ}

theorem green_continuous (t : ℝ) : Continuous (green t) := by unfold green; fun_prop

theorem green_range (ht : t ∈ Icc (0:ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ green t x ∧ green t x ≤ 1/4 := by
  refine ⟨sub_nonneg.mpr (le_min (mul_le_of_le_one_right ht.1 hx.2)
    (mul_le_of_le_one_left hx.1 ht.2)),?_⟩
  unfold green
  rcases le_total t x with h|h
  · rw [min_eq_left h]
    linarith only [sq_nonneg (t-1/2),mul_le_mul_of_nonneg_left h ht.1]
  rw [min_eq_right h]
  linarith only [sq_nonneg (x-1/2),mul_le_mul_of_nonneg_right h hx.1]

theorem green_cost (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) : |green t x-green t y| ≤ |x-y| := by
  have he (u v : ℝ) (hu : v ≤ u) : |green t u-green t v| ≤ u-v := by
    have hl := min_le_min le_rfl hu (a := t)
    have hh : min t u-min t v ≤ u-v := by
      rcases le_total t v with h|h
      · rw [min_eq_left h,min_eq_left (h.trans hu)]
        linarith
      rw [min_eq_right h]
      linarith only [min_le_right t u]
    have hm := mul_nonneg ht.1 (sub_nonneg.mpr hu)
    have hn := mul_le_of_le_one_left (sub_nonneg.mpr hu) ht.2
    unfold green
    exact abs_le.mpr ⟨by linarith only [hl,hn],by linarith only [hh,hm]⟩
  rcases le_total y x with h|h
  · exact (he _ _ h).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm x y]
  exact (he _ _ h).trans (le_abs_self _)

theorem thermal_power (hf : F.total = 1) (h : calibrated T β ρ F μ r)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ temperature μ r t ∧ temperature μ r t ≤ load F.plus/4 ∧
    |temperature μ r t-observed F (green t)| ≤ ρ/β*load F.plus+(1-load F.plus)/4 := by
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |green t x| ≤ 1/4 :=
    (abs_of_nonneg (green_range ht hx).1).le.trans (green_range ht hx).2
  refine ⟨integral_nonneg (fun z => (green_range ht (h.2.1.2.2 z.2)).1),?_,?_⟩
  · have hh := integral_mono (meter_integral μ h.2.1 (green_continuous t) he)
      (integrable_const (1/4:ℝ)) (fun z => (green_range ht (h.2.1.2.2 z.2)).2)
    rw [temperature,deposit,←(collected h.1).2]
    exact hh.trans_eq (by rw [integral_const,smul_eq_mul,load]; ring)
  exact (circuit_cost h hf (green_continuous t) he
    (fun x _ y _ => green_cost ht x y)).trans_eq (by ring)

end Fusion.Geometry.Strip
