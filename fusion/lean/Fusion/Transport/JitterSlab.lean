module

public import Fusion.Transport.CoreSlice
public import Fusion.Geometry.LabelMass

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry Set

variable {S : Cell} {t w h r z ρ : ℝ} {f : ℝ → ℝ}

theorem jitter_interval (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hw : 0 < w) (hh : 0 < h) (hm : h ≤ 1) (ht : |t| ≤ w/2)
    (he : ∀ x, |x| ≤ w*h/4 → f x = 1) :
    h/4 ≤ ∫ s in (0:ℝ)..1, (f (t+w*s)+f (t-w*s))/2 := by
  let g (s : ℝ) := f (t+w*s)
  let a := -t/w-h/4
  let b := -t/w+h/4
  have hc : Continuous g := hf.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hd : Continuous (fun s : ℝ => g (-s)) := hc.comp continuous_id.neg
  have hu : -1/2 ≤ -t/w ∧ -t/w ≤ 1/2 := by
    rw [le_div_iff₀ hw,div_le_iff₀ hw]
    rw [abs_le] at ht
    constructor <;> linarith
  have ha : -1 ≤ a := by unfold a; linarith
  have hb : b ≤ 1 := by unfold b; linarith
  have hab : a ≤ b := by unfold a b; linarith
  have he' : (∫ s in a..b, g s) = h/2 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 1) ?_).trans ?_
    · intro s hs
      rw [uIcc_of_le hab] at hs
      have hl := (div_le_iff₀ hw).mp (show -t/w ≤ s+h/4 by
        have := hs.1; unfold a at this; linarith)
      have hr := (le_div_iff₀ hw).mp (show s-h/4 ≤ -t/w by
        have := hs.2; unfold b at this; linarith)
      exact he _ (abs_le.mpr ⟨by linarith,by linarith⟩)
    · rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold a b
      ring
  have hv := intervalIntegral.integral_mono_interval (μ := volume) ha hab hb
    (Filter.Eventually.of_forall (fun s => show 0 ≤ g s from hn _)) (hc.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1),he'] at hv
  have hj : (∫ s in (0:ℝ)..1, g (-s)) = ∫ s in (-1:ℝ)..0, g s := by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
  have hs : (fun s : ℝ => f (t+w*s)+f (t-w*s)) = fun s => g s+g (-s) := by
    ext s; simp [g,sub_eq_add_neg]
  rw [intervalIntegral.integral_div,hs]
  change h/4 ≤ (∫ s in (0:ℝ)..1, g s + g (-s))/2
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),hj]
  linarith only [hv]

theorem jitter_average (hw : 0 < S.w) (hh : 0 < h) (hm : h ≤ 1)
    (ht : 2*(S.b+|S.d|) ≤ S.w) (he : ∀ x, |x| ≤ S.w*h/4 → Source.weight S ρ x = 1) :
    h/4 ≤ S.labelMass ρ := by
  rw [Source.jitter_mean,← show (∫ _t in (0:ℝ)..1, h/4) = h/4 by simp]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (((Source.avg_cont S ρ S.w 1).comp (continuous_const.mul (continuous_id.pow S.p))).intervalIntegrable
      _ _) ?_
  intro t ht'
  let a := S.b*t^S.p
  have ha : 0 ≤ a := mul_nonneg S.width.le (pow_nonneg ht'.1 _)
  have hb : a ≤ S.b := mul_le_of_le_one_right S.width.le (pow_le_one₀ ht'.1 ht'.2)
  have hu : |S.d+a| ≤ S.w/2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg ha]
    linarith
  have hv : |S.d-a| ≤ S.w/2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha]
    linarith
  let g (u s : ℝ) := (Source.weight S ρ (u+S.w*s)+Source.weight S ρ (u-S.w*s))/2
  have hc (u : ℝ) : Continuous (g u) := by
    have := Source.weight_cont S ρ
    unfold g
    fun_prop
  have hl (u : ℝ) (hu' : |u| ≤ S.w/2) : h/4 ≤ ∫ s in (0:ℝ)..1, g u s :=
    jitter_interval (Source.weight_cont S ρ) (Source.weight_nonneg S ρ) hw hh hm hu' he
  unfold Source.avg Source.quad
  simp only [pow_one]
  change _ ≤ ∫ s in (0:ℝ)..1, (g (S.d+a) s+g (S.d-a) s)/2
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  linarith only [hl _ hu,hl _ hv]

end Island

end Fusion.Transport
