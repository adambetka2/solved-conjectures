module

public import Fusion.Transport.SourceEdge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Set

variable {S : Cell} {f : ℝ → ℝ} {w : ℝ}

def jitter (f : ℝ → ℝ) (w u : ℝ) : ℝ := ∫ v in (-1:ℝ)..1, f (u+w*v)

def arms (S : Cell) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (jitter f S.w (S.d+S.b*t^S.p)+jitter f S.w (S.d-S.b*t^S.p))/4

theorem arms_continuous (S : Cell) (hf : Continuous f) : Continuous (arms S f) := by
  have hu : Continuous (Function.uncurry fun u v : ℝ => f (u+S.w*v)) := by
    unfold Function.uncurry
    fun_prop
  have hc : Continuous (jitter f S.w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      hu (-1) 1
  unfold arms
  fun_prop

theorem jitter_nonneg (w u : ℝ) (hn : ∀ x, 0 ≤ f x) : 0 ≤ jitter f w u :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => hn _

theorem arms_nonneg (S : Cell) (hn : ∀ x, 0 ≤ f x) (t : ℝ) : 0 ≤ arms S f t :=
  div_nonneg (add_nonneg (jitter_nonneg _ _ hn) (jitter_nonneg _ _ hn)) (by norm_num)

theorem incident_arms (S : Cell) (hf : Continuous f) :
    S.incident f = ∫ t in (0:ℝ)..1, arms S f t := by
  let g (v t : ℝ) := Cell.litPair S.p S.b f (S.d+S.w*v) t
  let G (v : ℝ) := ∫ t in (0:ℝ)..1, g v t
  have hc : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g Cell.litPair
    fun_prop
  have hG : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc 0 1
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc (-1) 1)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have he : S.incident f = (∫ v in (-1:ℝ)..1, G v)/2 := by
    have hh : S.incident f = ∫ v in (0:ℝ)..1, (G (-v)+G v)/2 := by
      unfold Cell.incident spread
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [G,g,Cell.litPair]
      rw [mul_neg,← sub_eq_add_neg,add_comm]
    have hn : Continuous (fun v => G (-v)) := by fun_prop
    rw [hh,intervalIntegral.integral_div,intervalIntegral.integral_add
      (hn.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_add_adjacent_intervals
        (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  rw [he]
  have hw : (∫ v in (-1:ℝ)..1, G v) = ∫ t in (0:ℝ)..1, ∫ v in (-1:ℝ)..1, g v t := by
    simp only [G,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact integral_integral_swap hi
  rw [hw,← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h (u : ℝ) : Continuous fun v : ℝ => f (u+S.w*v) := by fun_prop
  have hh : (fun v => g v t) = fun v =>
      (f (S.d+S.b*t^S.p+S.w*v)+f (S.d-S.b*t^S.p+S.w*v))/2 := by
    ext v
    unfold g Cell.litPair
    ring_nf
  rw [hh,intervalIntegral.integral_div,intervalIntegral.integral_add
    ((h _).intervalIntegrable _ _) ((h _).intervalIntegrable _ _)]
  unfold arms jitter
  ring

end Island

end Fusion.Transport
