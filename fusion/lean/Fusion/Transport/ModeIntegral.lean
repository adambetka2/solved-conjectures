module

public import Fusion.Transport.FoldSignal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}

variable {f : ℝ → ℝ → ℝ}

theorem fan_family (hf : Continuous (Function.uncurry f)) (n : ℕ) (b : ℝ) :
    Continuous (Function.uncurry fun u => Cell.fan n b (f u)) := by
  let g (w : ℝ × ℝ) (t : ℝ) := Cell.litPair n b (f w.1) w.2 t
  have hh : Continuous (Function.uncurry g) :=
    ((hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add
      (continuous_const.mul (continuous_snd.pow n))))).add
      (hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.sub
        (continuous_const.mul (continuous_snd.pow n)))))).div_const 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hh 0 1

theorem incident_family (S : Cell) (hf : Continuous (Function.uncurry f)) :
    Continuous fun u => S.incident (f u) := by
  simp only [Cell.incident_fan]
  exact (fan_family (fan_family hf S.p S.b) 1 S.w).comp
    (continuous_id.prodMk continuous_const)

theorem fan_exchange (hf : Continuous (Function.uncurry f)) (n : ℕ) (b x : ℝ)
    (ht : a ≤ t) :
    (∫ u in a..t, Cell.fan n b (f u) x) =
      Cell.fan n b (fun y => ∫ u in a..t, f u y) x := by
  let g (u v : ℝ) := Cell.litPair n b (f u) x v
  have hc : Continuous (Function.uncurry g) :=
    ((hf.comp (continuous_fst.prodMk (continuous_const.add
      (continuous_const.mul (continuous_snd.pow n))))).add
      (hf.comp (continuous_fst.prodMk (continuous_const.sub
        (continuous_const.mul (continuous_snd.pow n)))))).div_const 2
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have he : (∫ u in a..t, Cell.fan n b (f u) x) = ∫ v in (0:ℝ)..1, ∫ u in a..t, g u v := by
    simp only [Cell.fan,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hi
  rw [he,Cell.fan]
  have h (y : ℝ) : Continuous fun u => f u y :=
    hf.comp (continuous_id.prodMk continuous_const)
  refine intervalIntegral.integral_congr fun v _ => ?_
  unfold g Cell.litPair
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    ((h _).intervalIntegrable _ _) ((h _).intervalIntegrable _ _)]

theorem incident_exchange (S : Cell) (hf : Continuous (Function.uncurry f)) (ht : a ≤ t) :
    (∫ u in a..t, S.incident (f u)) = S.incident (fun y => ∫ u in a..t, f u y) := by
  simp only [Cell.incident_fan]
  rw [fan_exchange (fan_family hf S.p S.b) 1 S.w S.d ht]
  congr 1
  exact funext fun y => fan_exchange hf S.p S.b y ht

end Angular

end Fusion.Transport
