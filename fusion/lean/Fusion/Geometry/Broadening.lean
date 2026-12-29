module

public import Fusion.Geometry.Source
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set MeasureTheory

namespace Source

variable {c : Cell} {ρ h k b : ℝ} {p : ℕ}

def weight (c : Cell) (ρ x : ℝ) : ℝ := lowLabel ρ (x * c.sourceY x)

def quad (c : Cell) (ρ a b : ℝ) : ℝ :=
  ((weight c ρ (c.d + a + b) + weight c ρ (c.d + a - b)) / 2 +
    (weight c ρ (c.d - a + b) + weight c ρ (c.d - a - b)) / 2) / 2

def avg (c : Cell) (ρ a b : ℝ) (p : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, quad c ρ a (b * t ^ p)

theorem weight_cont (c : Cell) (ρ : ℝ) : Continuous (weight c ρ) := by
  unfold weight lowLabel Cell.sourceY
  fun_prop

theorem quad_cont {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (c : Cell) (ρ : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => quad c ρ (f x) (g x)) := by
  have hh := weight_cont c ρ
  unfold quad
  fun_prop

theorem avg_cont (c : Cell) (ρ b : ℝ) (p : ℕ) :
    Continuous (fun a => avg c ρ a b p) := by
  have h : Continuous (Function.uncurry (fun a t : ℝ => quad c ρ a (b * t ^ p))) :=
    quad_cont c ρ continuous_fst (continuous_const.mul (continuous_snd.pow p))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) h 0 1

theorem quad_comm (c : Cell) (ρ a b : ℝ) : quad c ρ a b = quad c ρ b a := by
  unfold quad
  rw [show c.d + a + b = c.d + b + a by ring, show c.d + a - b = c.d - b + a by ring,
    show c.d - a + b = c.d + b - a by ring, show c.d - a - b = c.d - b - a by ring]
  ring

theorem ribbon_mean (c : Cell) (ρ : ℝ) :
    c.labelMass ρ = ∫ s in (0 : ℝ)..1, avg c ρ (c.w * s) c.b c.p := by
  unfold Cell.labelMass Cell.incident spread avg
  apply intervalIntegral.integral_congr
  intro s _
  have he (z : ℝ) : Continuous (fun t : ℝ =>
      (weight c ρ (z + c.b * t ^ c.p) + weight c ρ (z - c.b * t ^ c.p)) / 2) := by
    have hh := weight_cont c ρ
    fun_prop
  dsimp only [quad]
  symm
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((he _).intervalIntegrable _ _) ((he _).intervalIntegrable _ _)]
  rfl

theorem jitter_mean (c : Cell) (ρ : ℝ) :
    c.labelMass ρ = ∫ t in (0 : ℝ)..1, avg c ρ (c.b * t ^ c.p) c.w 1 := by
  let f (s t : ℝ) := quad c ρ (c.w * s) (c.b * t ^ c.p)
  have hc : Continuous (Function.uncurry f) :=
    quad_cont c ρ (continuous_const.mul continuous_fst) (continuous_const.mul (continuous_snd.pow _))
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [ribbon_mean]
  unfold avg
  simp only [intervalIntegral.integral_of_le zero_le_one, pow_one]
  rw [integral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  exact setIntegral_congr_fun measurableSet_Ioc (fun s _ => quad_comm c ρ _ _)

theorem weight_nonneg (c : Cell) (ρ x : ℝ) : 0 ≤ weight c ρ x := le_max_left _ _

theorem weight_one (hρ : 0 < ρ) {x : ℝ} (hx : |x * c.sourceY x| ≤ ρ) :
    weight c ρ x = 1 := by
  have h := (div_le_one hρ).mpr hx
  unfold weight lowLabel
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem weight_zero (hρ : 0 < ρ) {x : ℝ} (hx : 2 * ρ ≤ |x * c.sourceY x|) :
    weight c ρ x = 0 := by
  have h := (le_div_iff₀ hρ).mpr hx
  unfold weight lowLabel
  rw [max_eq_left (min_le_of_right_le (by linarith))]

theorem quad_nonneg (c : Cell) (ρ a b : ℝ) : 0 ≤ quad c ρ a b :=
  div_nonneg (add_nonneg
    (div_nonneg (add_nonneg (weight_nonneg _ _ _) (weight_nonneg _ _ _)) (by norm_num))
    (div_nonneg (add_nonneg (weight_nonneg _ _ _) (weight_nonneg _ _ _)) (by norm_num)))
    (by norm_num)

end Source

end Fusion.Geometry
