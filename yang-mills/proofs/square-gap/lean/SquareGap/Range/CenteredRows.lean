module

public import SquareGap.Range.KernelMoments

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
variable {f g : Site → ℝ} {β : ℝ}

lemma mixed (β : ℝ) (hf : Continuous f) (hg : Continuous g) (a : ℝ) (x : Site) :
    (∫ y, (K β x y - a * f y) * act β g y ∂ν) =
      act β (act β g) x - a * (∫ y, f y * act β g y ∂ν) := by
  simp_rw [sub_mul, mul_assoc a]
  rw [integral_sub, integral_const_mul]
  · rfl
  · exact int ((row β x).mul (cont β hg))
  exact int (continuous_const.mul (hf.mul (cont β hg)))

lemma form_square (β : ℝ) (hf : Continuous f) :
    (∫ y, f y * act β (act β f) y ∂ν) = ∫ y, (act β f y)^2 ∂ν := by
  rw [form_swap β hf (cont β hf)]
  simp_rw [sq]

lemma center_row (β : ℝ) (hf : Continuous f) (x : Site) :
    let a := moment β f
    let h := act β f
    let g := fun y => h y - a * f y
    moment β (center β f x) =
      (moment β (K β x) - 2 * (h x * act β h x) + (h x)^2 * a) -
        2 * (f x * act β (act β g) x) +
        2 * (f x * h x) * (∫ y, f y * act β g y ∂ν) +
        f x ^ 2 * moment β g := by
  intro a h g
  have hh : Continuous h := cont _ hf
  have hg : Continuous g := hh.sub (continuous_const.mul hf)
  have hc : Continuous (fun y => K β x y - h x * f y) :=
    (row _ _).sub (continuous_const.mul hf)
  change moment β (fun y => K β x y - h x * f y - f x * g y) = _
  rw [moment_linear β hc hg (f x), mixed β hf hg, moment_linear β (row β x) hf]
  have h2 : (∫ y, K β x y * act β f y ∂ν) = act β h x := rfl
  rw [h2]
  dsimp only [a]
  ring

lemma center_sum (β : ℝ) (hf : Continuous f) (hn : (∫ x, f x ^ 2 ∂ν) = 1) :
    let a := moment β f
    let h := act β f
    let g := fun y => h y - a * f y
    cost β f = wilsonPartitionRect 4 4 4 3 β - 2 * moment β h +
      (∫ x, h x ^ 2 ∂ν) * a - 2 * (∫ x, h x * act β g x ∂ν) +
      2 * a * (∫ y, f y * act β g y ∂ν) + moment β g := by
  intro a h g
  have hh : Continuous h := cont β hf
  have hg : Continuous g := hh.sub (continuous_const.mul hf)
  have h1 := cont β hh
  have h2 := cont β hg
  have h3 := cont β h2
  have h4 := continuous_row_moment β
  have hw (x : Site) := center_row β hf x
  unfold cost
  simp_rw [hw]
  rw [integral_add,integral_add,integral_sub,integral_add,integral_sub]
  · rw [integral_const_mul, integral_mul_const, integral_const_mul, integral_mul_const,
      integral_const_mul, integral_mul_const, trace_moment, form_swap β hf h2, hn, one_mul]
    rfl
  all_goals apply int
  all_goals
    unfold g h at *
    fun_prop (disch := assumption)

lemma linear_right (β : ℝ) (hf : Continuous f) (hg : Continuous g) (a : ℝ) :
    (∫ x, g x * act β (fun y => act β f y - a * f y) x ∂ν) =
      (∫ x, g x * act β (act β f) x ∂ν) - a * (∫ x, g x * act β f x ∂ν) := by
  simp_rw [act_linear β (cont _ hf) hf,mul_sub,mul_left_comm (g _) a]
  rw [integral_sub,integral_const_mul]
  · exact int (hg.mul (cont _ (cont _ hf)))
  exact int (continuous_const.mul (hg.mul (cont _ hf)))

theorem identity : Identity := by
  intro β f hf hn a b c
  have hh := cont β hf
  rw [center_sum β hf hn]
  rw [linear_right β hf hh, linear_right β hf hf, moment_linear β hh hf,
    form_square β hf]
  have h : (∫ x, act β f x * act β f x ∂ν) = b := by simp only [b, sq]
  have h' : (∫ x, act β f x * act β (act β f) x ∂ν) = c := rfl
  have ha : (∫ x, f x * act β f x ∂ν) = a := rfl
  rw [h,h',ha]
  dsimp only [a,b,c]
  ring

end Results.YMSquareBound.Range.Cubic
