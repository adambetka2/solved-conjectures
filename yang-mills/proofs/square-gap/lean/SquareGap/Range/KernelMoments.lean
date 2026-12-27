module

public import SquareGap.Range.CubicTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
abbrev Space := LatticeL2 4 4 4
abbrev T (β : ℝ) := wilsonTransferCLM 4 4 4 β
abbrev top (β : ℝ) := wilsonTopEig 4 4 4 β

variable {f g : Site → ℝ} {β : ℝ}

lemma int {h : Site → ℝ} (hh : Continuous h) : Integrable h ν :=
  hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)

lemma row_cont {X : Type} [TopologicalSpace X] {k : X → X → ℝ}
    (h : Continuous fun p : X × X => k p.1 p.2) (x : X) : Continuous (k x) :=
  h.comp (continuous_const.prodMk continuous_id')

lemma diag_cont {X : Type} [TopologicalSpace X] {k : X → X → ℝ}
    (h : Continuous fun p : X × X => k p.1 p.2) : Continuous fun x => k x x :=
  h.comp (continuous_id'.prodMk continuous_id')

lemma row (β : ℝ) (x : Site) : Continuous (K β x) :=
  row_cont (k := K β) (continuous_wilsonKernel 4 4 4 β) x

lemma act_eq (β : ℝ) (hf : Continuous f) :
    kernelApply (μ := ν) (K β) (continuous_wilsonKernel _ _ _ β) (toLpCont f hf) =
      act β f :=
  funext (kernelApply_toLpCont _ _ _ _)

lemma cont (β : ℝ) (hf : Continuous f) : Continuous (act β f) := by
  rw [← act_eq β hf]
  exact continuous_kernelApply _ _ _

lemma form_eq (β : ℝ) (hf : Continuous f) (hg : Continuous g) :
    ⟪toLpCont (μ := ν) f hf, T β (toLpCont g hg)⟫ = ∫ x, f x * act β g x ∂ν := by
  rw [T, wilsonTransferCLM, kernelCLM_apply, inner_toLpCont_toLpCont]
  exact integral_congr_ae (Eventually.of_forall fun x => by rw [act_eq β hg])

lemma form_swap (β : ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * act β g x ∂ν) = ∫ x, act β f x * g x ∂ν := by
  rw [← form_eq β hf hg, ← wilsonTransferCLM_symm, real_inner_comm, form_eq β hg hf]
  simp_rw [mul_comm (g _)]

lemma act_linear (β : ℝ) (hf : Continuous f) (hg : Continuous g) (a : ℝ) (x : Site) :
    act β (fun y => f y - a * g y) x = act β f x - a * act β g x := by
  unfold act
  simp_rw [mul_sub, mul_left_comm (K _ _ _) a]
  rw [integral_sub, integral_const_mul]
  · exact int ((row β x).mul hf)
  exact int (continuous_const.mul ((row β x).mul hg))

lemma moment_linear (β : ℝ) (hf : Continuous f) (hg : Continuous g) (a : ℝ) :
    moment β (fun y => f y - a * g y) =
      moment β f - 2*a*(∫ x, f x * act β g x ∂ν) + a^2 * moment β g := by
  have hh (x : Site) :
      (f x - a * g x) * act β (fun y => f y - a * g y) x =
      f x * act β f x - a * (f x * act β g x) - a * (g x * act β f x) +
        a^2 * (g x * act β g x) := by rw [act_linear β hf hg]; ring
  have h := cont β hf
  have k := cont β hg
  unfold moment
  simp_rw [hh]
  rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, form_swap β hg hf]
  · simp_rw [mul_comm (act β g _)]
    ring
  · exact int (hf.mul h)
  · exact int (continuous_const.mul (hf.mul k))
  · exact int ((hf.mul h).sub (continuous_const.mul (hf.mul k)))
  · exact int (continuous_const.mul (hg.mul h))
  · exact int (((hf.mul h).sub (continuous_const.mul (hf.mul k))).sub
      (continuous_const.mul (hg.mul h)))
  exact int (continuous_const.mul (hg.mul k))

lemma trace_row (β : ℝ) (x : Site) :
    moment β (K β x) = wilsonKernelPow 4 4 4 β 2 x x := by
  rw [moment, wilsonKernelPow]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [wilsonKernelPow, wilsonKernel_symm 4 4 4 β y x, mul_comm, act]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [wilsonKernelPow, wilsonKernel_symm 4 4 4 β z y, mul_comm]

lemma continuous_row_moment (β : ℝ) : Continuous fun x => moment β (K β x) := by
  simp_rw [trace_row]
  exact diag_cont (k := wilsonKernelPow 4 4 4 β 2) (continuous_wilsonKernelPow 4 4 4 β 2)

lemma trace_moment (β : ℝ) :
    (∫ x, moment β (K β x) ∂ν) = wilsonPartitionRect 4 4 4 3 β := by
  rw [wilsonPartitionRect_eq_kernel_trace]
  simp_rw [trace_row]

end Results.YMSquareBound.Range.Cubic
