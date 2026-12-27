module

public import SquareGap.Range.MixedWeights
public import SquareGap.Range.SmallCoupling

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {t : X → ℝ}

lemma single_diff {b : ℝ} (hb : 0 < b) :
    HasDerivAt Sheet.single (Sheet.single b * su2Mean b) b := by
  have e := (Sheet.psi_diff hb).exp
  simp_rw [← Sheet.psi_single, Real.exp_log (Sheet.single_pos _)] at e
  exact e

lemma mean_of_radius {b : ℝ} (hb : 0 < b) (ht : Continuous t)
    (bound : ∀ s ∈ Set.Icc 0 b, (∫ p, change b s (t p) ∂μ) ≤ 1) :
    su2Mean b ≤ ∫ p, t p ∂μ := by
  have bp := Sheet.single_pos b
  apply (mul_le_mul_iff_right₀ bp).mp
  refine le_of_tendsto (single_diff hb).tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hb)] with h hh
  have h0 := hh.2
  have k := bound (b+h) ⟨by linarith [hh.1], by linarith⟩
  have sp := Sheet.single_pos (b+h)
  simp only [change, integral_const_mul, add_sub_cancel_left] at k
  rw [div_mul_eq_mul_div, div_le_iff₀ sp, one_mul] at k
  have q : ∫ p, h*t p + 1 ∂μ ≤ ∫ p, Real.exp (h*t p) ∂μ :=
    integral_mono (ci ((continuous_const.mul ht).add continuous_const))
      (ci (continuous_const.mul ht).rexp) (fun _ => Real.add_one_le_exp _)
  rw [integral_add, integral_const_mul,integral_const,probReal_univ,one_smul] at q
  · rw [smul_eq_mul, ← div_eq_inv_mul, div_le_iff_of_neg h0]
    linarith only [k,mul_le_mul_of_nonneg_left q bp.le]
  · exact ci (continuous_const.mul ht)
  · exact integrable_const _

lemma mean_zero : su2Mean 0 = 0 := by
  have e := mean_bounds (le_refl (0 : ℝ))
  simp only [zero_mul] at e
  exact le_antisymm e.2 e.1

theorem plaquette_bound : PlaquetteBound := by
  intro K hK _ b hb a
  rcases hb.eq_or_lt with he|h
  · subst b
    rw [mean_zero]
    obtain ⟨v,j⟩ := a
    induction j using planeIdx_cases with
    | _ k l h =>
      have e := integral_configHaar4_plaquette_zero (by omega : 2 ≤ 2*K)
        (by omega : 2 ≤ 2*K) v h
      simp only [wilsonExpect4,wilsonWeight4,wilsonAction4,plaqTrace_plane,
        zero_mul,Real.exp_zero,mul_one,e,mul_zero,le_refl]
  rw [← integral_wilsonMeasure4]
  refine mean_of_radius h (continuous_plaqTrace a) ?_
  intro s hs
  rw [integral_wilsonMeasure4]
  simpa only [prod_singleton, change] using
    mixed_bound K hK hb {a} (fun _ => s) (fun _ _ => hs)

end Results.YMSquareBound.Range.Ball
