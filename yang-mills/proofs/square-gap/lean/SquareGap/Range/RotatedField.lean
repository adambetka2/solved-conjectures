module

public import SquareGap.Range.RadialComparison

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
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {U : X → SU2} {w : X → ℝ}

lemma class_average (b : ℝ) (a t : SU2) :
    (∫ g, Real.exp (b * SU2.normTrace (g⁻¹ * t * g * a⁻¹)) ∂su2Haar) =
      classFn b (Real.arccos (SU2.normTrace a)) (SU2.normTrace t) := by
  rw [← normTrace_inv_su2 a, ← class_integral_conj]
  apply integral_congr_ae
  filter_upwards with g
  have hh : SU2.normTrace (g⁻¹ * t * g * a⁻¹) = SU2.normTrace (g * a⁻¹ * g⁻¹ * t) := by
    rw [← SU2.normTrace_conj g (g⁻¹ * t * g * a⁻¹), SU2.normTrace_mul_comm _ t]
    congr 1
    group
  rw [hh]

lemma class_radius (hU : Continuous U) (hw : Continuous w)
    {b s c : ℝ} (hs : 0 ≤ s) (hb : s ≤ b)
    (bound : ∀ φ : ℝ, (∫ p, w p * classFn b φ (SU2.normTrace (U p)) ∂μ) ≤
      c * Sheet.single b) :
    (∫ p, w p * Real.exp (s * SU2.normTrace (U p)) ∂μ) ≤ c * Sheet.single s := by
  let V : X × SU2 → SU2 := fun p => p.2⁻¹ * U p.1 * p.2
  have hv : Continuous V := (continuous_snd.inv.mul (hU.comp continuous_fst)).mul continuous_snd
  have f : Continuous (fun p : X × SU2 => w p.1) := hw.comp continuous_fst
  have q : ∀ a : SU2, (∫ p, w p.1 * Real.exp (b * SU2.normTrace (V p * a⁻¹))
      ∂μ.prod su2Haar) ≤ c * Sheet.single b := by
    intro a
    rw [integral_prod]
    · simp only [V, integral_const_mul, class_average]
      exact bound _
    exact fin_int (f.mul (continuous_const.mul
      (SU2.continuous_normTrace.comp (hv.mul continuous_const))).rexp)
  have g := compare_radius hv f hs hb q
  rw [integral_prod] at g
  case hf => exact fin_int (f.mul (continuous_const.mul (SU2.continuous_normTrace.comp hv)).rexp)
  have e (p : X) (v : SU2) : SU2.normTrace (v⁻¹ * U p * v) = SU2.normTrace (U p) := by
    simpa only [inv_inv] using SU2.normTrace_conj v⁻¹ (U p)
  simpa only [V,e,integral_const,probReal_univ,one_smul] using g

lemma weight_radius {t : X → ℝ} (hu : ∃ U : X → SU2, Continuous U ∧
    ∀ p, t p = SU2.normTrace (U p)) (hw : Continuous w) {s b : ℝ} (hs : 0 ≤ s) (hb : s ≤ b)
    (bound : ∀ φ, (∫ p, w p * classFactor b φ (t p) ∂μ) ≤ 1) :
    (∫ p, w p * (Sheet.single b / Sheet.single s * Real.exp ((s-b) * t p)) ∂μ) ≤ 1 := by
  obtain ⟨U,hU,eq⟩ := hu
  let g (p : X) := w p * Real.exp (-(b*t p))
  have ct : Continuous t := by simp_rw [funext eq]; exact SU2.continuous_normTrace.comp hU
  have cg : Continuous g := hw.mul (continuous_const.mul ct).neg.rexp
  have l : ∀ φ, (∫ p, g p * classFn b φ (SU2.normTrace (U p)) ∂μ) ≤
      (Sheet.single b)⁻¹ * Sheet.single b := by
    intro φ
    rw [inv_mul_cancel₀ (Sheet.single_pos _).ne']
    simp only [g, ← eq, mul_assoc]
    exact bound φ
  have q := class_radius hU cg hs hb l
  have e (p : X) : w p * (Sheet.single b / Sheet.single s * Real.exp ((s-b) * t p)) =
      Sheet.single b / Sheet.single s * (g p * Real.exp (s * SU2.normTrace (U p))) := by
    simp only [g, ← eq, mul_assoc, ← Real.exp_add]
    rw [show (s-b)*t p = -(b * t p) + s * t p by ring]
    ring
  simp_rw [e, integral_const_mul]
  have z := mul_le_mul_of_nonneg_left q (div_nonneg (Sheet.single_pos b).le (Sheet.single_pos s).le)
  exact z.trans (le_of_eq (by
    have := Sheet.single_pos b
    have := Sheet.single_pos s
    field_simp))

end Results.YMSquareBound.Range.Ball
