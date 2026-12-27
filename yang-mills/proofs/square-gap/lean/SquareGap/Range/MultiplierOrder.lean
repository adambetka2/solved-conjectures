module

public import SquareGap.Range.GaugeTurn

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
  [SecondCountableTopology X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {U : X → SU2} {w : X → ℝ}
variable {K : X × X → ℝ}

lemma Positive.multiplier (hK : Positive μ K) (ck : Continuous K) (sym : ∀ p, K p.swap = K p)
    (hU : Continuous U) {s b : ℝ} (hs : 0 ≤ s) (hb : s ≤ b) :
    Positive μ (fun p => K p * (Sheet.density b (U p.1) (U p.2) -
      Sheet.density s (U p.1) (U p.2))) := by
  intro f hf
  have g : Continuous (fun p : X × X => f p.1 * f p.2 * K p) :=
    ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul ck
  have h (r : ℝ) : Continuous (fun p : X × X => Sheet.density r (U p.1) (U p.2)) :=
    (Sheet.density_cont r).comp ((hU.comp continuous_fst).prodMk (hU.comp continuous_snd))
  simp_rw [← mul_assoc, mul_sub]
  rw [integral_sub]
  · exact sub_nonneg.mpr (hK.compare ck sym hU hf hs hb)
  · exact fin_int (g.mul (h b))
  · exact fin_int (g.mul (h s))

lemma Positive.excess (hK : Positive μ K) (ck : Continuous K) (sym : ∀ p, K p.swap = K p)
    (hU : Continuous U) {b : ℝ} (hb : 0 ≤ b) :
    Positive μ (fun p => K p * Sheet.kernel b (U p.1) (U p.2)) := by
  have h : ∀ u v, Sheet.density 0 u v = 1 := by
    simp [Sheet.density,Sheet.single,Results.YMSurfaceGap.scale]
  simpa only [Sheet.kernel,h] using hK.multiplier ck sym hU (le_refl 0) hb

theorem multiplier_bound : MultiplierBound := by
  intro a b ha hb n u c
  have h := (unit_pos (μ := (Measure.count : Measure (Fin n)))).multiplier
    continuous_const (fun _ => rfl) (continuous_of_discreteTopology (f := u))
    ha hb c continuous_of_discreteTopology
  rw [integral_prod] at h
  · simpa only [integral_count,one_mul] using h
  exact fin_int continuous_of_discreteTopology

end Results.YMSquareBound.Range.Ball
