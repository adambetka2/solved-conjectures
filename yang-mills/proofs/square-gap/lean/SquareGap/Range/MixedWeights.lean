module

public import SquareGap.Range.RotatedField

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

def change (b s t : ℝ) : ℝ :=
  Sheet.single b / Sheet.single s * Real.exp ((s-b)*t)

lemma mixed {I : Type} {A : Finset I} {t : I → X → ℝ} {r : I → ℝ} {b : ℝ}
    (hu : ∀ i, ∃ U : X → SU2, Continuous U ∧ ∀ p, t i p = SU2.normTrace (U p))
    (hr : ∀ i ∈ A, r i ∈ Set.Icc 0 b) (hw : Continuous w)
    (bound : ∀ φ : I → ℝ, (∫ p, w p * ∏ i ∈ A, classFactor b (φ i) (t i p) ∂μ) ≤ 1) :
    (∫ p, w p * ∏ i ∈ A, change b (r i) (t i p) ∂μ) ≤ 1 := by
  classical
  have ct (i) : Continuous (t i) := by
    obtain ⟨V,hV,e⟩ := hu i
    rw [funext e]
    exact SU2.continuous_normTrace.comp hV
  induction A using Finset.induction_on generalizing w with
  | empty => simpa only [prod_empty] using bound (fun _ => 0)
  | insert j A hn ih =>
    have cj : Continuous (fun p => w p * change b (r j) (t j p)) :=
      hw.mul (continuous_const.mul (continuous_const.mul (ct j)).rexp)
    simp_rw [prod_insert hn, ← mul_assoc]
    refine ih (fun i hi => hr i (mem_insert_of_mem hi)) cj ?_
    intro φ
    have q : Continuous (fun p => w p * ∏ i ∈ A, classFactor b (φ i) (t i p)) :=
      hw.mul (continuous_finsetProd _ fun i _ =>
        (continuous_classFactor _ _).comp (ct i))
    simp_rw [mul_right_comm (w _) (change _ _ _)]
    refine weight_radius (hu j) q (hr j (mem_insert_self _ _)).1 (hr j (mem_insert_self _ _)).2 ?_
    intro s
    refine le_trans (le_of_eq ?_) (bound (Function.update φ j s))
    apply integral_congr_ae
    filter_upwards with p
    rw [prod_insert hn, Function.update_self, ← mul_assoc, mul_right_comm (w _)]
    congr 1
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (show i ≠ j from fun e => hn (e ▸ hi))]

lemma represents {L T : ℕ} [NeZero L] [NeZero T] (i : ScaleAnomaly.Plaq4 L T) :
    ∃ U : Config4 L T → SU2, Continuous U ∧ ∀ p, plaqTrace i p = SU2.normTrace (U p) := by
  obtain ⟨v,j⟩ := i
  induction j using planeIdx_cases with
  | _ k l h => exact ⟨_,continuous_plaquetteHol4 v k l,plaqTrace_plane v h⟩

theorem mixed_bound : MixedBound := by
  intro K hK _ b hb A r hr
  rw [← integral_wilsonMeasure4]
  have h := mixed (μ := wilsonMeasure4 (2*K) (2*K) b) (w := fun _ => 1)
    represents hr continuous_const (fun φ => by
      simp only [one_mul, integral_wilsonMeasure4]
      exact wilson4D_class_moment K hK hb A φ)
  simpa only [change,one_mul] using h

end Results.YMSquareBound.Range.Ball
