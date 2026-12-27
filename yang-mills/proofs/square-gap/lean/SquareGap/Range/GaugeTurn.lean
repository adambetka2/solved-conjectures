module

public import SquareGap.Range.DoubledForm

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

def rel (U : X → SU2) (p : X × X) := U p.1 * (U p.2)⁻¹

omit [CompactSpace X] [MeasurableSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
lemma rel_cont (hU : Continuous U) : Continuous (rel U) :=
  (hU.comp continuous_fst).mul (hU.comp continuous_snd).inv

lemma Positive.turn (hK : Positive μ K) (ck : Continuous K) (sym : ∀ p, K p.swap = K p)
    (hU : Continuous U) (hw : Continuous w) {b : ℝ} (hb : 0 ≤ b) (a : SU2) :
    (∫ p, w p.1 * w p.2 * K p * Real.exp (b * SU2.normTrace (rel U p * a⁻¹)) ∂μ.prod μ) ≤
     ∫ p, w p.1 * w p.2 * K p * Real.exp (b * SU2.normTrace (rel U p)) ∂μ.prod μ := by
  let rot := fun i : Bool => if i then a else 1
  let sgn := fun i : Bool => if i then (-1 : ℝ) else 1
  let V (y : X × Bool) := rot y.2 * U y.1
  let f (y : X × Bool) := sgn y.2 * w y.1
  have cv : Continuous V := ((continuous_of_discreteTopology (f := rot)).comp
    continuous_snd).mul (hU.comp continuous_fst)
  have cf : Continuous f := ((continuous_of_discreteTopology (f := sgn)).comp
    continuous_snd).mul (hw.comp continuous_fst)
  let F (p : (X × Bool) × (X × Bool)) :=
    f p.1 * f p.2 * (lift K p * Real.exp (b * pair V p))
  have cF : Continuous F := ((cf.comp continuous_fst).mul (cf.comp continuous_snd)).mul
    ((lift_cont ck).mul (continuous_const.mul (pair_cont cv)).rexp)
  have h : 0 ≤ ∫ p, F p ∂(twice μ).prod (twice μ) :=
    ((hK.lifted ck).exp_pair (lift_cont ck) cv hb) _ cf
  let A (p : X × X) := w p.1 * w p.2 * K p * Real.exp (b * SU2.normTrace (rel U p))
  let B (p : X × X) := w p.1 * w p.2 * K p * Real.exp (b * SU2.normTrace (rel U p * a⁻¹))
  have cw := ((hw.comp (@continuous_fst X X _ _)).mul (hw.comp continuous_snd)).mul ck
  have ca : Continuous A := cw.mul (continuous_const.mul
    (SU2.continuous_normTrace.comp (rel_cont hU))).rexp
  have cb : Continuous B := cw.mul (continuous_const.mul
    (SU2.continuous_normTrace.comp ((rel_cont hU).mul continuous_const))).rexp
  have e (p : X × X) :
      (pieces F false false p + pieces F false true p) +
      (pieces F true false p + pieces F true true p) = (A p - B p) + (A p - B p.swap) := by
    rw [show B p.swap = w p.2 * w p.1 * K p *
        Real.exp (b * SU2.normTrace (U p.2 * (U p.1)⁻¹ * a⁻¹)) by
      unfold B; rw [sym]; rfl]
    have d : Sheet.dot (a * U p.1) (U p.2) =
        SU2.normTrace (U p.2 * (U p.1)⁻¹ * a⁻¹) := by
      rw [Sheet.dot_symm,Sheet.dot_trace,mul_inv_rev, mul_assoc]
    simp only [pieces,F,side,pair,lift,f,V,sgn,rot,Bool.false_eq_true,↓reduceIte,
      one_mul,Sheet.dot_left,d]
    simp only [A,B,rel,Sheet.dot_trace,mul_inv_rev,mul_assoc]
    ring
  rw [twice_integral cF] at h
  simp_rw [e] at h
  have ci1 : Integrable A (μ.prod μ) := fin_int ca
  have ci2 : Integrable B (μ.prod μ) := fin_int cb
  have ci3 : Integrable (fun p => B (Prod.swap p)) (μ.prod μ) := fin_int (cb.comp continuous_swap)
  rw [integral_add, integral_sub ci1 ci2, integral_sub ci1 ci3, integral_prod_swap B] at h
  · change (∫ p, B p ∂μ.prod μ) ≤ ∫ p, A p ∂μ.prod μ
    linarith
  · exact ci1.sub ci2
  · exact ci1.sub ci3

lemma Positive.compare (hK : Positive μ K) (ck : Continuous K) (sym : ∀ p, K p.swap = K p)
    (hU : Continuous U) (hw : Continuous w) {s b : ℝ} (hs : 0 ≤ s) (hb : s ≤ b) :
    (∫ p, w p.1 * w p.2 * K p * Sheet.density s (U p.1) (U p.2) ∂μ.prod μ) ≤
     ∫ p, w p.1 * w p.2 * K p * Sheet.density b (U p.1) (U p.2) ∂μ.prod μ := by
  let W := fun p : X × X => w p.1 * w p.2 * K p
  have cw : Continuous W := ((hw.comp continuous_fst).mul (hw.comp continuous_snd)).mul ck
  let A (t : ℝ) := ∫ p, W p * Real.exp (t * SU2.normTrace (rel U p)) ∂μ.prod μ
  have e (r : ℝ) :
      (∫ p, w p.1 * w p.2 * K p * Sheet.density r (U p.1) (U p.2) ∂μ.prod μ) =
        A r / Sheet.single r := by
    simp only [Sheet.density,Sheet.dot_symm (U (Prod.snd _)),Sheet.dot_trace,← mul_div_assoc,
      integral_div,A,W,rel]
  rw [e,e,div_le_iff₀ (Sheet.single_pos _)]
  refine compare_radius (μ := μ.prod μ) (rel_cont hU) cw hs hb ?_
  intro a
  rw [div_mul_cancel₀ _ (Sheet.single_pos _).ne']
  exact hK.turn ck sym hU hw (hs.trans hb) a

end Results.YMSquareBound.Range.Ball
