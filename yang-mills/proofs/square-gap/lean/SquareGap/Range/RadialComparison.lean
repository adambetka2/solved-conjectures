module

public import SquareGap.Range.FieldTest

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

lemma fin_int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def transform (μ : Measure X) (U : X → SU2) (w : X → ℝ) (v : Vec) : ℝ :=
  ∫ p, w p * Real.exp (x v (U p)) ∂μ

lemma transform_cont (hU : Continuous U) (hw : Continuous w) :
    Continuous (transform μ U w) := by
  have hc : Continuous fun z : Vec × X => w z.2 * Real.exp (x z.1 (U z.2)) :=
    (hw.comp continuous_snd).mul (cont_x.comp (continuous_fst.prodMk (hU.comp continuous_snd))).rexp
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun v p => w p * Real.exp (x v (U p))) hc isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma sphere (hU : Continuous U) (hw : Continuous w) (v : Vec) (r : ℝ) :
    (∫ a : SU2, transform μ U w (v+axis r a) ∂su2Haar) =
      transform μ U w v * Sheet.single r := by
  have h : Continuous (fun z : SU2 × X => v + axis r z.1) :=
    continuous_const.add (cont_axis.comp (continuous_const.prodMk continuous_fst))
  have g : Continuous (fun z : SU2 × X => w z.2 * Real.exp (x (v + axis r z.1) (U z.2))) :=
    (hw.comp continuous_snd).mul (cont_x.comp (h.prodMk (hU.comp continuous_snd))).rexp
  unfold transform
  rw [integral_integral_swap (fin_int g), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  have e (a) : x (v+axis r a) (U p) = x v (U p) + r * Sheet.dot a (U p) := by
    simp only [x, qdot, Pi.add_apply, axis, Sheet.dot]
    ring
  simp_rw [e, Real.exp_add, ← mul_assoc, integral_const_mul, Sheet.raw_integral]

lemma compare (hU : Continuous U) (hw : Continuous w) {v : Vec} {R c : ℝ}
    (hv : len v ≤ R)
    (bound : ∀ a, transform μ U w (axis R a) ≤ c * Sheet.single R) :
    transform μ U w v ≤ c * z v := by
  let F : Vec → ℝ := fun y => transform μ U w y - c * z y
  have cz : Continuous z := raw_cont (f := fun _ => 1) continuous_const |>.congr
    (by intro y; simp [raw, z])
  have cf : Continuous F := (transform_cont hU hw).sub (continuous_const.mul cz)
  obtain ⟨p,hp,hmax⟩ := (compact_ball R).exists_isMaxOn
    (show {y | len y ≤ R}.Nonempty from ⟨v,hv⟩) cf.continuousOn
  rw [← sub_nonpos]
  apply (hmax (show v ∈ {y | len y ≤ R} from hv)).trans
  change len p ≤ R at hp
  rcases hp.eq_or_lt with he|hl
  · obtain ⟨a,ha⟩ := axis_exists p
    rw [he] at ha
    unfold F
    rw [← ha,z_axis]
    exact sub_nonpos.mpr (bound _)
  let r := R-len p
  have pos : 0 < r := sub_pos.mpr hl
  have f : Continuous (fun a => p + axis r a) :=
    continuous_const.add (cont_axis.comp (continuous_const.prodMk continuous_id'))
  have k : (∫ a : SU2, F (p + axis r a) ∂su2Haar) ≤
      ∫ _ : SU2, F p ∂su2Haar :=
    integral_mono (ci (cf.comp f)) (integrable_const _) fun a =>
      hmax (show len (p + axis r a) ≤ R from
        (step_len p a pos.le).trans (by unfold r; linarith))
  have sp : (∫ a : SU2, z (p + axis r a) ∂su2Haar) = z p * Sheet.single r := by
    have e := spherical (f := fun _ => 1) continuous_const p r
    simp only [raw, one_mul] at e
    exact e
  have eq : (∫ a : SU2, F (p + axis r a) ∂su2Haar) = F p * Sheet.single r := by
    unfold F
    rw [integral_sub, sphere hU hw, integral_const_mul, sp]
    · ring
    · exact ci ((transform_cont hU hw).comp f)
    · exact ci (continuous_const.mul (cz.comp f))
  rw [eq,integral_const,probReal_univ,one_smul] at k
  by_contra! h
  exact (lt_mul_of_one_lt_right h (boost pos)).not_ge k

lemma compare_radius (hU : Continuous U) (hw : Continuous w) {s b c : ℝ} (hs : 0 ≤ s)
    (hb : s ≤ b)
    (h : ∀ a : SU2, (∫ p, w p * Real.exp (b * SU2.normTrace (U p * a⁻¹)) ∂μ) ≤
      c * Sheet.single b) :
    (∫ p, w p * Real.exp (s * SU2.normTrace (U p)) ∂μ) ≤ c * Sheet.single s := by
  have hh : ∀ a, transform μ U w (axis b a) ≤ c * Sheet.single b := by
    intro a
    unfold transform
    simp_rw [x_axis]
    exact h a
  have g := compare hU hw ((axis_len hs 1).le.trans hb) hh
  rw [z_axis] at g
  simp only [transform,x_axis,inv_one,mul_one] at g
  exact g

end Results.YMSquareBound.Range.Ball
