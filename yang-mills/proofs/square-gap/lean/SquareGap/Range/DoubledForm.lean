module

public import SquareGap.Range.PositiveKernel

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

def side (j : Bool) (x : X) := (x,j)

def twice (μ : Measure X) : Measure (X × Bool) :=
  μ.map (side false) + μ.map (side true)

instance twice_finite : IsFiniteMeasure (twice μ) := by
  unfold twice
  infer_instance

def pieces (F : (X × Bool) × (X × Bool) → ℝ) (i j : Bool) (p : X × X) :=
  F (side i p.1, side j p.2)

omit [CompactSpace X] [MeasurableSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
lemma piece_cont {F : (X × Bool) × (X × Bool) → ℝ} (h : Continuous F)
    (i j : Bool) : Continuous (pieces F i j) :=
  h.comp ((continuous_fst.prodMk continuous_const).prodMk (continuous_snd.prodMk continuous_const))

omit [CompactSpace X] in
lemma piece_int {F : (X × Bool) × (X × Bool) → ℝ} (h : Continuous F) (i j : Bool) :
    (∫ p, F p ∂(μ.map (side i)).prod (μ.map (side j))) =
      ∫ p, pieces F i j p ∂μ.prod μ := by
  have m (k) : Measurable (side (X := X) k) := measurable_id.prodMk measurable_const
  rw [Measure.map_prod_map μ μ (m _) (m _),
    integral_map ((m _).prodMap (m _)).aemeasurable h.aestronglyMeasurable]
  rfl

lemma twice_integral {F : (X × Bool) × (X × Bool) → ℝ} (h : Continuous F) :
    (∫ p, F p ∂(twice μ).prod (twice μ)) =
      ∫ p, (pieces F false false p + pieces F false true p) +
        (pieces F true false p + pieces F true true p) ∂μ.prod μ := by
  let c := piece_cont h
  unfold twice
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
    integral_add_measure (fin_int h) (fin_int h), integral_add_measure (fin_int h) (fin_int h),
    integral_add_measure (fin_int h) (fin_int h),piece_int h,piece_int h,piece_int h,piece_int h,
    integral_add,integral_add,integral_add]
  · exact fin_int (c _ _)
  · exact fin_int (c _ _)
  · exact fin_int (c _ _)
  · exact fin_int (c _ _)
  · exact fin_int ((c _ _).add (c _ _))
  · exact fin_int ((c _ _).add (c _ _))

def lift (K : X × X → ℝ) (p : (X × Bool) × (X × Bool)) := K (p.1.1,p.2.1)

omit [CompactSpace X] [MeasurableSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
lemma lift_cont (ck : Continuous K) : Continuous (lift K) :=
  ck.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))

lemma Positive.lifted (hK : Positive μ K) (ck : Continuous K) :
    Positive (twice μ) (lift K) := by
  intro f hf
  have hf' (i : Bool) : Continuous (fun x => f (side i x)) :=
    hf.comp (Continuous.prodMk_left i)
  have h := hK (fun x => f (side false x) + f (side true x)) ((hf' _).add (hf' _))
  rw [twice_integral]
  · apply h.trans
    refine le_of_eq (integral_congr_ae (ae_of_all _ ?_))
    intro p
    simp only [pieces,lift,side]
    ring
  exact ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul (lift_cont ck)

end Results.YMSquareBound.Range.Ball
