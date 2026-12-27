module

public import SquareGap.Range.ElectricKernel


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
def law (b : ℝ) : Measure Site := ν.withDensity (fun U => ENNReal.ofReal (prob b U))

instance prob_measure (b : ℝ) : IsProbabilityMeasure (law b) := by
  refine ⟨?_⟩
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (ci (prob_cont _)) (ae_of_all _ fun U => (prob_pos _ U).le),
    prob_one, ENNReal.ofReal_one]

lemma prob_integral (b : ℝ) (f : Site → ℝ) :
    (∫ U, f U ∂law b) = probMean b f := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (prob_cont b).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (prob_pos _ _).le,smul_eq_mul,probMean]

lemma prob_change (b : ℝ) (f : Site → ℝ) :
    probMean b f ≤ 1 ↔ (∫ U, magnetic b U * f U ∂ν) ≤ partition b := by
  simp only [probMean,prob,div_mul_eq_mul_div,integral_div]
  rw [div_le_iff₀ (partition_pos _),one_mul]

lemma face_cont (p : Vertex × Dir × Dir) : Continuous (face p) :=
  SU2.continuous_normTrace.comp (continuous_spPlaqHol _ _ _)

lemma face_gauge (p : Vertex × Dir × Dir) (U : Site) (g : GaugeRect 4 4 4) :
    face p (gaugeAct g U) = face p U := by
  rw [face,face,spPlaqHol_gaugeAct,SU2.normTrace_conj]

lemma face_rev (v : Vertex) (j k : Dir) (U : Site) :
    face (v,j,k) U = face (v,k,j) U := by
  simp only [face, spPlaqHol]
  rw [← SU2.normTrace_inv]
  congr 1
  group

lemma pairs_eq : spPlaqPairs = {(0,1),(0,2),(1,2)} := by decide +kernel

lemma face_mem (p : Vertex × Dir × Dir) : p ∈ faces ↔ p.2.1 < p.2.2 := by
  simp [faces,spPlaqPairs]

lemma count_faces : faces.card = 192 := by
  simp [faces,card_product,Vertex,VertexRect,Fintype.card_prod,pairs_eq]

lemma sum_faces (X : Site) : (∑ p ∈ faces, face p X) = spAction X := by
  rw [faces,sum_product]
  rfl

def siteSum (U : Site) (v : Vertex) :=
  face (v,0,1) U + face (v,0,2) U + face (v,1,2) U

lemma sp_sum (U : Site) : spAction U = ∑ v, siteSum U v := by
  rw [spAction,pairs_eq]
  refine sum_congr rfl fun v _ => ?_
  simp [siteSum,face,add_assoc]

end Results.YMSquareBound.Range.Cubic
