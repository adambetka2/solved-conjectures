module

public import SquareGap.Range.SharedLink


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
set_option maxRecDepth 8192

variable {p q r s : Tile} {e : Edge} {b : ℝ}
variable {F G : Site → ℝ}

def tilePair (p q : Tile) (X : Site) := face p X * face q X - if p = q then 1 / 4 else 0

def averageLink (e : Edge) (F : Site → ℝ) (X : Site) :=
  ∫ u, F (Function.update X e u) ∂su2Haar

def Fixed (e : Edge) (F : Site → ℝ) : Prop :=
  ∀ X u, F (Function.update X e u) = F X

def Vanishes (e : Edge) (F : Site → ℝ) : Prop := ∀ X, averageLink e F X = 0

lemma upd_cont (X : Site) (e : Edge) :
    Continuous (fun u : SU2 => Function.update X e u) :=
  (continuous_update (A := fun _ : Edge => SU2) e).comp ((continuous_const (y := X)).prodMk continuous_id)

lemma average_cont (e : Edge) (h : Continuous F) : Continuous (averageLink e F) :=
  cp (h.comp (continuous_update e))

lemma integral_vanishes (hf : Continuous F) (hg : Continuous G)
    (h : Fixed e F) (k : Vanishes e G) : (∫ U, F U * G U ∂ν) = 0 := by
  rw [integral_link e (F := fun U => F U * G U) (hf.mul hg)]
  unfold Fixed at h
  unfold Vanishes averageLink at k
  simp_rw [h,integral_const_mul,k,mul_zero,integral_zero]

lemma face_product (h : p ≠ q) (X : Site) : tilePair p q X = face p X * face q X := by
  simp [tilePair,h]

lemma same_product (p : Tile) (X : Site) : tilePair p p X = face p X ^ 2 - 1/4 := by
  simp [tilePair,sq]

lemma swap_product (p q : Tile) : tilePair p q = tilePair q p := by
  funext X
  simp [tilePair,mul_comm,eq_comm]

lemma pair_cont (p q : Tile) : Continuous (tilePair p q) :=
  ((face_cont p).mul (face_cont q)).sub continuous_const

lemma pair_gauge (p q : Tile) (g : GaugeRect 4 4 4) (X : Site) :
    tilePair p q (gaugeAct g X) = tilePair p q X := by simp only [tilePair,face_gauge]

lemma fixed_pair (hp : e ∉ links p) (hq : e ∉ links q) : Fixed e (tilePair p q) := by
  intro X u
  simp only [tilePair,face_other hp,face_other hq]

lemma face_second (hp : p ∈ faces) (he : e ∈ links p) (X : Site) :
    (∫ v, face p (Function.update X e v)^2 ∂su2Haar) = 1/4 :=
  ((hol_frame hp he X).haar (fun v => SU2.normTrace v ^ 2)).trans
    Excitation.integral_su2Haar_normTrace_sq

lemma single_vanishes (hp : p ∈ faces) (he : e ∈ links p) (hq : e ∉ links q) :
    Vanishes e (tilePair p q) := by
  intro X
  have n : p ≠ q := by rintro rfl; contradiction
  unfold averageLink
  simp_rw [face_product n,face_other hq,integral_mul_const,face_integral hp he,zero_mul]

lemma double_vanishes (hp : p ∈ faces) (he : e ∈ links p) :
    Vanishes e (tilePair p p) := by
  intro X
  unfold averageLink
  simp_rw [same_product]
  rw [integral_sub,
    integral_const,probReal_univ,one_smul,face_second hp he,sub_self]
  · exact ci (((face_cont p).comp (upd_cont X e)).pow 2)
  exact integrable_const _

lemma pair_sum (X : Site) : (∑ p ∈ faces, ∑ q ∈ faces, tilePair p q X) = centeredSquare X := by
  simp only [tilePair,sum_sub_distrib,← Finset.mul_sum,sum_ite_eq,← sum_mul]
  rw [sum_faces, sum_congr (s₁ := faces) (g := fun _ => (1:ℝ)/4) rfl
    (fun p hp => ite_eq_left hp),sum_const,count_faces]
  norm_num [centeredSquare,sq]

structure Shape (p q : Tile) (F : Site → ℝ) : Prop where
  cont : Continuous F
  outside : ∀ {e}, e ∉ links p → e ∉ links q → Fixed e F
  left : ∀ {e}, e ∈ links p → e ∉ links q → Vanishes e F
  right : ∀ {e}, e ∉ links p → e ∈ links q → Vanishes e F

lemma pair_shape (hp : p ∈ faces) (hq : q ∈ faces) : Shape p q (tilePair p q) := by
  refine ⟨pair_cont _ _,fun h k => fixed_pair h k, fun h k => single_vanishes hp h k,?_⟩
  intro e h k
  rw [swap_product]
  exact single_vanishes hq k h

end Results.YMSquareBound.Range.Cubic
