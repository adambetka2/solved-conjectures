module

public import SquareGap.Range.FaceLinks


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

variable {p q : Vertex × Dir × Dir} {e : Edge} {b : ℝ}

lemma integral_link (e : Edge) {F : Site → ℝ} (h : Continuous F) :
    (∫ U, F U ∂ν) = ∫ U, ∫ v, F (Function.update U e v) ∂su2Haar ∂ν :=
  integral_split e ⟨_,h⟩

lemma face_integral (hp : p ∈ faces) (he : e ∈ links p) (X : Site) :
    (∫ v, face p (Function.update X e v) ∂su2Haar) = 0 :=
  ((hol_frame hp he X).haar SU2.normTrace).trans integral_su2Haar_normTrace

lemma first_link (p : Vertex × Dir × Dir) : (p.1,p.2.1) ∈ links p :=
  mem_insert_self _ _

lemma face_haar (hp : p ∈ faces) : (∫ U, face p U ∂ν) = 0 := by
  rw [integral_link (p.1,p.2.1) (face_cont p)]
  simp_rw [face_integral hp (first_link _),integral_zero]

lemma face_sq (hp : p ∈ faces) : (∫ U, face p U ^ 2 ∂ν) = 1/4 := by
  rw [integral_link (p.1,p.2.1) (F := fun U => face p U ^ 2) ((face_cont p).pow 2)]
  have l (X : Site) : (∫ v, face p (Function.update X (p.1,p.2.1) v) ^ 2 ∂su2Haar) = 1/4 :=
    ((hol_frame hp (first_link p) X).haar (fun v => SU2.normTrace v ^ 2)).trans
      Excitation.integral_su2Haar_normTrace_sq
  simp only [l,integral_const,probReal_univ,one_smul]

lemma face_pair (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q) :
    (∫ U, face p U * face q U ∂ν) = 0 := by
  obtain ⟨e,he,h⟩ := clean hp hq hn
  rw [integral_link e (show Continuous (fun U => face p U * face q U) from
    (face_cont p).mul (face_cont q))]
  simp_rw [face_other h,integral_mul_const,face_integral hp he,zero_mul,integral_zero]

lemma action_zero : (∫ U : Site, spAction U ∂ν) = 0 := by
  simp_rw [← sum_faces]
  rw [integral_finsetSum _ (fun p _ => ci (face_cont p))]
  exact sum_eq_zero fun _ hp => face_haar hp

lemma action_second : (∫ U : Site, spAction U ^ 2 ∂ν) = 48 := by
  have l (p : Vertex × Dir × Dir) (hp : p ∈ faces) :
      (∫ U, face p U * spAction U ∂ν) = 1/4 := by
    simp_rw [← sum_faces,Finset.mul_sum]
    rw [integral_finsetSum (f := fun q U => face p U * face q U) _ fun q _ => ci ((face_cont p).mul (face_cont q)),
      sum_eq_single_of_mem p hp (fun q hq h => face_pair hp hq h.symm)]
    simpa only [sq] using face_sq hp
  have a (U : Site) : spAction U ^ 2 = ∑ p ∈ faces, face p U * spAction U := by
    rw [← sum_mul,sum_faces,sq]
  simp_rw [a]
  rw [integral_finsetSum (f := fun p U => face p U * spAction U) _ fun p _ => ci ((face_cont p).mul continuous_spAction)]
  rw [sum_congr rfl l,sum_const,count_faces]
  norm_num

theorem magnetic_bound : MagneticBound := by
  intro b hb p hp
  rcases hb.eq_or_lt with h|h
  · subst b
    simp only [Ball.mean_zero,probMean,prob,partition,magnetic,zero_mul,exp_zero,
      integral_const,probReal_univ,one_smul,div_one,one_mul,face_haar hp,le_refl]
  rw [mean_marked b p hp]
  exact marked_mean h

lemma magnetic_action (hb : 0 ≤ b) :
    192 * su2Mean b ≤ probMean b (spAction (a := 4) (b := 4) (c := 4)) := by
  unfold probMean
  simp_rw [← sum_faces, Finset.mul_sum]
  rw [integral_finsetSum (f := fun p U => prob b U * face p U) _ (fun p _ => ci ((prob_cont b).mul (face_cont p)))]
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := faces) (fun p hp => magnetic_bound hb p hp))
  rw [sum_const,count_faces]
  norm_num

end Results.YMSquareBound.Range.Cubic
