module

public import SquareGap.Range.HaarSupport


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

lemma face_power (hp : p ∈ faces) (n : ℕ) :
    (∫ U, face p U ^ n ∂ν) = ∫ v, SU2.normTrace v ^ n ∂su2Haar := by
  rw [integral_link (p.1,p.2.1) (F := fun U => face p U ^ n) ((face_cont p).pow n)]
  have l (X : Site) :
      (∫ v, face p (Function.update X (p.1,p.2.1) v) ^ n ∂su2Haar) =
      ∫ v, SU2.normTrace v ^ n ∂su2Haar :=
    (hol_frame hp (first_link p) X).haar (fun v => SU2.normTrace v ^ n)
  simp only [l,integral_const,probReal_univ,one_smul]

lemma face_square_inner (hp : p ∈ faces) : (∫ U, face p U * centeredSquare U ∂ν) = 0 := by
  have h : Shape p p (face p) := by
    refine ⟨face_cont p,fun k _ => face_other k,?_,?_⟩ <;> intro e a b <;> contradiction
  have g (U : Site) :
      face p U * tilePair p p U = face p U ^ 3 - face p U * (1/4) := by
    rw [same_product]
    ring
  rw [h.diagonal hp]
  simp_rw [g]
  rw [integral_sub,face_power hp 3,Excitation.integral_su2Haar_normTrace_cube,integral_mul_const,face_haar hp]
  · ring
  · exact ci ((face_cont p).pow 3)
  exact ci ((face_cont p).mul continuous_const)

lemma square_inner : (∫ U : Site, spAction U * centeredSquare U ∂ν) = 0 := by
  simp_rw [← sum_faces,sum_mul]
  rw [integral_finsetSum (f := fun p U => face p U * centeredSquare U) _
    fun p _ => ci ((face_cont _).mul square_cont)]
  exact sum_eq_zero fun p hp => face_square_inner hp

lemma square_zero : (∫ U, centeredSquare U ∂ν) = 0 := by
  unfold centeredSquare
  rw [integral_sub,action_second,integral_const,probReal_univ,one_smul,sub_self]
  · exact ci (continuous_spAction.pow 2)
  exact integrable_const _

lemma same_norm (hp : p ∈ faces) :
    (∫ U, tilePair p p U * centeredSquare U ∂ν) = 1/16 := by
  have g (U : Site) : tilePair p p U * tilePair p p U =
      (face p U ^ 4 - 1/2 * face p U ^ 2) + 1/16 := by
    rw [same_product]
    ring
  rw [(pair_shape hp hp).diagonal hp]
  simp_rw [g]
  rw [integral_add,integral_sub,integral_const_mul,face_sq hp,face_power hp 4,
    Excitation.integral_su2Haar_normTrace_pow_four,integral_const,probReal_univ,one_smul]
  · norm_num
  · exact ci ((face_cont p).pow 4)
  · exact ci (continuous_const.mul ((face_cont p).pow 2))
  · exact ci (((face_cont p).pow 4).sub (continuous_const.mul ((face_cont p).pow 2)))
  exact integrable_const _

lemma mixed_norm (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q) :
    (∫ U, tilePair p q U * centeredSquare U ∂ν) = 1/8 := by
  obtain ⟨e,he,h⟩ := clean hp hq hn
  have g (U : Site) : tilePair p q U * tilePair p q U = face p U ^ 2 * face q U ^ 2 := by
    rw [face_product hn]
    ring
  rw [(pair_shape hp hq).mixed hp hq hn]
  simp_rw [g]
  rw [integral_link e (F := fun U => face p U ^ 2 * face q U ^ 2)
    (((face_cont p).pow 2).mul ((face_cont q).pow 2))]
  simp_rw [face_other h,integral_mul_const,face_second hp he,integral_const_mul,face_sq hq]
  norm_num

lemma square_second : (∫ U, centeredSquare U * centeredSquare U ∂ν) = 4596 := by
  have e : allPairs tilePair = centeredSquare := funext pair_sum
  have h := sum_product_pairs (f := tilePair) (fun _ _ _ _ => pair_cont _ _)
    (1/16) (1/8) (1/8) (fun _ hp => same_norm hp)
    (fun p hp q hq hn _ => mixed_norm hp hq hn) (fun p hp q hq hn _ => mixed_norm hp hq hn)
  rw [e] at h
  norm_num at h
  exact h

theorem action_moments : ActionMoments := by
  have g (U : Site) : spAction U ^ 3 =
      spAction U * centeredSquare U + 48 * spAction U := by unfold centeredSquare; ring
  have h (U : Site) : spAction U ^ 4 = centeredSquare U * centeredSquare U +
      (96 * centeredSquare U + 2304) := by unfold centeredSquare; ring
  constructor
  · simp_rw [g]
    rw [integral_add,integral_const_mul,action_zero,square_inner]
    · ring
    · exact ci (continuous_spAction.mul square_cont)
    exact ci (continuous_const.mul continuous_spAction)
  simp_rw [h]
  rw [integral_add,integral_add,integral_const_mul,square_zero,square_second,
      integral_const,probReal_univ,one_smul]
  · norm_num
  · exact ci (continuous_const.mul square_cont)
  · exact integrable_const _
  · exact ci (square_cont.mul square_cont)
  exact ci ((continuous_const.mul square_cont).add continuous_const)

end Results.YMSquareBound.Range.Cubic
