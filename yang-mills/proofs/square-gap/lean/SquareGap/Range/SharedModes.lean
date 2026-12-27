module

public import SquareGap.Range.LinkProjection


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

open Sheet (dot)

lemma face_vector (hp : p ∈ faces) (he : e ∈ links p) (X : Site) :
    ∃ z : SU2, ∀ u, face p (Function.update X e u) = dot u z := by
  rw [links_walk] at he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  refine ⟨Results.YMPlaquetteGap.staple i (X ∘ walk p),fun u => ?_⟩
  have c : (Function.update X (walk p i) u) ∘ walk p =
      Function.update (X ∘ walk p) i u := by
    funext j
    by_cases h : j = i
    · subst j; simp
    simp [h,(walk_inj hp).ne h]
  change SU2.normTrace (Results.YMPlaquetteGap.square
    ((Function.update X (walk p i) u) ∘ walk p)) = _
  rw [c,Results.YMPlaquetteGap.square_staple]
  rfl

lemma average_product (hn : p ≠ q) (X : Site) {z w : SU2}
    (h : ∀ u, face p (Function.update X e u) = dot u z)
    (k : ∀ u, face q (Function.update X e u) = dot u w) :
    averageLink e (tilePair p q) X = dot z w / 4 := by
  simp only [averageLink,face_product hn,h,k,dot_haar]

lemma split_product (b : ℝ) (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q)
    (he : e ∈ links p) (ke : e ∈ links q) (X : Site) :
    projectLink b e (tilePair p q) X =
      su2WilsonRatio b 2 * tilePair p q X +
        (1 - su2WilsonRatio b 2) * averageLink e (tilePair p q) X := by
  obtain ⟨z,h⟩ := face_vector hp he X
  obtain ⟨w,k⟩ := face_vector hq ke X
  rw [average_product hn X h k]
  have g : face p X = dot (X e) z := by simpa using h (X e)
  have f : face q X = dot (X e) w := by simpa using k (X e)
  simp only [projectLink,face_product hn,h,k,g,f,dot_product]

lemma split_diagonal (b : ℝ) (hp : p ∈ faces) (he : e ∈ links p) (X : Site) :
    projectLink b e (tilePair p p) X = su2WilsonRatio b 2 * tilePair p p X := by
  obtain ⟨z,h⟩ := face_vector hp he X
  have g : face p X = dot (X e) z := by simpa using h (X e)
  simp only [projectLink,same_product,h,g,sub_mul]
  rw [integral_sub,dot_square,integral_const_mul,Sheet.density_integral]
  · ring
  · exact ci (((Ball.dot_fun z).pow 2).mul (Sheet.density_fixed b _))
  exact ci (continuous_const.mul (Sheet.density_fixed b _))

lemma split_single (hb : 0 ≤ b) (hp : p ∈ faces) (he : e ∈ links p) (ke : e ∉ links q)
    (X : Site) : projectLink b e (tilePair p q) X = su2Mean b * tilePair p q X := by
  have h := framed_mean (hol_frame hp he X) hb (X e)
  rw [Function.update_eq_self] at h
  change (∫ u, face p (Function.update X e u) * Sheet.density b (X e) u ∂su2Haar) =
    su2Mean b * face p X at h
  have n : p ≠ q := by rintro rfl; contradiction
  simp only [projectLink,face_product n,face_other ke,mul_right_comm _ (face q X),
    integral_mul_const,h]
  ring

lemma average_second (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q)
    (a : e ∈ links p) (b : e ∈ links q) :
    (∫ U, averageLink e (tilePair p q) U ^ 2 ∂ν) = 1/64 := by
  obtain ⟨j,hj,kj⟩ := clean hp hq hn
  have n : j ≠ e := by rintro rfl; contradiction
  have h (X : Site) :
      (∫ v, averageLink e (tilePair p q) (Function.update X j v) ^ 2 ∂su2Haar) = 1/64 := by
    obtain ⟨w,k⟩ := face_vector hq b X
    have g (v : SU2) : averageLink e (tilePair p q) (Function.update X j v) ^ 2 =
        face p (Function.update (Function.update X e w) j v) ^ 2 / 16 := by
      obtain ⟨z,l⟩ := face_vector hp a (Function.update X j v)
      have t (u : SU2) : face q (Function.update (Function.update X j v) e u) = dot u w := by
        rw [Function.update_comm n,face_other kj,k]
      rw [average_product hn _ l t,Function.update_comm n.symm,l,Sheet.dot_symm z w]
      ring
    simp_rw [g,integral_div,face_second hp hj]
    norm_num
  rw [integral_link j (F := fun U => averageLink e (tilePair p q) U ^ 2)
    ((average_cont _ (pair_cont _ _)).pow 2)]
  simp only [h,integral_const,probReal_univ,one_smul]

lemma average_cost (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q)
    (a : e ∈ links p) (b : e ∈ links q) :
    (∫ U, averageLink e (tilePair p q) U * centeredSquare U ∂ν) = 1/32 := by
  rw [((pair_shape hp hq).average a b).mixed hp hq hn,average_inner e (pair_cont _ _),
    average_second hp hq hn a b]
  norm_num

end Results.YMSquareBound.Range.Cubic
