module

public import Conway99.BasisWeights
public import Conway99.ForestTransfer
public import Conway99.TransferSupport

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {W : Matrix V V ℤ} {x y z u v : V}

open TriangleForest

variable {c : Corners G} {U : Finset (Face G)}

open Filter Topology

def Corners.differenceBlock (c : Corners G) (U : Finset (Face G)) : Matrix V (U × Fin 2) ℚ :=
  Matrix.of fun i p => ↑(c.directions p.1.val i p.2)

lemma direction_slot (c : Corners G) (U : Finset (Face G)) (i : U) :
    c.differenceBlock U * planeSlot i = (c.directions i.val).map (Int.castRingHom ℚ) := by
  ext x j
  rw [mul_planeSlot]
  rfl

lemma outside_skew (c : Corners G) (U s : Finset (Face G)) :
    ((c.outsideSpin U s).map (Int.castRingHom ℚ))ᵀ =
      -((c.outsideSpin U s).map (Int.castRingHom ℚ)) := by
  rw [Corners.outsideSpin, ← RingHom.mapMatrix_apply, map_sum, transpose_sum,
    ← sum_neg_distrib]
  refine sum_congr rfl fun L _ => ?_
  have e : (Int.castRingHom ℚ).mapMatrix (c.form L) =
      planeForm ((c.directions L).map (Int.castRingHom ℚ)) := by
    rw [RingHom.mapMatrix_apply, Corners.form, pencil, Matrix.map_mul, Matrix.map_mul,
      quarter_cast, Matrix.transpose_map, planeForm]
  split_ifs <;> simp only [map_zero, map_neg, transpose_zero, neg_zero, transpose_neg, e,
    planeForm_transpose]

theorem dual_difference_frame (h : G.IsSRGWith 99 14 1 2) (b : IsRationalTriangleBasis c U) :
    ∃ Q : Matrix V (U × Fin 2) ℚ, Qᵀ * c.differenceBlock U = 1 ∧
      LinearMap.range Q.mulVecLin = eigenspaceE G := by
  let D := c.differenceBlock U
  let B := projE G * D
  have bc : B.col = c.rationalProjectedCols U := rfl
  have br : LinearMap.range B.mulVecLin = eigenspaceE G := by
    rw [range_mulVecLin, bc]
    exact b.2.2
  have bi : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr (by rw [bc]; exact b.2.1)
  have gram : Bᵀ * B = Dᵀ * B := by
    unfold B
    rw [transpose_mul, projE_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (projE G),
      projE_mul_self h]
  have u : IsUnit (Dᵀ * B).det := by
    rw [← gram, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Bᵀ * B).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr bi
  refine ⟨B * (Dᵀ * B)⁻¹, ?_, ?_⟩
  · have eq : Dᵀ * (B * (Dᵀ * B)⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u]
    simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg transpose eq
  · have sur : Function.Surjective ((Dᵀ * B)⁻¹).mulVecLin := by
      intro v
      exact ⟨(Dᵀ * B) *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ u, one_mulVec]⟩
    rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr sur), br]

lemma orthogonal_in_D {ι : Type*} [Fintype ι] (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V ι ℚ} (hq : LinearMap.range Q.mulVecLin = eigenspaceE G)
    {y : V → ℚ} (hy : Qᵀ *ᵥ y = 0) : y ∈ eigenspaceD G := by
  have z : (liftThree G).map (Int.castRingHom ℚ) *ᵥ y = 0 := by
    funext i
    exact orthogonal_range Q hy (by rw [hq]; exact lift_row h i)
  rw [lift_projector, smul_mulVec] at z
  rw [← ker_projE_eq_eigenspaceD h, LinearMap.mem_ker, mulVecLin_apply]
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

lemma normalized_range {ι : Type*} [Fintype ι] {Q : Matrix V ι ℚ}
    {X D : Matrix V ι ℚ} {M : Matrix V V ℚ}
    (h : G.IsSRGWith 99 14 1 2) (hq : LinearMap.range Q.mulVecLin = eigenspaceE G)
    (he : Qᵀ * M * X = Qᵀ * D) :
    LinearMap.range (M * X - D).mulVecLin ≤ eigenspaceD G := by
  rintro _ ⟨v, rfl⟩
  apply orthogonal_in_D h hq
  rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc,
    he, sub_self, zero_mulVec]

variable (e : Fin 27 ≃ ↥U) (f : Fin 45 ≃ (c.selection e).edgeGraph.ConnectedComponent)

lemma component_weighted (s : Finset (Face G)) (t : ℚ)
    (X : Matrix V (U × Fin 2) ℚ) :
    let Z := ((c.selection e).componentMatrix f)ᵀ
    let D := c.differenceBlock U
    let R := (c.outsideSpin U s).map (Int.castRingHom ℚ)
    Z * (weightedForm D R t * X - D) = t • (Z * R * X) := by
  let Z := ((c.selection e).componentMatrix f)ᵀ
  let D := c.differenceBlock U
  have a : Z * D = 0 := by
    apply planeSlot_ext
    intro i
    rw [Matrix.mul_assoc, direction_slot, component_direction e f i.property, Matrix.zero_mul]
  have z : Z * frameForm D = 0 := by
    rw [frameForm, Matrix.mul_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [planeForm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      a, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  dsimp only [weightedForm]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, a, z,
    zero_add, sub_zero, Matrix.smul_mul]

lemma weighted_range (s : Finset (Face G)) {t : ℚ} (ht : t ≠ 0)
    {X : Matrix V (U × Fin 2) ℚ} (hx : LinearMap.range X.mulVecLin = eigenspaceE G) :
    let Z := ((c.selection e).componentMatrix f)ᵀ
    let D := c.differenceBlock U
    let R := (c.outsideSpin U s).map (Int.castRingHom ℚ)
    Submodule.map Z.mulVecLin (LinearMap.range (weightedForm D R t * X - D).mulVecLin) =
      LinearMap.range (componentFlow e f s) := by
  let H := ((c.selection e).componentMatrix f)ᵀ * (c.outsideSpin U s).map (Int.castRingHom ℚ)
  have a : (t • (H * X)).mulVecLin = t • (H * X).mulVecLin := by
    apply LinearMap.ext
    intro v
    exact Matrix.smul_mulVec t (H * X) v
  dsimp only
  rw [← LinearMap.range_comp, ← mulVecLin_mul, component_weighted e f s,
    a, LinearMap.range_smul _ _ ht, mulVecLin_mul, LinearMap.range_comp, hx,
    componentFlow, LinearMap.range_domRestrict]

lemma component_map_injective (h : G.IsSRGWith 99 14 1 2)
    (b : IsBinaryTriangleBasis c U) {I J : Submodule ℚ (V → ℚ)}
    (hi : I ≤ eigenspaceD G) (hj : J ≤ eigenspaceD G)
    (eq : Submodule.map ((c.selection e).componentMatrix f)ᵀ.mulVecLin I =
      Submodule.map ((c.selection e).componentMatrix f)ᵀ.mulVecLin J) :
    I = J := by
  let Z := ((c.selection e).componentMatrix f)ᵀ.mulVecLin
  have a {P R : Submodule ℚ (V → ℚ)} (hp : P ≤ eigenspaceD G)
      (hr : R ≤ eigenspaceD G) (he : Submodule.map Z P = Submodule.map Z R) : P ≤ R := by
    intro v hv
    have m : Z v ∈ Submodule.map Z R := he ▸ Submodule.mem_map_of_mem hv
    obtain ⟨w, hw, hwv⟩ := m
    have z : w - v = 0 := component_faithful e f h b
      ((eigenspaceD G).sub_mem (hr hw) (hp hv)) (by rw [map_sub, hwv, sub_self])
    exact sub_eq_zero.mp z ▸ hw
  exact le_antisymm (a hi hj eq) (a hj hi eq.symm)

theorem weighted_image (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    (s : Finset (Face G)) {t : ℚ} (ht : t ≠ 0) {Q : Matrix V (U × Fin 2) ℚ}
    (hd : Qᵀ * c.differenceBlock U = 1) (hq : LinearMap.range Q.mulVecLin = eigenspaceE G)
    (d : (Qᵀ * weightedForm (c.differenceBlock U) ((c.outsideSpin U s).map (Int.castRingHom ℚ)) t *
      Q).det ≠ 0) :
    let D := c.differenceBlock U
    let M := weightedForm D ((c.outsideSpin U s).map (Int.castRingHom ℚ)) t
    LinearMap.range (M * frameResponse Q M - D).mulVecLin =
      LinearMap.range ((c.transferBlock U (fun _ => s)).map (Int.castRingHom ℚ)).mulVecLin := by
  let a : Fin 27 ≃ ↥U := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, b.1])
  obtain ⟨g⟩ : Nonempty (Fin 45 ≃ (c.selection a).edgeGraph.ConnectedComponent) :=
    (c.selection a).nonempty_equiv_connectedComponent h (binary_basis_forest h b a).1
  apply component_map_injective a g h b
  · exact normalized_range h hq ((frame_response_identity d).trans hd.symm)
  · exact (transfer_range_le h c U _).trans (le_sup_right : eigenspaceF G ≤ eigenspaceD G)
  · exact (weighted_range a g s ht ((frame_response_range d).trans hq)).trans
      (component_range a g h b s).symm

theorem weighted_basis_transfer (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    (s : Finset (Face G)) :
    ∃ Q : Matrix V (U × Fin 2) ℚ, Qᵀ * c.differenceBlock U = 1 ∧
      LinearMap.range Q.mulVecLin = eigenspaceE G ∧
      ∀ᶠ t in 𝓝[>] (0 : ℚ),
        let D := c.differenceBlock U
        let M := weightedForm D ((c.outsideSpin U s).map (Int.castRingHom ℚ)) t
        FrameCrosses D Q M ∧ LinearMap.range (M * frameResponse Q M - D).mulVecLin =
          LinearMap.range ((c.crossingBlock U (fun _ => s)).map (Int.castRingHom ℚ)).mulVecLin := by
  obtain ⟨Q, hd, hq⟩ := dual_difference_frame h (isRationalTriangleBasis_of_isBinaryTriangleBasis h c b)
  refine ⟨Q, hd, hq, ?_⟩
  have a := (weighted_crossings hd (outside_skew c U s)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℚ)))
  filter_upwards [a, self_mem_nhdsWithin] with t hp ht
  exact ⟨hp, (weighted_image h b s (ne_of_gt ht) hd hq hp.1).trans
    (c.crossing_range_eq h U (fun _ => s)).symm⟩

end Conway99.Transport
