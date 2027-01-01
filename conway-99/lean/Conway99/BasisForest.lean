module

public import Conway99.BinaryBases
public import Conway99.ComponentArithmetic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Rigidity TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : Corners G} {U : Finset (Face G)}

def Corners.selection (c : Corners G) {U : Finset (Face G)} (e : Fin 27 ≃ ↥U) :
    TriangleSelection G where
  x i := c.x (e i).val
  y i := c.y (e i).val
  z i := c.z (e i).val
  adj_xy i := (c.sides _).1
  adj_xz i := (c.sides _).2.1
  adj_yz i := (c.sides _).2.2
  distinct := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [c.points, c.points]
    exact hij

def BasisForest (T : TriangleSelection G) : Prop :=
  (projE G * T.diffMatrix).rank = 54 ∧ Odd (edgeGramInt G T).det ∧
  T.edgeGraph.IsAcyclic ∧ Nat.card T.edgeGraph.ConnectedComponent = 45 ∧
  ∀ f : Fin 45 ≃ T.edgeGraph.ConnectedComponent,
    let s := compSize T f
    let M := componentQuotient G T f
    let k := (borderedQuotient M (fun i => (s i : ℤ))).det
    (∀ i, Odd (s i)) ∧ 18 ≤ (univ.filter fun i => s i = 1).card ∧
    0 < k ∧ k % 4 = 1 ∧ M.det = 121 * k ∧ (edgeGramInt G T).det = 11 * 7 ^ 10 * k

def faceColumn (e : Fin 27 ≃ ↥U) : Fin 54 ≃ ↥U × Fin 2 :=
  TriangleSelection.edgeIndexEquiv.symm.trans (Equiv.prodCongr e (Equiv.refl _))

lemma selection_entry (c : Corners G) (e : Fin 27 ≃ ↥U) (v : V) (j : Fin 54) :
    (c.selection e).diffMatrixInt v j =
      c.directions (faceColumn e j).1.val v (faceColumn e j).2 := by
  obtain ⟨⟨i, k⟩, rfl⟩ := TriangleSelection.edgeIndexEquiv.surjective j
  fin_cases k <;>
    simp [TriangleSelection.diffMatrixInt, TriangleSelection.edgeEndpoints,
      Corners.selection, faceColumn, Corners.directions, pulse, mark]

lemma selection_rank (b : IsRationalTriangleBasis c U) (e : Fin 27 ≃ ↥U) :
    (projE G * (c.selection e).diffMatrix).rank = 54 := by
  have he : (projE G * (c.selection e).diffMatrix).col =
      c.rationalProjectedCols U ∘ faceColumn e := by
    funext j v
    simp only [Matrix.col, Matrix.transpose_apply, Matrix.mul_apply, TriangleSelection.diffMatrix_eq_map, Matrix.map_apply,
      selection_entry, Function.comp_apply, Corners.rationalProjectedCols]
  rw [← Matrix.finrank_span_range_col, he,
    finrank_span_eq_card (b.2.1.comp _ (faceColumn e).injective), Fintype.card_fin]

lemma selection_gram (c : Corners G) (e : Fin 27 ≃ ↥U) :
    (edgeGramInt G (c.selection e)).map binaryCast =
      (binaryTriangleGram c U).submatrix (faceColumn e) (faceColumn e) := by
  have ha : (G.adjMatrix ℤ + (4 : ℤ) • (1 : Matrix V V ℤ)).map binaryCast =
      G.adjMatrix (ZMod 2) := by
    ext v w
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul, show binaryCast 4 = 0 by decide, zero_mul, add_zero,
      _root_.SimpleGraph.adjMatrix_apply]
    split <;> simp
  rw [edgeGramInt, Matrix.map_mul, Matrix.map_mul, ha]
  ext i j
  simp only [Matrix.submatrix_apply, binaryTriangleGram, Matrix.of_apply, Matrix.mul_apply,
    Matrix.map_apply, Matrix.transpose_apply, selection_entry, Corners.binaryBlock_eq_map]

theorem binary_basis_forest (h : G.IsSRGWith 99 14 1 2)
    (b : IsBinaryTriangleBasis c U) (e : Fin 27 ≃ ↥U) : BasisForest (c.selection e) := by
  let T := c.selection e
  have hr := selection_rank (isRationalTriangleBasis_of_isBinaryTriangleBasis h c b) e
  have ho : Odd (edgeGramInt G T).det := by
    rw [← ZMod.intCast_eq_one_iff_odd]
    change binaryCast (edgeGramInt G (c.selection e)).det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, selection_gram,
      Matrix.det_submatrix_equiv_self]
    exact (isBinaryTriangleBasis_iff_gram_det h c b.1).mp b
  obtain ⟨ha, hn, _⟩ := triangle_forest_classification h T hr
  refine ⟨hr, ho, ha, hn, fun f => ?_⟩
  obtain ⟨_, hos, hi, hk, hm, hd, _, _, _, hm4, _⟩ :=
    component_partition_arithmetic h T hr f
  refine ⟨hos, hi, hk, ?_, hm, hd⟩
  rw [hd] at ho
  exact hm4.resolve_left fun he =>
    Int.not_even_iff_odd.mpr (Int.odd_mul.mp ho).2 (even_iff_two_dvd.mpr
      (dvd_trans (by decide : (2 : ℤ) ∣ 4) (Int.dvd_of_emod_eq_zero he)))

theorem forest_through_face (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (L : Face G) :
    ∃ (U : Finset (Face G)) (e : Fin 27 ≃ ↥U),
      L ∈ U ∧ IsBinaryTriangleBasis c U ∧ BasisForest (c.selection e) := by
  obtain ⟨U, hL, b, _⟩ := exists_rationalTriangleBasis_mem h c L
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans b.1)).symm
  exact ⟨U, e, hL, b, binary_basis_forest h b e⟩

theorem forest_through_pair (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hne : L ≠ M) (hu : ¬ linked L M) :
    ∃ (U : Finset (Face G)) (e : Fin 27 ≃ ↥U),
      L ∈ U ∧ M ∈ U ∧ IsBinaryTriangleBasis c U ∧ BasisForest (c.selection e) := by
  have ho := (even_card_pairTriangleBases_iff_linked h c hne).not.mpr hu
  have ha := (odd_card_pairTriangleBases_iff_graph h c hne).mp (Nat.not_even_iff_odd.mp ho)
  obtain ⟨U, hL, hM, b, _⟩ := exists_rationalTriangleBasis_pair h c hne ha
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans b.1)).symm
  exact ⟨U, e, hL, hM, b, binary_basis_forest h b e⟩

end Conway99.Transport
