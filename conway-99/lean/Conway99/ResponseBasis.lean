module

public import Conway99.BasisForest
public import Conway99.TransferDimension

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {W : Matrix V V ℤ} {x y z u v : V}

open TriangleForest

variable {c : Corners G} {U : Finset (Face G)}

def Corners.responseBlock (c : Corners G) (U : Finset (Face G))
    (o : Face G → Finset (Face G)) : Matrix V (U × Fin 2) ℤ :=
  Matrix.of fun i p => c.response (o p.1.val) p.1.val i p.2

lemma response_reduction (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (U : Finset (Face G)) (o : Face G → Finset (Face G)) :
    ((c.responseBlock U o).map binaryCast).col = c.projectedCols U := by
  funext p
  change ((c.response (o p.1.val) p.1.val).map binaryCast).col p.2 = _
  rw [Corners.response, c.red_axis h, Corners.axis, Matrix.map_mul,
    ← RingHom.mapMatrix_apply, red_lift, ← binaryAdj_eq_map, ← c.binaryBlock_eq_map]
  rfl

lemma triangle_basis_card (b : IsBinaryTriangleBasis c U) :
    Fintype.card (U × Fin 2) = 54 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, b.1]

lemma response_rank (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    (o : Face G → Finset (Face G)) :
    ((c.responseBlock U o).map (Int.castRingHom ℚ)).rank = 54 := by
  refine le_antisymm ((rank_le_card_width _).trans (triangle_basis_card b).le)
    (le_trans ?_ (rank_zmod_le_rank_rat (p := 2) _))
  change 54 ≤ ((c.responseBlock U o).map binaryCast).rank
  rw [← finrank_span_range_col, response_reduction h, finrank_span_eq_card b.2.1,
    triangle_basis_card b]

omit [DecidableEq V] in
lemma integral_eigen_range {ι : Type*} [Fintype ι] {M : Matrix V ι ℤ} {q : ℤ}
    (e : Matrix.of (edge G) * M = q • M) :
    LinearMap.range (M.map (Int.castRingHom ℚ)).mulVecLin ≤
      Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin (q : ℚ) := by
  have E := congrArg (fun N => N.map (Int.castRingHom ℚ)) e
  rw [Matrix.map_mul, edge_cast, cast_scale, eq_intCast] at E
  rintro _ ⟨v, rfl⟩
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, E,
    smul_mulVec]

theorem response_basis (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    (o : Face G → Finset (Face G)) :
    let X := (c.responseBlock U o).map (Int.castRingHom ℚ)
    LinearIndependent ℚ X.col ∧ LinearMap.range X.mulVecLin = eigenspaceE G := by
  let X := (c.responseBlock U o).map (Int.castRingHom ℚ)
  have r : X.rank = 54 := response_rank h b o
  have a : Matrix.of (edge G) * c.responseBlock U o = (3 : ℤ) • c.responseBlock U o := by
    ext i p
    have e := c.response_center h (o p.1.val) p.1.val
    rw [center, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at e
    exact congrFun (congrFun e.symm i) p.2
  have k := X.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, r, Module.finrank_pi, triangle_basis_card b] at k
  constructor
  · apply Matrix.mulVec_injective_iff.mp
    change Function.Injective X.mulVecLin
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  · have s : LinearMap.range X.mulVecLin ≤ eigenspaceE G := by
      simpa only [Int.cast_ofNat, eigenspaceE] using integral_eigen_range a
    exact Submodule.eq_of_le_of_finrank_le s (by
      rw [finrank_eigenspaceE h, finrank_range_mulVecLin, r])

lemma transfer_range_le (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (U : Finset (Face G)) (o : Face G → Finset (Face G)) :
    LinearMap.range ((c.transferBlock U o).map (Int.castRingHom ℚ)).mulVecLin ≤ eigenspaceF G := by
  have a : Matrix.of (edge G) * c.transferBlock U o = (-4 : ℤ) • c.transferBlock U o := by
    ext i p
    exact congrFun (congrFun (c.transfer_eigen h (o p.1.val) p.1.val) i) p.2
  simpa only [Int.cast_neg, Int.cast_ofNat, eigenspaceF] using integral_eigen_range a

end Conway99.Transport
