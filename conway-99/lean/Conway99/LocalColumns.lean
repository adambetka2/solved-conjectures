module

public import Conway99.SquareBoundary

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u : V} {X : Matrix V V ℚ} {c : Corners G}

def atNeighbors (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (V → ℚ) →ₗ[ℚ] (↥(G.neighborFinset x) → ℚ) where
  toFun f y := f y.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_full {I : Type*} [Fintype I] [DecidableEq I] {U : Submodule ℚ (I → ℚ)}
    (p : ∀ i, Pi.single i 1 ∈ U) : U = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun f => ?_
  have t : f = ∑ i, f i • (Pi.single i (1 : ℚ) : I → ℚ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [t]
  exact U.sum_mem fun i _ => U.smul_mem _ (p i)

lemma neighbor_contact (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (i : G.Adj x z) (j : G.Adj y z) (k : G.Adj x u) :
    G.adjMatrix ℚ u y = if u = z then 1 else 0 := by
  rw [_root_.SimpleGraph.adjMatrix_apply]
  exact if_congr ⟨fun l => Diagonal.unique h e k l.symm i j,fun q => q.symm ▸ j.symm⟩ rfl rfl

lemma neighbors_E (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (eigenspaceE G).map (atNeighbors G x) = ⊤ := by
  rw [← range_projE_eq_eigenspaceE h]
  refine restrict_full fun y => ?_
  have e := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp y.property
  obtain ⟨z,i,j⟩ := Diagonal.triangle h e
  refine ⟨_,⟨(28/15 : ℚ) • Pi.single y.val 1 - (7/15 : ℚ) • Pi.single z 1 +
    (14/45 : ℚ) • Pi.single x 1,rfl⟩,?_⟩
  rw [mulVecLin_apply, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_smul,
    mulVec_single_one, mulVec_single_one, mulVec_single_one]
  funext u
  have k := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u.property
  simp only [atNeighbors, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply, projE, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.one_apply, onesMatrix, Matrix.of_apply, Pi.single_apply,
    neighbor_contact h e i j k, neighbor_contact h i e j.symm k,
    show G.adjMatrix ℚ u.val x = 1 by rw [_root_.SimpleGraph.adjMatrix_apply, ite_eq_left k.symm], ite_eq_right k.ne.symm,
    ← Subtype.val_inj]
  ring

lemma neighbors_F (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (eigenspaceF G).map (atNeighbors G x) = ⊤ := by
  rw [← range_projF_eq_eigenspaceF h]
  refine restrict_full fun y => ?_
  have e := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp y.property
  obtain ⟨z,i,j⟩ := Diagonal.triangle h e
  refine ⟨_,⟨(21/8 : ℚ) • Pi.single y.val 1 + (7/8 : ℚ) • Pi.single z 1 +
    (7/16 : ℚ) • Pi.single x 1,rfl⟩,?_⟩
  rw [mulVecLin_apply, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
    mulVec_single_one, mulVec_single_one, mulVec_single_one]
  funext u
  have k := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u.property
  simp only [atNeighbors, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply, projF, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.one_apply, onesMatrix, Matrix.of_apply, Pi.single_apply,
    neighbor_contact h e i j k, neighbor_contact h i e j.symm k,
    show G.adjMatrix ℚ u.val x = 1 by rw [_root_.SimpleGraph.adjMatrix_apply, ite_eq_left k.symm], ite_eq_right k.ne.symm,
    ← Subtype.val_inj]
  ring

theorem local_dimensions (h : G.IsSRGWith 99 14 1 2) (x : V) :
    Module.finrank ℚ ↥(eigenspaceE G ⊓ LinearMap.ker (atNeighbors G x)) = 40 ∧
    Module.finrank ℚ ↥(eigenspaceF G ⊓ LinearMap.ker (atNeighbors G x)) = 30 := by
  have t := restrict_rank (eigenspaceE G) (atNeighbors G x)
  have s := restrict_rank (eigenspaceF G) (atNeighbors G x)
  rw [neighbors_E h, finrank_top, Module.finrank_pi, Fintype.card_coe,
    _root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular, finrank_eigenspaceE h] at t
  rw [neighbors_F h, finrank_top, Module.finrank_pi, Fintype.card_coe,
    _root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular, finrank_eigenspaceF h] at s
  omega

def columnShift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (r : ℚ) :
    Matrix V V ℚ →ₗ[ℚ] (V → ℚ) where
  toFun Y := (G.adjMatrix ℚ * Y - r • Y).col x
  map_add' X Y := by rw [Matrix.mul_add, smul_add, add_sub_add_comm]; rfl
  map_smul' c X := by
    rw [Matrix.mul_smul, smul_comm r c, ← smul_sub]
    rfl

def eigenColumns (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Submodule ℚ (Matrix V V ℚ)) (x : V) (r : ℚ) :=
  S ⊓ LinearMap.ker (columnShift G x r)

omit [DecidableEq V] in
lemma eigenColumns_iff (S : Submodule ℚ (Matrix V V ℚ)) (x : V) (r : ℚ) :
    X ∈ eigenColumns G S x r ↔ X ∈ S ∧ ∀ y, (G.adjMatrix ℚ * X) y x = r * X y x := by
  change X ∈ S ∧ (G.adjMatrix ℚ * X - r • X).col x = 0 ↔ _
  simp only [funext_iff, Matrix.col_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, sub_eq_zero]

lemma column_mode (h : G.IsSRGWith 99 14 1 2) (p : onesMatrix V * X = 0)
    (x : V) {r s : ℚ} (l : r + s = -1) (m : r * s = -12) :
    columnShift G x r X ∈ Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin s := by
  rw [Module.End.mem_eigenspace_iff]
  change G.adjMatrix ℚ *ᵥ (G.adjMatrix ℚ * X - r • X).col x =
    s • (G.adjMatrix ℚ * X - r • X).col x
  have t : G.adjMatrix ℚ * (G.adjMatrix ℚ * X - r • X) =
      s • (G.adjMatrix ℚ * X - r • X) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, adjMatrix_sq_rat h, Matrix.add_mul,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, p, smul_zero, add_zero,
      Matrix.mul_smul, smul_sub, smul_smul, mul_comm s r, m, show s = -1 - r by linarith]
    module
  exact congrArg (fun M => M.col x) t

lemma balanced_column (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X) (x : V)
    {r s : ℚ} (l : r + s = -1) (m : r * s = -12) :
    columnShift G x r X ∈ Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin s ⊓
      LinearMap.ker (atNeighbors G x) := by
  have a := congrArg transpose (p.toOpposed.balanced h p.edge_sum)
  rw [transpose_mul, onesMatrix_transpose, p.symm.eq, transpose_zero] at a
  refine ⟨column_mode h a x l m,?_⟩
  change atNeighbors G x (columnShift G x r X) = 0
  funext y
  have e := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp y.property
  change (G.adjMatrix ℚ * X - r • X) y.val x = 0
  rw [Matrix.sub_apply, Matrix.smul_apply, symm_adj p.symm, p.edge_sum e, p.edge e.symm,
    smul_zero, sub_zero]

theorem residual_columns (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x : V) :
    11 ≤ Module.finrank ℚ (eigenColumns G (residual c) x 3) ∧
    1 ≤ Module.finrank ℚ (eigenColumns G (residual c) x (-4)) := by
  have t := restrict_rank (residual c) (columnShift G x 3)
  have s := restrict_rank (residual c) (columnShift G x (-4))
  have p (X : Matrix V V ℚ) (q : X ∈ residual c) : Balanced G X :=
    ⟨residual_signs h q, fun _ _ => residual_edge h q, fun _ _ _ _ => residual_equal h q⟩
  have f : (residual c).map (columnShift G x 3) ≤
      eigenspaceF G ⊓ LinearMap.ker (atNeighbors G x) := by
    rintro _ ⟨Y,q,rfl⟩
    exact balanced_column h (p Y q) x (by norm_num) (by norm_num)
  have e : (residual c).map (columnShift G x (-4)) ≤
      eigenspaceE G ⊓ LinearMap.ker (atNeighbors G x) := by
    rintro _ ⟨Y,q,rfl⟩
    exact balanced_column h (p Y q) x (by norm_num) (by norm_num)
  have a := Submodule.finrank_mono f
  have b := Submodule.finrank_mono e
  have d := residual_dimension h c
  rw [(local_dimensions h x).2] at a
  rw [(local_dimensions h x).1] at b
  unfold eigenColumns
  omega

theorem balanced_witness (h : G.IsSRGWith 99 14 1 2) (x : V) (r : ℚ)
    (a : r = 3 ∨ r = -4) :
    ∃ X : Matrix V V ℚ, X ≠ 0 ∧ Balanced G X ∧
      (∀ y, (G.adjMatrix ℚ * X) y x = r * X y x) ∧
      ∃ B ∈ closeSpace G, shift G X = shift G B := by
  obtain ⟨c⟩ := corners_exist G
  have n : eigenColumns G (residual c) x r ≠ ⊥ := by
    intro t
    have d := residual_columns h c x
    rcases a with rfl|rfl <;> rw [t, finrank_bot] at d <;> omega
  obtain ⟨X,p,q⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨b,e⟩ := (eigenColumns_iff _ _ _).mp p
  exact ⟨X,q,⟨residual_signs h b, fun _ _ => residual_edge h b, fun _ _ _ _ => residual_equal h b⟩,
    e,residual_shift h b⟩

theorem primitive_negative (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x : V) :
    1 ≤ Module.finrank ℚ (eigenColumns G (primitive c) x (-4)) := by
  have t := restrict_rank (primitive c) (columnShift G x (-4))
  have f : (primitive c).map (columnShift G x (-4)) < eigenspaceE G := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨Y,p,rfl⟩
      exact column_mode h (left_zero h p.1.2) x (by norm_num) (by norm_num)
    intro k
    have v : (projE G).col x ∈ eigenspaceE G := by
      rw [← range_projE_eq_eigenspaceE h]
      exact ⟨Pi.single x 1, Matrix.mulVec_single_one _ _⟩
    obtain ⟨X,p,e⟩ := k v
    have z : Opposed G X := p.1.1
    have q := congrFun e x
    change (G.adjMatrix ℚ * X - (-4 : ℚ) • X) x x = projE G x x at q
    rw [Matrix.sub_apply, Matrix.smul_apply, symm_adj z.symm, z.diag, smul_zero, sub_zero,
      _root_.SimpleGraph.mul_adjMatrix_apply,
      sum_eq_zero (fun i m => z.edge ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))] at q
    norm_num [projE, onesMatrix, _root_.SimpleGraph.adjMatrix_apply] at q
  have a := Submodule.finrank_lt_finrank_of_lt f
  rw [finrank_eigenspaceE h] at a
  have d := primitive_dimension h c
  unfold eigenColumns
  omega

end Conway99.Correspondence
