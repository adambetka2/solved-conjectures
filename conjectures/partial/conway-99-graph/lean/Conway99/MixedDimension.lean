module

public import Conway99.EdgeKernel

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

lemma trace_entries (T : Module.End ℚ (Matrix V V ℚ)) :
    LinearMap.trace ℚ _ T = ∑ x, ∑ y, T (Matrix.single x y 1) x y := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Matrix.stdBasis ℚ V V)]
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, LinearMap.toMatrix_apply,
    Matrix.stdBasis_eq_single]
  rfl

lemma rank_projector {T : Module.End ℚ (Matrix V V ℚ)} {S : Submodule ℚ (Matrix V V ℚ)}
    (p : LinearMap.IsProj S T) {n : ℕ} (e : (∑ x, ∑ y, T (Matrix.single x y 1) x y) = (n : ℚ)) :
    Module.finrank ℚ S = n := by
  have t := p.trace
  rw [trace_entries, e] at t
  exact_mod_cast t.symm

def symmetrize (V : Type*) : Module.End ℚ (Matrix V V ℚ) where
  toFun X := (1/2 : ℚ) • (X + Xᵀ)
  map_add' X Y := by rw [transpose_add]; module
  map_smul' c X := by rw [RingHom.id_apply, transpose_smul]; module

omit [Fintype V] [DecidableEq V] in
lemma symmetrize_apply (X : Matrix V V ℚ) (x y : V) :
    symmetrize V X x y = (X x y + X y x) / 2 := by
  change (1/2 : ℚ) * (X x y + X y x) = _
  ring

omit [Fintype V] in
lemma symmetrize_single (x y : V) :
    symmetrize V (Matrix.single x y 1) x y = (1 + if x = y then 1 else 0) / 2 := by
  rw [symmetrize_apply, Matrix.single_apply_same, Matrix.single_apply]
  by_cases e : x = y
  · simp [e]
  simp [e]

omit [Fintype V] [DecidableEq V] in
lemma symmetrize_proj : LinearMap.IsProj (symSpace V) (symmetrize V) := by
  constructor
  · intro X
    change (symmetrize V X)ᵀ = _
    ext i j
    rw [transpose_apply, symmetrize_apply, symmetrize_apply, add_comm]
  · intro X p
    have e : X.IsSymm := p
    ext x y
    rw [symmetrize_apply, e.apply x y]
    ring

lemma sym_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (symSpace V) = 4950 := by
  apply rank_projector symmetrize_proj
  simp only [symmetrize_single, ← sum_div, sum_add_distrib, sum_const, card_univ,
    h.card, nsmul_eq_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  norm_num

def closeProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := Matrix.of fun i j => if i = j ∨ G.Adj i j then symmetrize V X i j else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, map_add]
    split <;> simp
  map_smul' c X := by
    ext i j
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, map_smul]
    split <;> simp

omit [Fintype V] in
lemma close_apply (X : Matrix V V ℚ) (x y : V) :
    closeProjection G X x y = if x = y ∨ G.Adj x y then symmetrize V X x y else 0 := rfl

omit [Fintype V] in
lemma close_proj : LinearMap.IsProj (closeSpace G) (closeProjection G) := by
  constructor
  · intro X
    refine ⟨?_,fun i j n e => by rw [close_apply, ite_eq_right (not_or.mpr ⟨n,e⟩)]⟩
    change (closeProjection G X)ᵀ = _
    ext i j
    simp only [transpose_apply, close_apply, eq_comm (a := j), G.adj_comm j i,
      symmetrize_apply, add_comm (X i j)]
  · intro X p
    ext i j
    rw [close_apply, symmetrize_proj.map_id X p.1]
    split
    · rfl
    next n => exact (p.2 (not_or.mp n).1 (not_or.mp n).2).symm

lemma close_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (closeSpace G) = 792 := by
  apply rank_projector close_proj
  have t (x y : V) : closeProjection G (Matrix.single x y 1) x y =
      (if x = y then 1 else 0) + (if G.Adj x y then 1 else 0) / 2 := by
    rw [close_apply, symmetrize_single]
    by_cases q : x = y
    · subst y; simp
    by_cases a : G.Adj x y <;> simp [q,a]
  have s (x : V) : (∑ y, closeProjection G (Matrix.single x y 1) x y) = 8 := by
    simp only [t, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← sum_div, sum_boole,
      ← _root_.SimpleGraph.neighborFinset_eq_filter, _root_.SimpleGraph.card_neighborFinset_eq_degree]
    rw [h.regular]
    norm_num
  rw [sum_congr rfl fun x _ => s x, sum_const, card_univ, h.card, nsmul_eq_mul]
  norm_num

def crossProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := projE G * X * projF G + (projE G * X * projF G)ᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, transpose_add]; abel
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.smul_mul, transpose_smul, RingHom.id_apply, smul_add]

lemma cross_apply (X : Matrix V V ℚ) :
    crossProjection G X = projE G * X * projF G + (projE G * X * projF G)ᵀ := rfl

lemma cross_mem (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    crossProjection G X ∈ mixed G := by
  let D := projE G * X * projF G
  have t : shift G D = 0 := by
    rw [shift_apply]
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjMatrix_mul_projE h,
      Matrix.mul_assoc _ (projF G), projF_mul_adjMatrix h, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul]
    module
  have s : shift G Dᵀ = 0 := by
    have e := congrArg transpose t
    rw [shift_apply, transpose_add, transpose_add, transpose_mul _ D, transpose_mul D (G.adjMatrix ℚ),
      TriangleForest.adjMatrix_transpose, transpose_zero, add_comm (Dᵀ * _)] at e
    exact e
  rw [cross_apply]
  refine ⟨?_, LinearMap.mem_ker.mpr ?_⟩
  · change (D + Dᵀ)ᵀ = D + Dᵀ
    rw [transpose_add, transpose_transpose, add_comm]
  change shift G (D + Dᵀ) = 0
  rw [map_add, t, s, add_zero]

lemma exchange_proj (h : G.IsSRGWith 99 14 1 2) {X : Matrix V V ℚ} (p : X ∈ mixed G) :
    projE G * X = X * projF G := by
  have q : X.IsSymm := p.1
  have e : shift G X = 0 := p.2
  have r := shift_centered h e
  have l := congrArg transpose r
  rw [transpose_mul, onesMatrix_transpose, q.eq, transpose_zero] at l
  have a : G.adjMatrix ℚ * X = -(X * G.adjMatrix ℚ) - X := by
    rw [shift_apply] at e
    calc
      _ = (G.adjMatrix ℚ * X + X * G.adjMatrix ℚ + X) - X * G.adjMatrix ℚ - X := by abel
      _ = _ := by rw [e, zero_sub]
  unfold projE projF
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, l, a, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, r]
  module

lemma cross_proj (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (mixed G) (crossProjection G) := by
  refine ⟨cross_mem h, ?_⟩
  intro X p
  have q : X.IsSymm := p.1
  have u : projOne V * X = 0 := by
    have r := congrArg transpose (shift_centered h (X := X) p.2)
    rw [transpose_mul, onesMatrix_transpose, q.eq, transpose_zero] at r
    rw [projOne, Matrix.smul_mul, r, smul_zero]
  have e := exchange_proj h p
  rw [cross_apply, e, Matrix.mul_assoc, projF_mul_self h, transpose_mul,
    projF_transpose, q.eq, ← e, ← Matrix.add_mul]
  have r := congrArg (fun M => M * X) (projOne_add_projE_add_projF (G := G))
  rw [Matrix.add_mul, Matrix.add_mul, u, zero_add, Matrix.one_mul] at r
  rwa [Matrix.add_mul]

lemma product_single (A B : Matrix V V ℚ) (x y i j : V) :
    (A * Matrix.single x y (1 : ℚ) * B) i j = A i x * B y j := by
  rw [Matrix.mul_apply, sum_eq_single y]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro b _ n
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ n, zero_mul]
  simp

lemma mixed_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (mixed G) = 2376 := by
  apply rank_projector (cross_proj h)
  simp only [cross_apply, Matrix.add_apply, transpose_apply, product_single, sum_add_distrib]
  have t : ∑ x, ∑ y, projE G y x * projF G y x = 0 := by
    rw [sum_comm]
    change (projE G * (projF G)ᵀ).trace = 0
    rw [projF_transpose, projE_mul_projF h, trace_zero]
  rw [t, add_zero]
  simp only [← mul_sum, ← sum_mul]
  change (projE G).trace * (projF G).trace = _
  rw [trace_projE h, trace_projF h]
  norm_num

end Conway99.Correspondence
