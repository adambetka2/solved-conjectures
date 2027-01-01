module

public import Conway99.ContactTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

def loads (V : Type*) [Fintype V] : Matrix V V ℚ →ₗ[ℚ] (V → ℚ) where
  toFun X := X *ᵥ (1 : V → ℚ)
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

omit [DecidableEq V] in
lemma loads_apply (X : Matrix V V ℚ) (x : V) : loads V X x = ∑ y, X x y := by
  change (X *ᵥ (1 : V → ℚ)) x = _
  simp [mulVec, dotProduct]

omit [DecidableEq V] in
lemma loads_ones (X : Matrix V V ℚ) (i j : V) : (X * onesMatrix V) i j = loads V X i := rfl

omit [DecidableEq V] in
lemma loads_mul (X Y : Matrix V V ℚ) : loads V (X * Y) = X *ᵥ loads V Y :=
  (mulVec_mulVec _ _ _).symm

def liftLoad (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] (V → ℚ) :=
  (rowInverse G).mulVecLin.comp ((loads V).comp (signProjection G))

lemma liftLoad_apply (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    liftLoad G X = rowInverse G *ᵥ loads V X := by
  change rowInverse G *ᵥ loads V (signProjection G X) = _
  rw [(sign_proj h).map_id _ p]

lemma liftLoad_boundary (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) :
    liftLoad G (boundary G W) = loads V W := by
  have t := boundary_signs h W
  rw [liftLoad_apply h t]
  funext i
  have f := congrArg (fun M => M i i) (lift_difference h p t (boundary_close h p))
  rw [← Matrix.mul_assoc, loads_ones, loads_ones, loads_mul] at f
  exact f

def endpoints (V : Type*) : (V → ℚ) →ₗ[ℚ] Matrix V V ℚ where
  toFun f := Matrix.of fun i j => f i + f j
  map_add' f g := by
    ext i j
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    ring
  map_smul' c f := by
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_add, RingHom.id_apply]

def potential (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (V → ℚ) →ₗ[ℚ] Matrix V V ℚ :=
  (-2 : ℚ) • (signProjection G).comp (endpoints V)

lemma potential_apply (f : V → ℚ) :
    potential G f = (-2 : ℚ) • signProjection G (endpoints V f) := rfl

lemma potential_signs (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) : Opposed G (potential G f) :=
  (signs G).smul_mem _ ((sign_proj h).map_mem _)

lemma closed_shift (h : G.IsSRGWith 99 14 1 2) (p : X ∈ closeSpace G) :
    signProjection G (shift G X) = 0 := by
  ext i j
  by_cases e : j ∈ Diagonal.across G i
  · obtain ⟨a,b,q⟩ := circuit_of_across h e
    rw [sign_circuit h _ q, (shift_symm (G := G) p.1).apply i j,
      (shift_symm (G := G) p.1).apply a b, shift_square h p q, shift_square h p q.rot,
      Matrix.zero_apply]
    ring
  rw [sign_apply, ite_eq_right e, Matrix.zero_apply]

lemma contact_boundary (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) :
    contact G (boundary G W) = potential G (loads V W) := by
  have s := closed_shift h (boundary_close h p)
  rw [map_sub,map_sub,sub_eq_zero] at s
  rw [contact_apply, (sign_proj h).map_id _ (boundary_signs h W), ← s, commutator_difference h,
    potential_apply, ← map_smul, ← map_smul]
  congr 1
  have t : onesMatrix V * W = -(W * onesMatrix V)ᵀ := by
    rw [transpose_mul, p.1, onesMatrix_transpose, Matrix.mul_neg, neg_neg]
  rw [t]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.transpose_apply, loads_ones,
    smul_eq_mul]
  change _ = -2 * loads V W i + -2 * loads V W j
  ring

def slope (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) : Matrix V V ℚ :=
  Matrix.of fun i j => if G.Adj i j then (f i - f j)/2 else 0

omit [Fintype V] [DecidableEq V] in
lemma slope_mem (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) :
    slope G f ∈ skewEdges G := by
  refine ⟨?_,fun i j e => ite_eq_right e⟩
  ext i j
  simp only [slope, Matrix.of_apply, transpose_apply, Matrix.neg_apply, G.adj_comm j i]
  split <;> ring

lemma slope_boundary (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    boundary G (slope G f) = potential G f := by
  ext i j
  by_cases e : j ∈ Diagonal.across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h e
    have s := slope_mem G f
    rw [boundary_apply h s q.1 (q.missing h), commutator_apply, Matrix.sub_apply, skew_adj s,
      skew_common s, skew_common s, q.parents h, q.rot.rot.parents h,
      sum_pair q.2.1, sum_pair q.2.1.symm, potential_apply, Matrix.smul_apply, sign_circuit h _ q]
    simp only [slope, Matrix.of_apply, q.2.2.1, q.2.2.2.1.symm, q.2.2.2.2.1, q.2.2.2.2.2.symm,
      ↓reduceIte, endpoints, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    ring
  change signProjection G (commutator G (slope G f)) i j = _
  rw [potential_apply, Matrix.smul_apply, sign_apply, sign_apply, ite_eq_right e, ite_eq_right e,
    smul_zero]

def halfLaplacian (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (V → ℚ) :=
  ((7 : ℚ) • (1 : Matrix V V ℚ) - (1/2 : ℚ) • G.adjMatrix ℚ).mulVecLin

lemma slope_load (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    loads V (slope G f) = halfLaplacian G f := by
  funext i
  rw [loads_apply, halfLaplacian, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
    smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, _root_.SimpleGraph.adjMatrix_mulVec_apply]
  simp only [slope, Matrix.of_apply, ← sum_filter, ← _root_.SimpleGraph.neighborFinset_eq_filter,
    ← sum_div, sum_sub_distrib, sum_const, _root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular i, nsmul_eq_mul, smul_eq_mul]
  norm_num
  ring

lemma load_potential (h : G.IsSRGWith 99 14 1 2) :
    (liftLoad G).comp (potential G) = halfLaplacian G := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply, ← slope_boundary h, liftLoad_boundary h (slope_mem _ _), slope_load h]

lemma contact_potential (h : G.IsSRGWith 99 14 1 2) :
    (contact G).comp (potential G) = (potential G).comp (halfLaplacian G) := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← slope_boundary h, contact_boundary h (slope_mem _ _),
    slope_load h]

lemma half_trace (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.trace ℚ _ ((halfLaplacian G).comp (halfLaplacian G)) = 10395/2 := by
  have t : (G.adjMatrix ℚ).trace = 0 := by
    simp [Matrix.trace]
  rw [halfLaplacian, ← mulVecLin_mul, Matrix.trace_mulVecLin_eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, adjMatrix_sq_rat h]
  simp only [trace_sub, trace_smul, trace_add, trace_one, t, onesMatrix_trace h, h.card,
    smul_eq_mul]
  norm_num

def reduced (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) := contact G - (potential G).comp (liftLoad G)

lemma reduced_boundary (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) :
    reduced G (boundary G W) = 0 := by
  rw [reduced, LinearMap.sub_apply, LinearMap.comp_apply, contact_boundary h p,
    liftLoad_boundary h p, sub_self]

lemma reduced_trace (h : G.IsSRGWith 99 14 1 2) :
    43659/2 ≤ LinearMap.trace ℚ _ ((reduced G).comp (reduced G)) := by
  have e : LinearMap.trace ℚ _ (((potential G).comp (halfLaplacian G)).comp (liftLoad G)) =
      10395/2 := by
    rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, load_potential h, half_trace h]
  have z : LinearMap.trace ℚ _ ((contact G).comp ((potential G).comp (liftLoad G))) =
      10395/2 := by
    rw [← LinearMap.comp_assoc, contact_potential h,e]
  have s : LinearMap.trace ℚ _
      (((potential G).comp (liftLoad G)).comp ((potential G).comp (liftLoad G))) = 10395/2 := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (liftLoad G) (potential G) (liftLoad G), load_potential h,
      ← LinearMap.comp_assoc,e]
  rw [reduced, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub, map_sub, map_sub,
    map_sub, z, s, LinearMap.trace_comp_comm' (contact G) ((potential G).comp (liftLoad G)), z]
  linarith [contact_trace h]

end Conway99.Correspondence
