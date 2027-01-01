module

public import Conway99.BoundaryTurnMask

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))
local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

variable {X Y : Matrix V V 𝔽} {f g : V → 𝔽}

def boundaryTurnPairs (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (V → ZMod 2) →ₗ[ZMod 2] Matrix V V (ZMod 2) where
  toFun f := Matrix.of (fun i j => f i + f j) +
    G.adjMatrix (ZMod 2) * (Matrix.diagonal f * G.adjMatrix (ZMod 2))
  map_add' f g := by
    rw [show Matrix.diagonal (f + g) = Matrix.diagonal f + Matrix.diagonal g from (Matrix.diagonal_add f g).symm,Matrix.add_mul,Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply,Matrix.of_apply,Pi.add_apply]
    abel
  map_smul' c f := by
    rw [Matrix.diagonal_smul,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    ext i j
    simp only [Matrix.add_apply,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,
      RingHom.id_apply,smul_add]

def boundaryTurnVertices (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  boundaryTurnMask G ∘ₗ boundaryTurnPairs G

lemma boundaryTurnPairs_apply (f : V → 𝔽) (i j : V) :
    boundaryTurnPairs G f i j = f i + f j + ∑ k ∈ Diagonal.common G i j, f k := by
  change f i + f j + (A * (Matrix.diagonal f * A)) i j = _
  rw [_root_.SimpleGraph.adjMatrix_mul_apply]
  congr 1
  simp only [Matrix.diagonal_mul]
  have e : ∑ k ∈ Diagonal.common G i j, f k = ∑ k ∈ Diagonal.common G i j, f k * A k j := by
    refine sum_congr rfl fun k m => ?_
    have a : A k j = 1 := ite_eq_left (Diagonal.mem_common.mp m).2.symm
    rw [a,mul_one]
  rw [e]
  symm
  refine sum_subset inter_subset_left fun k m n => ?_
  have a : A k j = 0 := ite_eq_right (fun p =>
    n (Diagonal.mem_common.mpr ⟨by simpa using m,p.symm⟩))
  rw [a,mul_zero]

lemma boundaryTurnPairs_symm (f : V → 𝔽) (i j : V) :
    boundaryTurnPairs G f i j = boundaryTurnPairs G f j i := by
  rw [boundaryTurnPairs_apply,boundaryTurnPairs_apply,add_comm (f i),Diagonal.common,
    Diagonal.common,inter_comm]

lemma boundaryTurnVertices_value (h : G.IsSRGWith 99 14 1 2) (f : V → 𝔽)
    (q : circuit G x u y v) :
    boundaryTurnVertices G f x y = f x + f y + (f u + f v) := by
  rw [boundaryTurnVertices,LinearMap.comp_apply,boundaryTurnMask_apply q h,
    boundaryTurnPairs_apply,q.parents h,sum_pair q.2.1]

theorem boundaryTurnVertices_mem (h : G.IsSRGWith 99 14 1 2) (f : V → 𝔽) :
    boundaryTurnVertices G f ∈ S := by
  refine boundaryTurnMask_mem h (boundaryTurnPairs_symm f) ?_
  intro i a j b q
  rw [boundaryTurnPairs_apply,boundaryTurnPairs_apply,q.parents h,q.rot.parents h,
    sum_pair q.2.1,sum_pair q.rot.2.1]
  abel

theorem boundaryTurnPairs_bracket (h : G.IsSRGWith 99 14 1 2) (f : V → 𝔽)
    (i j : V) : D (boundaryTurnPairs G f) i j = (A *ᵥ f) i + (A *ᵥ f) j := by
  have z : D (A * (Matrix.diagonal f * A)) = 0 := by
    change A * (A * (Matrix.diagonal f * A)) + A * (Matrix.diagonal f * A) * A = 0
    rw [← Matrix.mul_assoc A A,binaryAdj_sq h,Matrix.mul_assoc A,Matrix.mul_assoc _ A A,
      binaryAdj_sq h,matrix_same]
  let L : Matrix V V 𝔽 := Matrix.of fun i j => f i + f j
  change D (L + A * (Matrix.diagonal f * A)) i j = _
  rw [map_add,z,add_zero,bracket_value,_root_.SimpleGraph.adjMatrix_mulVec_apply,
    _root_.SimpleGraph.adjMatrix_mulVec_apply]
  simp only [L,Matrix.of_apply,sum_add_distrib,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular.degree_eq,nsmul_eq_mul]
  have e : ((14 : ℕ) : 𝔽) = 0 := by decide
  rw [e,zero_mul,zero_mul,add_zero,zero_add]

theorem boundaryTurn_vertex (h : G.IsSRGWith 99 14 1 2) (f : V → 𝔽) (q : circuit G x u y v) :
    T (boundaryTurnVertices G f) (x,u,y,v) = boundaryTurnVertices G (A *ᵥ f) x y := by
  rw [boundaryTurnVertices,LinearMap.comp_apply,boundaryTurn_mask h (boundaryTurnPairs_symm f)]
  change (if circuit G x u y v then D (boundaryTurnPairs G f) x y +
    D (boundaryTurnPairs G f) u v else 0) = boundaryTurnVertices G (A *ᵥ f) x y
  rw [ite_eq_left q,boundaryTurnPairs_bracket h,boundaryTurnPairs_bracket h,
    boundaryTurnVertices_value h _ q]

theorem boundaryTurn_vertex_zero (h : G.IsSRGWith 99 14 1 2) (p : A *ᵥ f = 0) :
    T (boundaryTurnVertices G f) = 0 := by
  rw [boundaryTurnVertices,LinearMap.comp_apply,boundaryTurn_mask h (boundaryTurnPairs_symm f),
    boundaryTurn_eq_zero]
  intro i a j b _
  rw [boundaryTurnPairs_bracket h,boundaryTurnPairs_bracket h,p]
  rfl

end Conway99.Correspondence
