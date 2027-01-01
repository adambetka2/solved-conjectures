module

public import Conway99.EdgeNine
public import Conway99.BalancedCancellation
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest
open scoped TensorProduct

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

abbrev PointTensor (V : Type*) := (V → ℚ) ⊗[ℚ] (V → ℚ)

def positivePoint (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : V → ℚ :=
  projE G *ᵥ Pi.single x 1

def negativePoint (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : V → ℚ :=
  projF G *ᵥ Pi.single x 1

lemma positive_coordinate (x i : V) : positivePoint G x i = E i x := by
  rw [positivePoint,mulVec_single_one]
  rfl

lemma negative_coordinate (x i : V) : negativePoint G x i = F i x := by
  rw [negativePoint,mulVec_single_one]
  rfl

theorem positive_product (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    positivePoint G x ⬝ᵥ positivePoint G y =
      if x = y then 6/11 else if G.Adj x y then 9/77 else -2/77 := by
  have e : positivePoint G x ⬝ᵥ positivePoint G y = (E * E) x y := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [positive_coordinate,positive_coordinate,← transpose_apply E x i,projE_transpose]
  rw [e,projE_mul_self h,projE]
  by_cases a : x = y
  · subst y
    simp [onesMatrix]
    norm_num
  by_cases b : G.Adj x y <;> simp [onesMatrix,a,b] <;> norm_num

theorem negative_product (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    negativePoint G x ⬝ᵥ negativePoint G y =
      if x = y then 4/9 else if G.Adj x y then -8/63 else 1/63 := by
  have e : negativePoint G x ⬝ᵥ negativePoint G y = (F * F) x y := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [negative_coordinate,negative_coordinate,← transpose_apply F x i,projF_transpose]
  rw [e,projF_mul_self h,projF]
  by_cases a : x = y
  · subst y
    simp [onesMatrix]
    norm_num
  by_cases b : G.Adj x y <;> simp [onesMatrix,a,b] <;> norm_num

noncomputable def tensorMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    PointTensor V →ₗ[ℚ] Matrix V V ℚ where
  toFun T := Matrix.of fun i j =>
    ((Pi.basisFun ℚ V).tensorProduct (Pi.basisFun ℚ V)).repr T (i,j)
  map_add' S T := by ext i j; simp
  map_smul' c T := by ext i j; simp

lemma matrix_product (f g : V → ℚ) (i j : V) : tensorMatrix V (f ⊗ₜ g) i j = f i * g j := by
  simp [tensorMatrix,mul_comm]

lemma matrix_injective : Function.Injective (tensorMatrix V) := by
  intro S T e
  apply ((Pi.basisFun ℚ V).tensorProduct (Pi.basisFun ℚ V)).repr.injective
  ext ⟨i,j⟩
  exact congrFun (congrFun e i) j

noncomputable def formTensor (p : V → V → ℚ) : Matrix V V ℚ →ₗ[ℚ] PointTensor V where
  toFun X := ∑ i, ∑ j, X i j • (p i ⊗ₜ[ℚ] p j)
  map_add' X Y := by simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,← smul_sum,RingHom.id_apply]

lemma form_matrix (M : Matrix V V ℚ) (s : Mᵀ = M) (p : V → V → ℚ) (q : ∀ x i, p x i = M i x)
    (X : Matrix V V ℚ) : tensorMatrix V (formTensor p X) = M * X * M := by
  ext a b
  change tensorMatrix V (∑ i, ∑ j, X i j • (p i ⊗ₜ[ℚ] p j)) a b = _
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,matrix_product,q,smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [← transpose_apply M b j,s]
  ring

noncomputable def blockTensor (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] PointTensor V × PointTensor V :=
  (formTensor (positivePoint G)).prod (formTensor (negativePoint G))

lemma block_kernel : X ∈ LinearMap.ker (blockTensor G) ↔ E * X * E = 0 ∧ F * X * F = 0 := by
  have e := form_matrix E projE_transpose (positivePoint G) positive_coordinate X
  have f := form_matrix F projF_transpose (negativePoint G) negative_coordinate X
  change (formTensor (positivePoint G) X,formTensor (negativePoint G) X) = 0 ↔ _
  rw [Prod.mk_eq_zero,← e,← f,map_eq_zero_iff _ matrix_injective,
    map_eq_zero_iff _ matrix_injective]

lemma mixed_blocks (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixed G) :
    E * X * E = 0 ∧ F * X * F = 0 := by
  have t : A * X + X * A + X = 0 := p.2
  constructor
  · have a := congrArg (fun M => E * M * E) t
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul] at a
    rw [← Matrix.mul_assoc E A,projE_mul_adjMatrix h,← Matrix.mul_assoc E X A,
      Matrix.mul_assoc (E * X) A,adjMatrix_mul_projE h,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,← add_smul] at a
    have b : (7 : ℚ) • (E * X * E) = 0 := by rw [← a]; module
    exact (smul_eq_zero.mp b).resolve_left (by norm_num)
  · have a := congrArg (fun M => F * M * F) t
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul] at a
    rw [← Matrix.mul_assoc F A,projF_mul_adjMatrix h,← Matrix.mul_assoc F X A,
      Matrix.mul_assoc (F * X) A,adjMatrix_mul_projF h,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,← add_smul] at a
    have b : (-7 : ℚ) • (F * X * F) = 0 := by rw [← a]; module
    exact (smul_eq_zero.mp b).resolve_left (by norm_num)

theorem square_relations (h : G.IsSRGWith 99 14 1 2) :
    signs G ⊓ LinearMap.ker (blockTensor G) = squareSpace G := by
  refine le_antisymm ?_ fun X p => ⟨p.1,block_kernel.mpr (mixed_blocks h p.2)⟩
  rintro X ⟨p,q⟩
  rw [← mode_orthogonal h]
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  obtain ⟨e,f⟩ := block_kernel.mp q
  apply LinearMap.ext
  rintro ⟨Y,y⟩
  change (X * Y).trace = 0
  obtain ⟨_,⟨U,m,rfl⟩,_,⟨W,w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp y
  obtain ⟨s,_,_,a⟩ := far_mode_iff.mp m
  obtain ⟨g,k⟩ := positive_fix h (positive_iff_block.mpr ⟨s,a⟩)
  have n : negativeProjector G W = W := (negative_projection h).map_id W w
  rw [negative_projector,(negative_iff_block.mp w).1.eq] at n
  rw [trace_mul_comm,Matrix.add_mul,trace_add,sign_test h p,sign_test h p]
  have i : (U * X).trace = 0 := by
    rw [← g,← k,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
      Matrix.mul_assoc,← Matrix.mul_assoc E X E,e,Matrix.mul_zero,trace_zero]
  have j : (W * X).trace = 0 := by
    have o : W = F * W * F := by
      conv_lhs => rw [← n]
      module
    rw [o,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
      Matrix.mul_assoc,← Matrix.mul_assoc F X F,f,Matrix.mul_zero,trace_zero]
  rw [i,j,add_zero]

noncomputable def pairTensor (p : V → V → ℚ) (x y : V) : PointTensor V :=
  p x ⊗ₜ[ℚ] p y + p y ⊗ₜ[ℚ] p x

noncomputable def squareTensor (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u y v : V) :
    PointTensor V × PointTensor V :=
  (pairTensor (positivePoint G) x y - pairTensor (positivePoint G) u v,
    pairTensor (negativePoint G) x y - pairTensor (negativePoint G) u v)

def squareTensors (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Set (PointTensor V × PointTensor V) :=
  {T | ∃ x u y v, circuit G x u y v ∧ squareTensor G x u y v = T}

lemma form_impulse (p : V → V → ℚ) (x y u v : V) :
    formTensor p (impulse x y u v) = pairTensor p x y - pairTensor p u v := by
  have s (i j : V) : formTensor p (Matrix.single i j 1) = p i ⊗ₜ[ℚ] p j := by
    change (∑ a, ∑ b, Matrix.single i j (1 : ℚ) a b • (p a ⊗ₜ[ℚ] p b)) = _
    rw [sum_eq_single i,sum_eq_single j]
    · simp
    · intro b _ n
      simp [n.symm]
    · simp
    · intro a _ n
      exact sum_eq_zero fun b _ => by simp [n.symm]
    · simp
  simp only [impulse,map_sub,map_add,s,pairTensor]
  abel

lemma block_impulse (x y u v : V) :
    blockTensor G (impulse x y u v) = squareTensor G x u y v :=
  Prod.ext (form_impulse _ x y u v) (form_impulse _ x y u v)

lemma sign_span (h : G.IsSRGWith 99 14 1 2) :
    signs G = Submodule.span ℚ {X | ∃ x u y v, circuit G x u y v ∧ impulse x y u v = X} := by
  apply le_antisymm
  · intro X p
    rw [← (sign_proj h).map_id X p,matrix_eq_sum_single X]
    simp only [map_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have s : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℚ) := by
      rw [smul_single,smul_eq_mul,mul_one]
    rw [s,map_smul]
    apply Submodule.smul_mem
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨a,b,q⟩ := circuit_of_across h m
      have e : signProjection G (Matrix.single i j 1) = (1/4 : ℚ) • impulse i j a b := by
        rw [← impulse_projection h q,smul_smul]
        norm_num
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,a,j,b,q,rfl⟩)
    have z : signProjection G (Matrix.single i j 1) = 0 := by
      ext a b
      rw [sign_apply,Matrix.zero_apply]
      split_ifs with n
      · obtain ⟨c,d,q⟩ := circuit_of_across h n
        have w (r s : V) (k : s ∈ Diagonal.across G r) : Matrix.single i j (1 : ℚ) r s = 0 :=
          Matrix.single_apply_of_ne _ _ _ _ _ fun t => m (t.1 ▸ t.2 ▸ k)
        have o : signProjection G (Matrix.single i j 1) a b = 0 := by
          rw [sign_circuit h _ q,w a b n,w b a,w c d,w d c]
          · norm_num
          all_goals rw [Diagonal.mem_across] at n ⊢
          · exact ⟨q.2.1.symm,fun k => q.rot.missing h k.symm⟩
          · exact ⟨q.2.1,q.rot.missing h⟩
          · exact ⟨n.1.symm,fun k => n.2 k.symm⟩
        rwa [sign_apply,ite_eq_left n] at o
      rfl
    rw [z]
    exact Submodule.zero_mem _
  rw [Submodule.span_le]
  rintro _ ⟨x,u,y,v,q,rfl⟩
  rw [← impulse_projection h q]
  exact (signs G).smul_mem _ ((sign_proj h).map_mem _)

theorem square_tensor_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (Submodule.span ℚ (squareTensors G)) +
      Module.finrank ℚ (squareSpace G) = 2079 := by
  have t := restrict_rank (signs G) (blockTensor G)
  rw [square_relations h,signs_dimension h] at t
  have e : (signs G).map (blockTensor G) = Submodule.span ℚ (squareTensors G) := by
    rw [sign_span h,Submodule.map_span]
    congr 1
    ext T
    constructor
    · rintro ⟨_,⟨x,u,y,v,q,rfl⟩,rfl⟩
      exact ⟨x,u,y,v,q,(block_impulse x y u v).symm⟩
    · rintro ⟨x,u,y,v,q,rfl⟩
      exact ⟨_,⟨x,u,y,v,q,rfl⟩,block_impulse x y u v⟩
  rwa [e] at t

theorem square_tensor_target (h : G.IsSRGWith 99 14 1 2) (c : ℕ) (b : c ≤ 2079) :
    c ≤ Module.finrank ℚ (squareSpace G) ↔
      Module.finrank ℚ (Submodule.span ℚ (squareTensors G)) ≤ 2079 - c := by
  have t := square_tensor_rank h
  omega

theorem square_tensor_bound (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (Submodule.span ℚ (squareTensors G)) ≤ 1790 :=
  (square_tensor_target h 289 (by norm_num)).mp (square_lower_nine h)

end Conway99.Correspondence
