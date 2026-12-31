module

public import Conway99.ResidueSections

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {R W B : Matrix V V 𝔽} {z : V}

local notation "D₇" => residueArcs G

local notation "W₇" => residueWedge (residueOverlap G)
local notation "L₇" => LinearMap.mulRight 𝔽 (PrismRank.seidel G)

local notation "J₇" => residueRestrictions G

lemma residue_opposite_column {Y : Matrix V V ℚ} (h : G.IsSRGWith 99 14 1 2)
    (a : Y.IsSymm) (b : shift G Y = 0) (i j : V) :
    Y i j + 2 * ∑ k ∈ G.neighborFinset j, Y i k - ∑ k, Y i k =
      -(Y j i + 2 * ∑ k ∈ G.neighborFinset i, Y j k - ∑ k, Y j k) := by
  have t (r : V) : ∑ k, Y r k = 0 := by
    have d := congrArg (fun M => M r r) (shift_centered h b)
    simpa only [Matrix.mul_apply,TriangleForest.onesMatrix,Matrix.of_apply,mul_one,Matrix.zero_apply] using d
  have z := congrArg (fun M => M i j) b
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj a,
    _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
    Matrix.zero_apply] at z
  rw [t,t,a.apply i j]
  linear_combination 2 * z

lemma residue_extended_skew (h : G.IsSRGWith 99 14 1 2) {Y : Matrix V V ℚ}
    (a : Y.IsSymm) (b : shift G Y = 0) (f : V × V → ℤ)
    (e : ∀ i j, Y i j = (f (i,j) : ℚ)) (d : ∀ i j, (f (i,j) : 𝔽) = X i j) :
    (X * S₇)ᵀ = -(X * S₇) := by
  ext i j
  have t := residue_opposite_column h a b j i
  simp only [e] at t
  have r : f (j,i) + 2 * ∑ k ∈ G.neighborFinset i, f (j,k) - ∑ k, f (j,k) =
      -(f (i,j) + 2 * ∑ k ∈ G.neighborFinset j, f (i,k) - ∑ k, f (i,k)) := by
    exact_mod_cast t
  have c := congrArg (Int.cast : ℤ → 𝔽) r
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_sum,
    Int.cast_ofNat,d] at c
  rw [transpose_apply,Matrix.neg_apply,residue_load_seidel,residue_load_seidel,
    _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
  exact c

theorem residue_extended_law (h : G.IsSRGWith 99 14 1 2) (p : X ∈ residueExtended G) :
    X.IsSymm ∧ (∀ i, X i i = 0) ∧ (X * S₇)ᵀ = -(X * S₇) ∧
    ∀ ⦃i j k l⦄, circuit G i j k l → X i k = -X j l := by
  obtain ⟨w,⟨f,⟨Y,m,b⟩,c⟩,rfl⟩ := p
  have e (i j : V) : Y i j = (f (i,j) : ℚ) := congrFun b (i,j)
  have d (i j : V) : (f (i,j) : 𝔽) = residueUnflat V w i j := c (i,j)
  obtain ⟨s,a,t,r⟩ := residue_extension_law h m
  refine ⟨?_,?_,residue_extended_skew h s t f e d,?_⟩
  · ext i j
    have q := s.apply i j
    rw [e,e] at q
    have h' : f (j,i) = f (i,j) := by exact_mod_cast q
    change residueUnflat V w j i = residueUnflat V w i j
    rw [← d,← d,h']
  · intro i
    have q := a i
    rw [e] at q
    have h' : f (i,i) = 0 := by exact_mod_cast q
    change residueUnflat V w i i = 0
    rw [← d,h',Int.cast_zero]
  intro i j k l q
  have u := r q
  rw [e,e] at u
  have h' : f (i,k) = -f (j,l) := by exact_mod_cast u
  change residueUnflat V w i k = -residueUnflat V w j l
  rw [← d,← d,h',Int.cast_neg]

lemma residue_product_wedge (h : G.IsSRGWith 99 14 1 2)
    (s : (X * S₇)ᵀ = -(X * S₇)) : X * S₇ ∈ W₇ := by
  refine ⟨s,fun i => ?_⟩
  have a : (X * S₇) i ∈ U₇ := by
    rw [residue_overlap_eq h]
    refine ⟨X i,?_⟩
    rw [Matrix.mulVecLin_apply,← PrismRank.seidel_symm G,Matrix.mulVec_transpose,
      PrismRank.seidel_symm]
    rfl
  have b : (fun j => (X * S₇) j i) = -(X * S₇) i :=
    funext fun j => congrArg (fun M => M i j) s
  rw [b]
  exact (U₇).neg_mem a

end Conway99.Correspondence
