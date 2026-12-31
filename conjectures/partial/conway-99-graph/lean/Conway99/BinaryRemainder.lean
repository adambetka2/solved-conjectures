module

public import Conway99.BlockTests
public import Conway99.ParityRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V (ZMod 2)}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)

def binaryRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {X | X.IsSymm ∧ X * G.adjMatrix (ZMod 2) = X ∧
    ∀ x u y v, circuit G x u y v → X x y = X u v}
  zero_mem' := ⟨isSymm_zero,Matrix.zero_mul _,fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨a,b,c⟩ ⟨a',b',c'⟩
    exact ⟨a.add a',by rw [Matrix.add_mul,b,b'],
      fun x u y v k => by rw [Matrix.add_apply,Matrix.add_apply,c x u y v k,c' x u y v k]⟩
  smul_mem' := by
    rintro r X ⟨a,b,c⟩
    exact ⟨a.smul r,by rw [Matrix.smul_mul,b],
      fun x u y v k => by rw [Matrix.smul_apply,Matrix.smul_apply,c x u y v k]⟩

def diagonalMap (V : Type*) : Matrix V V (ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun X i := X i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def alternatingRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule (ZMod 2) (Matrix V V (ZMod 2)) :=
  binaryRemainder G ⊓ LinearMap.ker (diagonalMap V)

omit [DecidableEq V] in
lemma alternating_iff : X ∈ alternatingRemainder G ↔ X.IsSymm ∧ (∀ i, X i i = 0) ∧ X * A = X ∧
    ∀ x u y v, circuit G x u y v → X x y = X u v :=
  ⟨fun p => ⟨p.1.1,congrFun (LinearMap.mem_ker.mp p.2),p.1.2⟩,
    fun p => ⟨⟨p.1,p.2.2⟩,LinearMap.mem_ker.mpr (funext p.2.1)⟩⟩

omit [DecidableEq V] in
lemma left_fixed (p : X ∈ binaryRemainder G) : A * X = X := by
  have a := congrArg transpose p.2.1
  rwa [transpose_mul,_root_.SimpleGraph.transpose_adjMatrix,p.1.eq] at a

omit [Fintype V] [DecidableEq V] in
lemma symmetric_total (s : X.IsSymm) (N : Finset V) :
    ∑ i ∈ N, ∑ j ∈ N, X i j = ∑ i ∈ N, X i i := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | insert a N m k =>
    have r : ∑ i ∈ N, X i a = ∑ i ∈ N, X a i := sum_congr rfl fun i _ => s.apply a i
    simp only [sum_insert m,sum_add_distrib]
    rw [k,r,add_assoc,← add_assoc (∑ i ∈ N, X a i),two_same,zero_add]

omit [DecidableEq V] in
lemma diagonal_image (p : X ∈ binaryRemainder G) : diagonalMap V X ∈ binaryImage G := by
  refine ⟨diagonalMap V X,?_⟩
  funext i
  have a : X i i = (A * X * A) i i := by rw [left_fixed p,p.2.1]
  have b : (A * X * A) i i = ∑ j ∈ G.neighborFinset i, ∑ k ∈ G.neighborFinset i, X k j := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_congr rfl fun j _ => _root_.SimpleGraph.adjMatrix_mul_apply _ _ _ _
  change (A *ᵥ diagonalMap V X) i = X i i
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,a,b,sum_comm,symmetric_total p.1]
  rfl

lemma binary_remainder_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (binaryRemainder G) ≤ 54 + finrank 𝔽 (alternatingRemainder G) := by
  have a := image_dimension (binaryRemainder G) (diagonalMap V)
  have b : (binaryRemainder G).map (diagonalMap V) ≤ binaryImage G := by
    rintro _ ⟨X,p,rfl⟩
    exact diagonal_image p
  have c := Submodule.finrank_mono b
  rw [finrank_binaryImage h] at c
  change _ + finrank 𝔽 (alternatingRemainder G) = _ at a
  omega

theorem remainder_binary (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (blockRemainder G ⊥) ≤ 54 + finrank 𝔽 (alternatingRemainder G) := by
  refine le_trans ?_ (binary_remainder_dimension h)
  let q : Matrix V V ℚ ≃ₗ[ℚ] (V × V → ℚ) := (LinearEquiv.curry ℚ ℚ V V).symm
  let r : Matrix V V 𝔽 ≃ₗ[𝔽] (V × V → 𝔽) := (LinearEquiv.curry 𝔽 𝔽 V V).symm
  rw [← LinearEquiv.finrank_map_eq q (blockRemainder G ⊥),
    ← LinearEquiv.finrank_map_eq r (binaryRemainder G)]
  refine reduction_dimension 2 _ _ fun x m => ?_
  obtain ⟨X,p,e⟩ := m
  obtain ⟨s,t,c⟩ := (single_block_iff h).mp p
  have v (i j : V) : X i j = (x (i,j) : ℚ) := congrFun e (i,j)
  refine ⟨Matrix.of fun i j => (x (i,j) : 𝔽),⟨?_,?_,fun i a j b k => ?_⟩,rfl⟩
  · ext i j
    have k := s.apply i j
    rw [v,v] at k
    have k' : x (j,i) = x (i,j) := by exact_mod_cast k
    change (x (j,i) : 𝔽) = x (i,j)
    rw [k']
  · ext i j
    have k := congrFun (congrFun t i) j
    rw [_root_.SimpleGraph.mul_adjMatrix_apply,Matrix.smul_apply,smul_eq_mul] at k
    simp only [v] at k
    have k' : ∑ z ∈ G.neighborFinset j, x (i,z) = 3 * x (i,j) := by exact_mod_cast k
    have k'' := congrArg (Int.cast : ℤ → 𝔽) k'
    push_cast at k''
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    change ∑ z ∈ G.neighborFinset j, (x (i,z) : 𝔽) = x (i,j)
    rw [k'',show (3 : 𝔽) = 1 by decide,one_mul]
  · have k' := c k
    rw [v,v] at k'
    have k'' : x (i,j) = x (a,b) := by exact_mod_cast k'
    change (x (i,j) : 𝔽) = x (a,b)
    rw [k'']

theorem binary_ceiling (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) ≤ 648 + finrank 𝔽 (alternatingRemainder G) := by
  have a := single_block_bound h
  have b := remainder_binary h
  omega

theorem adjacency_alternating (h : G.IsSRGWith 99 14 1 2) : A ∈ alternatingRemainder G := by
  refine alternating_iff.mpr ⟨_root_.SimpleGraph.isSymm_adjMatrix G,fun i => by simp,
    binaryAdj_sq h,fun x u y v k => ?_⟩
  rw [_root_.SimpleGraph.adjMatrix_apply,_root_.SimpleGraph.adjMatrix_apply,
    ite_eq_right (k.missing h),ite_eq_right (k.rot.missing h)]

section Products

variable {U : Submodule (ZMod 2) (Matrix V V (ZMod 2))}

omit [DecidableEq V] in
lemma products_commute (l : ∀ X ∈ U, X * X = X) (p : X ∈ U) (q : Y ∈ U) : X * Y = Y * X := by
  have a := l _ (U.add_mem p q)
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,l X p,l Y q] at a
  have b : X * Y + Y * X = 0 := by
    have c : X + X * Y + (Y * X + Y) = X + Y + (X * Y + Y * X) := by abel
    rw [c] at a
    exact left_eq_add.mp a.symm
  ext i j
  exact CharTwo.add_eq_zero.mp (congrFun (congrFun b i) j)

def orbitMap (v : V → ZMod 2) : Matrix V V (ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun X := X *ᵥ v
  map_add' X Y := Matrix.add_mulVec X Y v
  map_smul' c X := Matrix.smul_mulVec c X v

omit [DecidableEq V] in
lemma separating_vector (l : ∀ X ∈ U, X * X = X) :
    ∃ v : V → 𝔽, U ⊓ LinearMap.ker (orbitMap v) = ⊥ := by
  have key : ∀ n : ℕ, ∀ v : V → 𝔽, finrank 𝔽 ↥(U ⊓ LinearMap.ker (orbitMap v)) = n →
      ∃ w : V → 𝔽, U ⊓ LinearMap.ker (orbitMap w) = ⊥ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n k =>
      intro v e
      by_cases z : U ⊓ LinearMap.ker (orbitMap v) = ⊥
      · exact ⟨v,z⟩
      obtain ⟨X,⟨p,q⟩,o⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
      have q' : X *ᵥ v = 0 := LinearMap.mem_ker.mp q
      obtain ⟨w,t⟩ : ∃ w : V → 𝔽, X *ᵥ w ≠ 0 := by
        by_contra c
        push Not at c
        classical
        refine o (Matrix.ext fun i j => ?_)
        have d := congrFun (c (Pi.single j 1)) i
        rwa [mulVec_single_one] at d
      have s : U ⊓ LinearMap.ker (orbitMap (v + X *ᵥ w)) < U ⊓ LinearMap.ker (orbitMap v) := by
        refine lt_of_le_of_ne ?_ fun c => ?_
        · rintro Y ⟨a,b⟩
          have b' : Y *ᵥ v + (Y * X) *ᵥ w = 0 := by
            have d : Y *ᵥ (v + X *ᵥ w) = 0 := LinearMap.mem_ker.mp b
            rwa [mulVec_add,mulVec_mulVec] at d
          have f : X *ᵥ (Y *ᵥ v) = 0 := by
            rw [mulVec_mulVec,products_commute l p a,← mulVec_mulVec,q',mulVec_zero]
          have g := congrArg (fun u => X *ᵥ u) b'
          simp only [mulVec_add,mulVec_zero] at g
          rw [f,zero_add,mulVec_mulVec,← Matrix.mul_assoc,products_commute l p a,
            Matrix.mul_assoc,l X p] at g
          rw [g,add_zero] at b'
          exact ⟨a,LinearMap.mem_ker.mpr b'⟩
        · have d : X ∈ U ⊓ LinearMap.ker (orbitMap (v + X *ᵥ w)) := by rw [c]; exact ⟨p,q⟩
          have f : X *ᵥ (v + X *ᵥ w) = 0 := LinearMap.mem_ker.mp d.2
          rw [mulVec_add,q',zero_add,mulVec_mulVec,l X p] at f
          exact t f
      exact k _ (e ▸ Submodule.finrank_lt_finrank_of_lt s) _ rfl
  exact key _ 0 rfl

end Products

def dotForm (V : Type*) [Fintype V] : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) dotProduct (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _)
    (fun _ _ _ => dotProduct_smul _ _ _)

theorem idempotent_dimension (h : G.IsSRGWith 99 14 1 2)
    (l : ∀ X ∈ alternatingRemainder G, X * X = X) :
    finrank 𝔽 (alternatingRemainder G) ≤ 27 := by
  obtain ⟨v,z⟩ := separating_vector l
  let L := (alternatingRemainder G).map (orbitMap v)
  have a := image_dimension (alternatingRemainder G) (orbitMap v)
  rw [z,finrank_bot,add_zero] at a
  change finrank 𝔽 L = _ at a
  have b : L ≤ binaryImage G := by
    rintro _ ⟨X,p,rfl⟩
    exact ⟨X *ᵥ v,by
      change A *ᵥ (X *ᵥ v) = X *ᵥ v
      rw [mulVec_mulVec,left_fixed p.1]⟩
  have c : ∀ x ∈ L, ∀ y ∈ L, dotForm V x y = 0 := by
    rintro _ ⟨X,p,rfl⟩ _ ⟨Y,q,rfl⟩
    change (X *ᵥ v) ⬝ᵥ (Y *ᵥ v) = 0
    have k := products_commute l p q
    have t (M : Matrix V V 𝔽) (s : M.IsSymm) (x y : V → 𝔽) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
      rw [dotProduct_mulVec,← mulVec_transpose,s.eq]
    have m : (X * Y) *ᵥ v ∈ binaryImage G := ⟨(X * Y) *ᵥ v,by
      change A *ᵥ ((X * Y) *ᵥ v) = _
      rw [mulVec_mulVec,← Matrix.mul_assoc,left_fixed p.1]⟩
    have n := dotProduct_self_eq_zero_of_mem_binaryImage h m
    have s : (X * Y).IsSymm := by
      change (X * Y)ᵀ = X * Y
      rw [transpose_mul,q.1.1.eq,p.1.1.eq,k]
    rw [t _ s,mulVec_mulVec,show X * Y * (X * Y) = X * Y by
      calc X * Y * (X * Y) = X * (Y * X) * Y := by simp only [Matrix.mul_assoc]
        _ = X * X * (Y * Y) := by rw [← k]; simp only [Matrix.mul_assoc]
        _ = X * Y := by rw [l X p,l Y q]] at n
    rw [t _ p.1.1,mulVec_mulVec,n]
  have d := annihilator_dimension (binaryImage G) L L (dotForm V) b c
  have e : L ⊓ LinearMap.ker (LinearMap.lcomp 𝔽 𝔽 (binaryImage G).subtype ∘ₗ dotForm V) = ⊥ := by
    refine bot_unique fun x m => (Submodule.mem_bot 𝔽).mpr ?_
    exact binaryImage_form_nondegenerate h (b m.1) fun y n =>
      LinearMap.congr_fun (LinearMap.mem_ker.mp m.2) ⟨y,n⟩
  rw [e,finrank_bot,finrank_binaryImage h] at d
  omega

theorem idempotent_ceiling (h : G.IsSRGWith 99 14 1 2)
    (l : ∀ X ∈ alternatingRemainder G, X * X = X) : finrank ℚ (squareSpace G) ≤ 675 := by
  have a := binary_ceiling h
  have b := idempotent_dimension h l
  omega

end Conway99.Correspondence
