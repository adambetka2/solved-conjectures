module

public import Conway99.BalancedColoring

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y z u v t : V} {f : V → ℚ} {r c : ℚ}

open Rigidity

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

variable {X Y : Matrix V V ℚ}

lemma test_pair (p : X ∈ squareTests G) (q : Y ∈ signs G ⊔ mixed G) :
    (X * Y).trace = 0 :=
  LinearMap.congr_fun (show pairing (signs G ⊔ mixed G) X = 0 from p.2) ⟨Y,q⟩

lemma test_diagonals (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareTests G)
    (e : circuit G x u y v) : X x y = X u v := by
  refine zero_projection_equal h p.1 ?_ e
  have a : Opposed G (P X) := (sign_proj h).map_mem X
  apply eq_zero_of_trace_squares
  rw [a.symm.eq,sign_test h a]
  exact test_pair p (Submodule.mem_sup_left a)

lemma test_block (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareTests G) :
    F * X * E = 0 := by
  have d : X.IsSymm := p.1
  have t (Z : Matrix V V ℚ) : (X * Zᵀ).trace = (X * Z).trace := by
    rw [← trace_transpose (X * Zᵀ),transpose_mul,transpose_transpose,d.eq,trace_mul_comm]
  ext i j
  have a := test_pair p (Submodule.mem_sup_right (cross_mem h (Matrix.single j i 1)))
  rw [cross_apply,Matrix.mul_add,trace_add,t,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm _ (projF G),← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm _ (Matrix.single j i _),trace_single_mul,one_smul] at a
  rw [Matrix.zero_apply]
  linarith

omit [Fintype V] [DecidableEq V] in
lemma outer_zero {g : V → ℚ} (p : vecMulVec f g = 0) : f = 0 ∨ g = 0 := by
  by_contra! n
  obtain ⟨i,a⟩ := Function.ne_iff.mp n.1
  obtain ⟨j,b⟩ := Function.ne_iff.mp n.2
  exact mul_ne_zero (show f i ≠ 0 from a) (show g j ≠ 0 from b)
    (congrArg (fun M => M i j) p)

lemma test_affine (h : G.IsSRGWith 99 14 1 2) (p : vecMulVec f f ∈ squareTests G) :
    ∃ r c, affineLaw G f r c ∧ (r = 3 ∨ r = -4) := by
  have a := test_block h p
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.mulVec_transpose,projE_transpose] at a
  have jj (i : V) : (J *ᵥ f) i = ∑ j, f j := by simp [Matrix.mulVec,dotProduct,onesMatrix]
  rcases outer_zero a with t | t
  · refine ⟨3,(∑ j, f j)/9,?_,Or.inl rfl⟩
    intro i
    have v := congrFun t i
    simp only [projF,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,jj,
      _root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.zero_apply] at v
    linarith
  · refine ⟨-4,2*(∑ j, f j)/11,?_,Or.inr rfl⟩
    intro i
    have v := congrFun t i
    simp only [projE,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,jj,
      _root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.zero_apply] at v
    linarith
lemma grids_all_tests (h : G.IsSRGWith 99 14 1 2) : gridTests G ≤ squareTests G := by
  intro X p
  refine ⟨grid_tests_symm p,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨Z,z⟩
  change (X * Z).trace = 0
  obtain ⟨Y,y,T,t,rfl⟩ := Submodule.mem_sup.mp p
  rw [trace_mul_comm,Matrix.mul_add,trace_add,perpendicular h z y,grid_perpendicular h z t,add_zero]

lemma vector_in_grids (p : (∃ c : ℚ, ∀ i, f i = c) ∨
    ∃ S ∈ Diagonal.grids G, ∃ c : ℚ, f = c • marker S) :
    vecMulVec f f ∈ gridTests G := by
  rcases p with ⟨c,a⟩ | ⟨T,g,c,rfl⟩
  · have e : vecMulVec f f = (c*c) • J := by
      ext i j
      simp [vecMulVec_apply,a,onesMatrix]
    rw [e]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
  · have e : vecMulVec (c • marker T) (c • marker T) = (c*c) • gridMatrix T := by
      ext i j
      simp only [vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,sign_mask]
      ring
    rw [e]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨T,g,rfl⟩))

theorem single_vector_iff (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    vecMulVec f f ∈ squareTests G ↔
      (∃ c : ℚ, ∀ i, f i = c) ∨ ∃ S ∈ Diagonal.grids G, ∃ c : ℚ, f = c • marker S := by
  refine ⟨fun w => ?_,fun p => grids_all_tests h (vector_in_grids p)⟩
  obtain ⟨r,c,q,a⟩ := test_affine h w
  have p : oppositeProduct G f := by
    intro i u j v e
    exact test_diagonals (X := vecMulVec f f) h w e
  by_cases d : vectorSites f = univ
  · exact Or.inl (full_constant h p q (fun i => site_iff.mp (by rw [d]; simp)) a)
  by_cases n : f = 0
  · exact Or.inl ⟨0,fun i => by rw [n]; rfl⟩
  exact Or.inr ⟨_,support_grid h p q d n a,c,support_marker h p q d⟩

theorem single_vector_bound : SingleVectorBound := by
  intro V _ _ G _ h
  exact single_vector_iff h

def vectorSpan (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  Submodule.span ℚ {X : Matrix V V ℚ | ∃ f : V → ℚ, vecMulVec f f = X ∧ X ∈ squareTests G}

theorem vector_test_span (h : G.IsSRGWith 99 14 1 2) :
    tests G ⊔ vectorSpan G = gridTests G := by
  refine le_antisymm (sup_le le_sup_left (Submodule.span_le.mpr ?_))
    (sup_le le_sup_left (le_trans (Submodule.span_le.mpr ?_) le_sup_right))
  · rintro _ ⟨f,rfl,p⟩
    exact vector_in_grids ((single_vector_iff h f).mp p)
  · rintro _ ⟨T,g,rfl⟩
    refine Submodule.subset_span ⟨marker T,rfl,grids_all_tests h (Submodule.mem_sup_right ?_)⟩
    exact Submodule.subset_span ⟨T,g,rfl⟩

end Conway99.Correspondence
