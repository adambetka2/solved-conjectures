module

public import Conway99.BalancedLaplacian

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

lemma edge_orthogonal (h : G.IsSRGWith 99 14 1 2) (p : X ∈ positiveBlock G)
    (t : X ∈ LinearMap.ker (pairing (edgeForms G))) (a : G.Adj x y) :
    2 * X x y = X x x + X y y := by
  have v := laplace_pair_mem a
  have m : positiveProjector G (laplacePair x y) ∈ edgeForms G := ⟨_,v,rfl⟩
  have q : (X * positiveProjector G (laplacePair x y)).trace = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp t) ⟨_,m⟩
  rw [edge_form_pair h p v.1.1,trace_mul_comm,laplacePair,Matrix.sub_mul,Matrix.sub_mul,
    Matrix.add_mul,trace_sub,trace_sub,trace_add,trace_single_mul,trace_single_mul,
    trace_single_mul,trace_single_mul,one_smul,one_smul,one_smul,one_smul,
    (positive_iff_block.mp p).1.apply x y] at q
  linarith

lemma eight_inverse (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ)
    (a : A *ᵥ f + (8 : ℚ) • f = 0) : f = 0 := by
  let B := (1/22 : ℚ) • projOne V + (1/11 : ℚ) • E + (1/4 : ℚ) • F
  have d : B * A + (8 : ℚ) • B = 1 := by
    unfold B
    rw [Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
      projOne_mul_adjMatrix h,projE_mul_adjMatrix h,projF_mul_adjMatrix h,
      ← projOne_add_projE_add_projF (G := G)]
    module
  have b := congrArg (fun v => B *ᵥ v) a
  rwa [mulVec_add,mulVec_mulVec,mulVec_smul,← smul_mulVec,← add_mulVec,d,
    one_mulVec,mulVec_zero] at b

lemma edge_form_diagonal (h : G.IsSRGWith 99 14 1 2) (p : X ∈ positiveBlock G)
    (t : X ∈ LinearMap.ker (pairing (edgeForms G))) : ∀ i, X i i = 0 := by
  suffices d : X.diag = 0 from fun i => congrFun d i
  apply eight_inverse h
  funext i
  have k : ∑ j ∈ G.neighborFinset i, 2 * X i j =
      ∑ j ∈ G.neighborFinset i, (X i i + X j j) :=
    sum_congr rfl fun j m => edge_orthogonal h p t (by simpa using m)
  have f := congrArg (fun Y => Y i i) (positive_iff_block.mp p).2
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,Matrix.smul_apply,smul_eq_mul] at f
  rw [← mul_sum,f,sum_add_distrib,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree,
    h.regular i] at k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    _root_.SimpleGraph.adjMatrix_mulVec_apply,Matrix.diag_apply]
  norm_num at k
  linarith

theorem positive_far_orthogonal (h : G.IsSRGWith 99 14 1 2) :
    farMode G 3 = positiveBlock G ⊓ LinearMap.ker (pairing (edgeForms G)) := by
  refine le_antisymm ?_ ?_
  · intro X p
    obtain ⟨s,d,a,f⟩ := far_mode_iff.mp p
    have e := positive_iff_block.mpr ⟨s,f⟩
    refine ⟨e,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    rintro ⟨_,⟨Y,y,rfl⟩⟩
    change (X * positiveProjector G Y).trace = 0
    rw [edge_form_pair h e y.1.1,vanishing_pair d a y.1]
  rintro X ⟨p,t⟩
  obtain ⟨s,f⟩ := positive_iff_block.mp p
  have d := edge_form_diagonal h p t
  refine far_mode_iff.mpr ⟨s,d,?_,f⟩
  intro i j e
  have b := edge_orthogonal h p t e
  rw [d,d] at b
  linarith

theorem positive_far_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (farMode G 3) = 792 + Module.finrank ℚ (edgeKernel G) := by
  have i : edgeForms G ≤ positiveBlock G := by
    rintro _ ⟨X,_,rfl⟩
    exact (positive_projection h).map_mem X
  have a := trace_complement_dim i (show positiveBlock G ≤ symSpace V from inf_le_left)
  rw [← positive_far_orthogonal h,positive_block_rank h] at a
  have b := edge_form_rank h
  omega

end Conway99.Correspondence
