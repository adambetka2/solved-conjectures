module

public import Conway99.BalancedMatching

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

theorem centered_close_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (centeredClose G) = 693 := by
  have t := restrict_rank (closeSpace G) (loads V)
  have f : (closeSpace G).map (loads V) = ⊤ := by
    refine eq_top_iff.mpr (fun x _ => ⟨diagonal x,⟨?_,?_⟩,?_⟩)
    · exact Matrix.isSymm_diagonal _
    · intro i j n _
      exact diagonal_apply_ne _ n
    funext i
    simp [loads_apply,diagonal_apply]
  rw [close_dimension h,f,finrank_top,Module.finrank_pi,h.card] at t
  unfold centeredClose
  omega

lemma shift_blocks (s : X.IsSymm) (a : X * J = 0) :
    L X = (7 : ℚ) • (E * X * E) - (7 : ℚ) • (F * X * F) := by
  have d := congrArg transpose a
  rw [transpose_mul,onesMatrix_transpose,s.eq,transpose_zero] at d
  simp only [projE,projF,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,d,Matrix.zero_mul,
    Matrix.mul_zero,Matrix.mul_assoc A X J,a,shift_apply]
  module

lemma positive_shift (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    E * L X * E = (7 : ℚ) • (E * X * E) := by
  rw [shift_apply,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc,projE_mul_adjMatrix h,
    ← Matrix.mul_assoc,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc _ A,
    adjMatrix_mul_projE h,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  module

lemma negative_sandwich (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    F * X * F * A = (-4 : ℚ) • (F * X * F) := by
  rw [Matrix.mul_assoc,projF_mul_adjMatrix h,Matrix.mul_smul]

theorem edge_form_kernel (h : G.IsSRGWith 99 14 1 2) :
    centeredClose G ⊓ LinearMap.ker (positiveProjector G) = edgeKernel G := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨z,k⟩
    obtain ⟨p,a⟩ := centered_close_iff.mp z
    refine ⟨p,LinearMap.mem_ker.mpr (negative_shift_zero h p ?_)⟩
    have d := LinearMap.mem_ker.mp k
    rw [positive_projector p.1] at d
    rw [shift_blocks p.1 a,d,smul_zero,zero_sub,Matrix.neg_mul,Matrix.smul_mul,
      negative_sandwich h,smul_neg,smul_comm]
  rintro X ⟨z,k⟩
  have t : L X = 0 := k
  refine ⟨centered_close_iff.mpr ⟨z,shift_centered h t⟩,LinearMap.mem_ker.mpr ?_⟩
  have d := positive_shift h X
  rw [t,Matrix.mul_zero,Matrix.zero_mul,eq_comm,smul_eq_zero] at d
  rw [positive_projector z.1]
  exact d.resolve_left (by norm_num)

theorem edge_form_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (edgeForms G) + Module.finrank ℚ (edgeKernel G) = 693 := by
  have a := restrict_rank (centeredClose G) (positiveProjector G)
  rwa [centered_close_rank h,edge_form_kernel h] at a

def laplacePair (x y : V) : Matrix V V ℚ :=
  Matrix.single x x 1 + Matrix.single y y 1 - Matrix.single x y 1 - Matrix.single y x 1

omit [DecidableRel G.Adj] in
lemma laplace_pair_mem (e : G.Adj x y) : laplacePair x y ∈ centeredClose G := by
  refine ⟨⟨?_,?_⟩,LinearMap.mem_ker.mpr ?_⟩
  · rw [Matrix.IsSymm,laplacePair,transpose_sub,transpose_sub,transpose_add,transpose_single,
      transpose_single,transpose_single,transpose_single]
    abel
  · intro i j n v
    have a (k : V) : ¬(k = i ∧ k = j) := by rintro ⟨rfl,rfl⟩; exact n rfl
    have b : ¬(x = i ∧ y = j) := by rintro ⟨rfl,rfl⟩; exact v e
    have c : ¬(y = i ∧ x = j) := by rintro ⟨rfl,rfl⟩; exact v e.symm
    simp [laplacePair,a,b,c]
  funext i
  simp [laplacePair,loads,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.single_mulVec]

lemma edge_form_pair (h : G.IsSRGWith 99 14 1 2) (p : X ∈ positiveBlock G)
    (s : Y.IsSymm) : (X * positiveProjector G Y).trace = (X * Y).trace := by
  obtain ⟨a,b⟩ := positive_fix h p
  rw [positive_projector s,← Matrix.mul_assoc,← Matrix.mul_assoc,a,trace_mul_cycle,b]

end Conway99.Correspondence
