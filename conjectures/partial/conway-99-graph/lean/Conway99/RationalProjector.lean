module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section
set_option autoImplicit false

namespace Conway99.TriangleForest

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

def onesMatrix (V : Type*) : Matrix V V ℚ :=
  Matrix.of fun _ _ => 1

def onesVec (V : Type*) : V → ℚ :=
  fun _ => 1

def eigenspaceE (G : SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (V → ℚ) :=
  LinearMap.ker (G.adjMatrix ℚ - (3 : ℚ) • (1 : Matrix V V ℚ)).mulVecLin

def eigenspaceF (G : SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (V → ℚ) :=
  LinearMap.ker (G.adjMatrix ℚ + (4 : ℚ) • (1 : Matrix V V ℚ)).mulVecLin

def eigenspaceD (G : SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (V → ℚ) :=
  Submodule.span ℚ {onesVec V} ⊔ eigenspaceF G

def projE (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (1 / 7 : ℚ) • (G.adjMatrix ℚ + (4 : ℚ) • (1 : Matrix V V ℚ) - (2 / 11 : ℚ) • onesMatrix V)

def projOne (V : Type*) : Matrix V V ℚ :=
  (1 / 99 : ℚ) • onesMatrix V

def projF (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (1 / 7 : ℚ) • ((3 : ℚ) • (1 : Matrix V V ℚ) - G.adjMatrix ℚ + (1 / 9 : ℚ) • onesMatrix V)

section BasicDot

variable {V : Type*} [Fintype V]

lemma dotProduct_self_nonneg (v : V → ℚ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma eq_zero_of_dotProduct_self_eq_zero {v : V → ℚ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  funext i
  have h1 : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ v j * v j := fun j _ => mul_self_nonneg (v j)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp h2

lemma dotProduct_self_pos {v : V → ℚ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nonneg v) fun h => hv (eq_zero_of_dotProduct_self_eq_zero h.symm)

end BasicDot

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
lemma onesMatrix_transpose : (onesMatrix V)ᵀ = onesMatrix V := by
  ext i j
  rfl

omit [Fintype V] [DecidableEq V] in
lemma adjMatrix_transpose : (G.adjMatrix ℚ)ᵀ = G.adjMatrix ℚ := by
  ext i j
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

omit [DecidableEq V] in
lemma adjMatrix_trace : (G.adjMatrix ℚ).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, SimpleGraph.adjMatrix_apply]

omit [DecidableEq V] in
lemma onesMatrix_trace (hG : G.IsSRGWith 99 14 1 2) : (onesMatrix V).trace = 99 := by
  simp [Matrix.trace, Matrix.diag, onesMatrix, hG.card]

lemma adjMatrix_sq_rat (hG : G.IsSRGWith 99 14 1 2) :
    G.adjMatrix ℚ * G.adjMatrix ℚ =
      (12 : ℚ) • (1 : Matrix V V ℚ) - G.adjMatrix ℚ + (2 : ℚ) • onesMatrix V := by
  have hcompl : Gᶜ.adjMatrix ℚ = onesMatrix V - 1 - G.adjMatrix ℚ := by
    ext i j
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, Matrix.sub_apply,
      onesMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases he : i = j
    · subst he; simp
    · by_cases ha : G.Adj i j <;> simp [he, ha]
  have hm := hG.matrix_eq (α := ℚ)
  rw [sq, hcompl] at hm
  rw [hm]
  have h14 : (14 : ℕ) • (1 : Matrix V V ℚ) = (14 : ℚ) • (1 : Matrix V V ℚ) := by
    ext i j; simp
  have h1 : (1 : ℕ) • G.adjMatrix ℚ = (1 : ℚ) • G.adjMatrix ℚ := by
    ext i j; simp
  have h2 : (2 : ℕ) • (onesMatrix V - 1 - G.adjMatrix ℚ) =
      (2 : ℚ) • (onesMatrix V - 1 - G.adjMatrix ℚ) := by
    ext i j; simp
  rw [h14, h1, h2]
  module

omit [DecidableEq V] in
lemma adjMatrix_mul_ones (hG : G.IsSRGWith 99 14 1 2) :
    G.adjMatrix ℚ * onesMatrix V = (14 : ℚ) • onesMatrix V := by
  ext i j
  simp only [Matrix.mul_apply, onesMatrix, Matrix.of_apply, mul_one, Matrix.smul_apply,
    smul_eq_mul, SimpleGraph.adjMatrix_apply, Finset.sum_boole]
  have hdeg : (Finset.univ.filter fun k => G.Adj i k).card = 14 := by
    rw [show Finset.univ.filter (fun k => G.Adj i k) = G.neighborFinset i by ext; simp,
      SimpleGraph.card_neighborFinset_eq_degree, hG.regular i]
  exact_mod_cast hdeg

omit [DecidableEq V] in
lemma ones_mul_adjMatrix (hG : G.IsSRGWith 99 14 1 2) :
    onesMatrix V * G.adjMatrix ℚ = (14 : ℚ) • onesMatrix V := by
  have h := congrArg Matrix.transpose (adjMatrix_mul_ones hG)
  rwa [Matrix.transpose_mul, Matrix.transpose_smul, onesMatrix_transpose, adjMatrix_transpose] at h

omit [DecidableEq V] in
lemma ones_mul_ones (hG : G.IsSRGWith 99 14 1 2) :
    onesMatrix V * onesMatrix V = (99 : ℚ) • onesMatrix V := by
  ext i j
  simp [Matrix.mul_apply, onesMatrix, hG.card]

omit [Fintype V] in
lemma projE_transpose : (projE G)ᵀ = projE G := by
  unfold projE
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, adjMatrix_transpose, onesMatrix_transpose]

omit [Fintype V] [DecidableEq V] in
lemma projOne_transpose : (projOne V)ᵀ = projOne V := by
  unfold projOne
  rw [Matrix.transpose_smul, onesMatrix_transpose]

omit [Fintype V] in
lemma projF_transpose : (projF G)ᵀ = projF G := by
  unfold projF
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, adjMatrix_transpose, onesMatrix_transpose]

omit [Fintype V] in
lemma projOne_add_projE_add_projF : projOne V + projE G + projF G = 1 := by
  unfold projOne projE projF
  module

omit [Fintype V] in
lemma one_sub_projE_eq : (1 : Matrix V V ℚ) - projE G = projOne V + projF G := by
  have h := projOne_add_projE_add_projF (G := G)
  rw [← h]
  abel

omit [Fintype V] in
lemma one_sub_projE_formula :
    (1 : Matrix V V ℚ) - projE G =
      (1 / 7 : ℚ) • ((3 : ℚ) • (1 : Matrix V V ℚ) - G.adjMatrix ℚ +
        (2 / 11 : ℚ) • onesMatrix V) := by
  unfold projE
  module

omit [DecidableEq V] in
lemma adjMatrix_mul_projOne (hG : G.IsSRGWith 99 14 1 2) :
    G.adjMatrix ℚ * projOne V = (14 : ℚ) • projOne V := by
  unfold projOne
  rw [Matrix.mul_smul, adjMatrix_mul_ones hG, smul_smul, smul_smul]
  norm_num

lemma adjMatrix_mul_projE (hG : G.IsSRGWith 99 14 1 2) :
    G.adjMatrix ℚ * projE G = (3 : ℚ) • projE G := by
  unfold projE
  simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
    adjMatrix_sq_rat hG, adjMatrix_mul_ones hG]
  module

lemma adjMatrix_mul_projF (hG : G.IsSRGWith 99 14 1 2) :
    G.adjMatrix ℚ * projF G = (-4 : ℚ) • projF G := by
  unfold projF
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    adjMatrix_sq_rat hG, adjMatrix_mul_ones hG]
  module

omit [DecidableEq V] in
lemma projOne_mul_adjMatrix (hG : G.IsSRGWith 99 14 1 2) :
    projOne V * G.adjMatrix ℚ = (14 : ℚ) • projOne V := by
  have h := congrArg Matrix.transpose (adjMatrix_mul_projOne hG)
  rwa [Matrix.transpose_mul, Matrix.transpose_smul, projOne_transpose, adjMatrix_transpose] at h

lemma projE_mul_adjMatrix (hG : G.IsSRGWith 99 14 1 2) :
    projE G * G.adjMatrix ℚ = (3 : ℚ) • projE G := by
  have h := congrArg Matrix.transpose (adjMatrix_mul_projE hG)
  rwa [Matrix.transpose_mul, Matrix.transpose_smul, projE_transpose, adjMatrix_transpose] at h

lemma projF_mul_adjMatrix (hG : G.IsSRGWith 99 14 1 2) :
    projF G * G.adjMatrix ℚ = (-4 : ℚ) • projF G := by
  have h := congrArg Matrix.transpose (adjMatrix_mul_projF hG)
  rwa [Matrix.transpose_mul, Matrix.transpose_smul, projF_transpose, adjMatrix_transpose] at h

lemma projOne_mul_projE (hG : G.IsSRGWith 99 14 1 2) : projOne V * projE G = 0 := by
  have h : (14 : ℚ) • (projOne V * projE G) = (3 : ℚ) • (projOne V * projE G) := by
    rw [← Matrix.smul_mul, ← projOne_mul_adjMatrix hG, Matrix.mul_assoc,
      adjMatrix_mul_projE hG, Matrix.mul_smul]
  have h2 : (11 : ℚ) • (projOne V * projE G) = 0 := by
    have : (11 : ℚ) • (projOne V * projE G) =
        (14 : ℚ) • (projOne V * projE G) - (3 : ℚ) • (projOne V * projE G) := by module
    rw [this, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma projOne_mul_projF (hG : G.IsSRGWith 99 14 1 2) : projOne V * projF G = 0 := by
  have h : (14 : ℚ) • (projOne V * projF G) = (-4 : ℚ) • (projOne V * projF G) := by
    rw [← Matrix.smul_mul, ← projOne_mul_adjMatrix hG, Matrix.mul_assoc,
      adjMatrix_mul_projF hG, Matrix.mul_smul]
  have h2 : (18 : ℚ) • (projOne V * projF G) = 0 := by
    have : (18 : ℚ) • (projOne V * projF G) =
        (14 : ℚ) • (projOne V * projF G) - (-4 : ℚ) • (projOne V * projF G) := by module
    rw [this, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma projE_mul_projF (hG : G.IsSRGWith 99 14 1 2) : projE G * projF G = 0 := by
  have h : (3 : ℚ) • (projE G * projF G) = (-4 : ℚ) • (projE G * projF G) := by
    rw [← Matrix.smul_mul, ← projE_mul_adjMatrix hG, Matrix.mul_assoc,
      adjMatrix_mul_projF hG, Matrix.mul_smul]
  have h2 : (7 : ℚ) • (projE G * projF G) = 0 := by
    have : (7 : ℚ) • (projE G * projF G) =
        (3 : ℚ) • (projE G * projF G) - (-4 : ℚ) • (projE G * projF G) := by module
    rw [this, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma projE_mul_projOne (hG : G.IsSRGWith 99 14 1 2) : projE G * projOne V = 0 := by
  have h := congrArg Matrix.transpose (projOne_mul_projE hG)
  rwa [Matrix.transpose_mul, projOne_transpose, projE_transpose, Matrix.transpose_zero] at h

lemma projF_mul_projOne (hG : G.IsSRGWith 99 14 1 2) : projF G * projOne V = 0 := by
  have h := congrArg Matrix.transpose (projOne_mul_projF hG)
  rwa [Matrix.transpose_mul, projOne_transpose, projF_transpose, Matrix.transpose_zero] at h

lemma projF_mul_projE (hG : G.IsSRGWith 99 14 1 2) : projF G * projE G = 0 := by
  have h := congrArg Matrix.transpose (projE_mul_projF hG)
  rwa [Matrix.transpose_mul, projE_transpose, projF_transpose, Matrix.transpose_zero] at h

omit [DecidableEq V] in
lemma projOne_mul_self (hG : G.IsSRGWith 99 14 1 2) : projOne V * projOne V = projOne V := by
  unfold projOne
  rw [Matrix.smul_mul, Matrix.mul_smul, ones_mul_ones hG, smul_smul, smul_smul]
  norm_num

lemma projE_mul_self (hG : G.IsSRGWith 99 14 1 2) : projE G * projE G = projE G := by
  have h := congrArg (projE G * ·) (projOne_add_projE_add_projF (G := G))
  simp only [Matrix.mul_add, Matrix.mul_one, projE_mul_projOne hG, projE_mul_projF hG,
    zero_add, add_zero] at h
  exact h

lemma projF_mul_self (hG : G.IsSRGWith 99 14 1 2) : projF G * projF G = projF G := by
  have h := congrArg (projF G * ·) (projOne_add_projE_add_projF (G := G))
  simp only [Matrix.mul_add, Matrix.mul_one, projF_mul_projOne hG, projF_mul_projE hG,
    zero_add] at h
  exact h

omit [Fintype V] in
lemma one_sub_projE_transpose : ((1 : Matrix V V ℚ) - projE G)ᵀ = 1 - projE G := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, projE_transpose]

lemma one_sub_projE_mul_self (hG : G.IsSRGWith 99 14 1 2) :
    ((1 : Matrix V V ℚ) - projE G) * (1 - projE G) = 1 - projE G := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, projE_mul_self hG]
  abel

lemma eigenspaceE_eq_eigenspace :
    eigenspaceE G = Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin 3 := by
  ext x
  simp only [eigenspaceE, LinearMap.mem_ker, Module.End.mem_eigenspace_iff,
    Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero]

lemma eigenspaceF_eq_eigenspace :
    eigenspaceF G = Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin (-4) := by
  ext x
  simp only [eigenspaceF, LinearMap.mem_ker, Module.End.mem_eigenspace_iff,
    Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    have h2 : G.adjMatrix ℚ *ᵥ x = -((4 : ℚ) • x) := eq_neg_of_add_eq_zero_left h
    simpa [neg_smul] using h2
  · intro h
    rw [h, neg_smul, neg_add_cancel]

lemma mem_eigenspaceE_iff (x : V → ℚ) : x ∈ eigenspaceE G ↔ G.adjMatrix ℚ *ᵥ x = (3 : ℚ) • x := by
  rw [eigenspaceE_eq_eigenspace, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

lemma mem_eigenspaceF_iff (x : V → ℚ) : x ∈ eigenspaceF G ↔ G.adjMatrix ℚ *ᵥ x = (-4 : ℚ) • x := by
  rw [eigenspaceF_eq_eigenspace, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

lemma range_projE_eq_eigenspaceE (hG : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (projE G).mulVecLin = eigenspaceE G := by
  ext x
  rw [LinearMap.mem_range, mem_eigenspaceE_iff]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, adjMatrix_mul_projE hG, Matrix.smul_mulVec]
  · intro hx
    have h1 : projOne V *ᵥ x = 0 := by
      have h : (3 : ℚ) • (projOne V *ᵥ x) = (14 : ℚ) • (projOne V *ᵥ x) := by
        rw [← Matrix.mulVec_smul, ← hx, Matrix.mulVec_mulVec, projOne_mul_adjMatrix hG,
          Matrix.smul_mulVec]
      have h0 : (11 : ℚ) • (projOne V *ᵥ x) = 0 := by
        have : (11 : ℚ) • (projOne V *ᵥ x) =
            (14 : ℚ) • (projOne V *ᵥ x) - (3 : ℚ) • (projOne V *ᵥ x) := by module
        rw [this, ← h, sub_self]
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h2 : projF G *ᵥ x = 0 := by
      have h : (3 : ℚ) • (projF G *ᵥ x) = (-4 : ℚ) • (projF G *ᵥ x) := by
        rw [← Matrix.mulVec_smul, ← hx, Matrix.mulVec_mulVec, projF_mul_adjMatrix hG,
          Matrix.smul_mulVec]
      have h0 : (7 : ℚ) • (projF G *ᵥ x) = 0 := by
        have : (7 : ℚ) • (projF G *ᵥ x) =
            (3 : ℚ) • (projF G *ᵥ x) - (-4 : ℚ) • (projF G *ᵥ x) := by module
        rw [this, h, sub_self]
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    refine ⟨x, ?_⟩
    have hsum := congrArg (fun M : Matrix V V ℚ => M *ᵥ x) (projOne_add_projE_add_projF (G := G))
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, h1, h2, zero_add, add_zero] at hsum
    exact hsum

lemma range_projF_eq_eigenspaceF (hG : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (projF G).mulVecLin = eigenspaceF G := by
  ext x
  rw [LinearMap.mem_range, mem_eigenspaceF_iff]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, adjMatrix_mul_projF hG, Matrix.smul_mulVec]
  · intro hx
    have h1 : projOne V *ᵥ x = 0 := by
      have h : (-4 : ℚ) • (projOne V *ᵥ x) = (14 : ℚ) • (projOne V *ᵥ x) := by
        rw [← Matrix.mulVec_smul, ← hx, Matrix.mulVec_mulVec, projOne_mul_adjMatrix hG,
          Matrix.smul_mulVec]
      have h0 : (18 : ℚ) • (projOne V *ᵥ x) = 0 := by
        have : (18 : ℚ) • (projOne V *ᵥ x) =
            (14 : ℚ) • (projOne V *ᵥ x) - (-4 : ℚ) • (projOne V *ᵥ x) := by module
        rw [this, ← h, sub_self]
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h2 : projE G *ᵥ x = 0 := by
      have h : (-4 : ℚ) • (projE G *ᵥ x) = (3 : ℚ) • (projE G *ᵥ x) := by
        rw [← Matrix.mulVec_smul, ← hx, Matrix.mulVec_mulVec, projE_mul_adjMatrix hG,
          Matrix.smul_mulVec]
      have h0 : (7 : ℚ) • (projE G *ᵥ x) = 0 := by
        have : (7 : ℚ) • (projE G *ᵥ x) =
            (3 : ℚ) • (projE G *ᵥ x) - (-4 : ℚ) • (projE G *ᵥ x) := by module
        rw [this, ← h, sub_self]
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    refine ⟨x, ?_⟩
    have hsum := congrArg (fun M : Matrix V V ℚ => M *ᵥ x) (projOne_add_projE_add_projF (G := G))
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, h1, h2, zero_add] at hsum
    exact hsum

omit [DecidableEq V] in
lemma range_projOne_eq_span_ones (hG : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (projOne V).mulVecLin = Submodule.span ℚ {onesVec V} := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(1 / 99 : ℚ) * ∑ j, y j, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, projOne, onesMatrix, onesVec, Finset.mul_sum]
  · rintro ⟨c, rfl⟩
    refine ⟨c • onesVec V, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, projOne, onesMatrix, onesVec, hG.card]

lemma range_one_sub_projE_eq_eigenspaceD (hG : G.IsSRGWith 99 14 1 2) :
    LinearMap.range ((1 : Matrix V V ℚ) - projE G).mulVecLin = eigenspaceD G := by
  ext x
  rw [eigenspaceD, Submodule.mem_sup, ← range_projOne_eq_span_ones hG,
    ← range_projF_eq_eigenspaceF hG]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨projOne V *ᵥ y, ⟨y, rfl⟩, projF G *ᵥ y, ⟨y, rfl⟩, ?_⟩
    rw [Matrix.mulVecLin_apply, one_sub_projE_eq, Matrix.add_mulVec]
  · rintro ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, rfl⟩
    refine ⟨projOne V *ᵥ a + projF G *ᵥ b, ?_⟩
    simp only [Matrix.mulVecLin_apply, one_sub_projE_eq, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.add_mul, projOne_mul_self hG, projF_mul_self hG,
      projOne_mul_projF hG, projF_mul_projOne hG, add_zero, zero_add]

lemma ker_projE_eq_eigenspaceD (hG : G.IsSRGWith 99 14 1 2) :
    LinearMap.ker (projE G).mulVecLin = eigenspaceD G := by
  rw [← range_one_sub_projE_eq_eigenspaceD hG]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_zero]
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, projE_mul_self hG, sub_self,
      Matrix.zero_mulVec]

lemma disjoint_span_ones_eigenspaceF (hG : G.IsSRGWith 99 14 1 2) :
    Disjoint (Submodule.span ℚ {onesVec V}) (eigenspaceF G) := by
  rw [Submodule.disjoint_def, ← range_projOne_eq_span_ones hG, ← range_projF_eq_eigenspaceF hG]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have h1 : projOne V *ᵥ (projOne V *ᵥ a) = projOne V *ᵥ a := by
    rw [Matrix.mulVec_mulVec, projOne_mul_self hG]
  have h2 : projOne V *ᵥ (projF G *ᵥ b) = 0 := by
    rw [Matrix.mulVec_mulVec, projOne_mul_projF hG, Matrix.zero_mulVec]
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hb
  rw [Matrix.mulVecLin_apply, ← h1, ← hb, h2]

lemma projE_mulVec_of_mem_eigenspaceE (hG : G.IsSRGWith 99 14 1 2) {w : V → ℚ}
    (hw : w ∈ eigenspaceE G) : projE G *ᵥ w = w := by
  rw [← range_projE_eq_eigenspaceE hG, LinearMap.mem_range] at hw
  rcases hw with ⟨y, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, projE_mul_self hG]

lemma one_sub_projE_mulVec_of_mem_eigenspaceD (hG : G.IsSRGWith 99 14 1 2) {w : V → ℚ}
    (hw : w ∈ eigenspaceD G) : ((1 : Matrix V V ℚ) - projE G) *ᵥ w = w := by
  rw [← range_one_sub_projE_eq_eigenspaceD hG, LinearMap.mem_range] at hw
  rcases hw with ⟨y, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, one_sub_projE_mul_self hG]

theorem projE_isOrthProj (hG : G.IsSRGWith 99 14 1 2) (v : V → ℚ) :
    projE G *ᵥ v ∈ eigenspaceE G ∧ ∀ w ∈ eigenspaceE G, (v - projE G *ᵥ v) ⬝ᵥ w = 0 := by
  refine ⟨?_, fun w hw => ?_⟩
  · rw [← range_projE_eq_eigenspaceE hG]
    exact ⟨v, rfl⟩
  · have h1 : (projE G *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (projE G *ᵥ w) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, projE_transpose,
        dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, projE_transpose,
        dotProduct_comm]
    rw [sub_dotProduct, h1, projE_mulVec_of_mem_eigenspaceE hG hw, sub_self]

theorem projE_eq_of_isOrthProj (hG : G.IsSRGWith 99 14 1 2) (P : Matrix V V ℚ)
    (hP : ∀ v : V → ℚ, P *ᵥ v ∈ eigenspaceE G ∧ ∀ w ∈ eigenspaceE G, (v - P *ᵥ v) ⬝ᵥ w = 0) :
    P = projE G := by
  apply Matrix.mulVec_injective
  ext1 v
  have hmem : P *ᵥ v - projE G *ᵥ v ∈ eigenspaceE G :=
    Submodule.sub_mem _ (hP v).1 (projE_isOrthProj hG v).1
  have h1 := (projE_isOrthProj hG v).2 _ hmem
  have h2 := (hP v).2 _ hmem
  have h3 : (P *ᵥ v - projE G *ᵥ v) ⬝ᵥ (P *ᵥ v - projE G *ᵥ v) = 0 := by
    have heq : P *ᵥ v - projE G *ᵥ v = (v - projE G *ᵥ v) - (v - P *ᵥ v) := by abel
    nth_rw 1 [heq]
    rw [sub_dotProduct, h1, h2, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_dotProduct_self_eq_zero h3)

theorem one_sub_projE_isOrthProj (hG : G.IsSRGWith 99 14 1 2) (v : V → ℚ) :
    ((1 : Matrix V V ℚ) - projE G) *ᵥ v ∈ eigenspaceD G ∧
      ∀ w ∈ eigenspaceD G, (v - ((1 : Matrix V V ℚ) - projE G) *ᵥ v) ⬝ᵥ w = 0 := by
  refine ⟨?_, fun w hw => ?_⟩
  · rw [← range_one_sub_projE_eq_eigenspaceD hG]
    exact ⟨v, rfl⟩
  · have h1 : (((1 : Matrix V V ℚ) - projE G) *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ (((1 : Matrix V V ℚ) - projE G) *ᵥ w) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, one_sub_projE_transpose,
        dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        one_sub_projE_transpose, dotProduct_comm]
    rw [sub_dotProduct, h1, one_sub_projE_mulVec_of_mem_eigenspaceD hG hw, sub_self]

omit [DecidableEq V] in
lemma finrank_range_of_idempotent {P : Matrix V V ℚ} (hP : P * P = P) :
    (Module.finrank ℚ (LinearMap.range P.mulVecLin) : ℚ) = P.trace := by
  have hid : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin * P.mulVecLin = P.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hP]
  have htr := (LinearMap.IsIdempotentElem.isProj_range P.mulVecLin hid).trace
  rw [Matrix.trace_mulVecLin_eq] at htr
  exact htr.symm

lemma trace_projE (hG : G.IsSRGWith 99 14 1 2) : (projE G).trace = 54 := by
  unfold projE
  simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one,
    adjMatrix_trace, onesMatrix_trace hG, hG.card, smul_eq_mul]
  norm_num

lemma trace_projF (hG : G.IsSRGWith 99 14 1 2) : (projF G).trace = 44 := by
  unfold projF
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one,
    adjMatrix_trace, onesMatrix_trace hG, hG.card, smul_eq_mul]
  norm_num

lemma trace_one_sub_projE (hG : G.IsSRGWith 99 14 1 2) :
    ((1 : Matrix V V ℚ) - projE G).trace = 45 := by
  rw [Matrix.trace_sub, Matrix.trace_one, hG.card, trace_projE hG]
  norm_num

theorem finrank_eigenspaceE (hG : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (eigenspaceE G) = 54 := by
  have h := finrank_range_of_idempotent (projE_mul_self hG)
  rw [range_projE_eq_eigenspaceE hG, trace_projE hG] at h
  exact_mod_cast h

theorem finrank_eigenspaceF (hG : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (eigenspaceF G) = 44 := by
  have h := finrank_range_of_idempotent (projF_mul_self hG)
  rw [range_projF_eq_eigenspaceF hG, trace_projF hG] at h
  exact_mod_cast h

theorem finrank_eigenspaceD (hG : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (eigenspaceD G) = 45 := by
  have h := finrank_range_of_idempotent (one_sub_projE_mul_self hG)
  rw [range_one_sub_projE_eq_eigenspaceD hG, trace_one_sub_projE hG] at h
  exact_mod_cast h

end Conway99.TriangleForest
