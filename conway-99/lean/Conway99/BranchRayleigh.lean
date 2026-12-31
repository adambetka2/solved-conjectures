module

public import Conway99.BranchSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {R : Submodule ℚ (Matrix V V ℚ)}
  {X : Matrix V V ℚ} {i j : V}

lemma branch_rayleigh (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ)
    (e : ∀ i, f i ≠ 0 → (G.adjMatrix ℚ *ᵥ f) i = -4 * f i) : f ∈ eigenspaceF G := by
  have a : f ⬝ᵥ (G.adjMatrix ℚ *ᵥ f) = -4 * (f ⬝ᵥ f) := by
    rw [dotProduct,dotProduct,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases z : f i = 0
    · simp [z]
    rw [e i z]
    ring
  have b : f ⬝ᵥ (TriangleForest.onesMatrix V *ᵥ f) = (∑ i, f i)^2 := by
    simp [dotProduct,mulVec_apply,TriangleForest.onesMatrix,← sum_mul,sq]
  have p := TriangleForest.dotProduct_self_nonneg (projE G *ᵥ f)
  have c : (projE G *ᵥ f) ⬝ᵥ (projE G *ᵥ f) = f ⬝ᵥ (projE G *ᵥ f) := by
    conv => rhs; rw [← projE_mul_self h,← mulVec_mulVec,dotProduct_mulVec,
      ← Matrix.mulVec_transpose,projE_transpose]
  conv at c =>
    rhs
    rw [projE,smul_mulVec,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
    dotProduct_smul,dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,a,b]
  simp only [smul_eq_mul] at c
  have z : ∑ i, f i = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (∑ i, f i)])
  have u : projE G *ᵥ f = 0 := by
    by_contra n
    rw [z] at c
    linarith [TriangleForest.dotProduct_self_pos n]
  have v : TriangleForest.onesMatrix V *ᵥ f = 0 := by
    funext i
    simpa [mulVec_apply,dotProduct,TriangleForest.onesMatrix] using z
  rw [projE,smul_mulVec,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,v,smul_zero,
    sub_zero,smul_eq_zero] at u
  rw [mem_eigenspaceF_iff,neg_smul]
  exact eq_neg_of_add_eq_zero_left (u.resolve_left (by norm_num))

end Conway99.Correspondence
