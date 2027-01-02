module

public import Conway99.SquareSyzygyPositiveNeighbors

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓡" => squareSyzygyFormRow (V:=V)
variable {S T : Submodule ℚ (Matrix V V ℚ)}
local notation "𝓓" => squareSyzygyDelete (V:=V)
local notation "𝓑" => squareSyzygyRowRank (V:=V)
local notation "𝓛" => G.neighborFinset
local notation "𝓙" => squareSyzygyActive (V:=V)
variable {P : Finset V} {f : V → ℚ}

def squareSyzygyPositive (f : V → ℚ) : Finset V := univ.filter fun i => 0 < f i

local notation "𝓟" => squareSyzygyPositive (V:=V)

omit [DecidableEq V] in
lemma squareSyzygy_positive : i ∈ (𝓟) f ↔ 0 < f i := by
  simp [squareSyzygyPositive]

lemma squareSyzygy_positive_part (p : f ∈ eigenspaceE G) (x : V) :
    3 * f x ≤ ∑ j ∈ (𝓟) f ∩ G.neighborFinset x, f j := by
  have t := congrFun ((mem_eigenspaceE_iff f).mp p) x
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at t
  rw [← t]
  apply le_of_neg_le_neg
  rw [← sum_neg_distrib,← sum_neg_distrib]
  refine sum_le_sum_of_subset_of_nonneg inter_subset_right ?_
  intro j u v
  exact neg_nonneg.mpr (le_of_not_gt fun a => v (mem_inter.mpr ⟨squareSyzygy_positive.mpr a,u⟩))

theorem squareSyzygy_positive_six (h : G.IsSRGWith 99 14 1 2)
    (p : f ∈ eigenspaceE G) (a : ((𝓟) f).Nonempty) : 6 ≤ ((𝓟) f).card := by
  obtain ⟨x,m,b⟩ := exists_max_image _ f a
  have u := squareSyzygy_positive.mp m
  have v (y : V) : 3 * f y ≤ (((𝓟) f ∩ (𝓛) y).card : ℚ) * f x := by
    refine (squareSyzygy_positive_part p y).trans ?_
    have t := sum_le_sum (s:=(𝓟) f ∩ (𝓛) y) (fun j e => b j (mem_inter.mp e).1)
    rwa [sum_const,nsmul_eq_mul] at t
  have l := sum_le_sum (s:=(𝓟) f ∩ (𝓛) x) (fun y _ => v y)
  rw [← mul_sum,← sum_mul,← Nat.cast_sum] at l
  have w := mul_le_mul_of_nonneg_left (squareSyzygy_positive_part p x) (by norm_num : (0:ℚ) ≤ 3)
  have g : (9:ℚ) ≤ ((∑ y ∈ (𝓟) f ∩ (𝓛) x, ((𝓟) f ∩ (𝓛) y).card : ℕ):ℚ) := by
    exact le_of_mul_le_mul_right (by linarith) u
  have r : 9 ≤ ∑ y ∈ (𝓟) f ∩ (𝓛) x, ((𝓟) f ∩ (𝓛) y).card := by exact_mod_cast g
  have s := squareSyzygy_neighbor_total h m
  omega

lemma squareSyzygy_positive_total (h : G.IsSRGWith 99 14 1 2)
    (p : f ∈ eigenspaceE G) (x : V) : ∑ i, f i = 0 := by
  have t := (mem_eigenspaceE_iff f).mp p
  have v := congrArg (fun B : 𝓐 => (B *ᵥ f) x) (adjMatrix_sq_rat h)
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec] at v
  rw [← Matrix.mulVec_mulVec,t,Matrix.mulVec_smul,t] at v
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at v
  have a : (TriangleForest.onesMatrix V *ᵥ f) x = ∑ i, f i := by
    simp [Matrix.mulVec,dotProduct,TriangleForest.onesMatrix]
  rw [a] at v
  linarith

end Conway99.Correspondence
