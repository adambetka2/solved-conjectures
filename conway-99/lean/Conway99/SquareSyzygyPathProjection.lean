module

public import Conway99.SquareSyzygyThinShift

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

open Rigidity
local notation "A" => G.adjMatrix ℚ
local notation "𝓛" => G.neighborFinset
local notation "Ω" => eigenspaceE G
local notation "Γ" => triangleFringe G
local notation "𝓒" => fringeGraph G
variable {f : V → ℚ} {w : circuit G x u y v}

local notation "Λ" => triangleFringe G (insert x (insert u (singleton y)))

lemma squareSyzygy_path_sign (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) (q : ∀ i ∉ (Λ), f i = 0)
    (e : 0 ≤ ∑ j, f j)
    (b : ∀ i, ∑ j ∈ (𝓛) i, f j = 2/11 * ∑ j, f j - 4 * f i) :
    f = 0 := by
  have p : SquareSyzygyThin G (Λ) := fun _ m => squareSyzygy_path_degree h w m
  have l := squareSyzygy_thin_nonnegative p q (by positivity) b
  have s (B D : Finset V) : ∑ i ∈ B ∪ D, f i ≤ (∑ i ∈ B, f i) + ∑ i ∈ D, f i := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => l i)
  have c := s ((𝓛) x ∪ (𝓛) y) ((𝓛) u)
  have d := s ((𝓛) x) ((𝓛) y)
  have a : ∑ i ∈ (Λ) ∪ {x,u,y}, f i = ∑ i, f i :=
    sum_subset (subset_univ _) fun i _ k => q i fun m => k (mem_union.mpr (.inl m))
  rw [squareSyzygy_path_union w,a,b] at c
  rw [b,b] at d
  have t : ∑ i, f i = 0 := by linarith [l x,l u,l y]
  funext i
  have z := single_le_sum (f:=f) (s:=univ) (fun j _ => l j) (mem_univ i)
  exact (z.trans_eq t).antisymm (l i)

theorem squareSyzygy_path_independent (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) (q : ∀ i ∉ (Λ), f i = 0) (a : projE G *ᵥ f = 0) :
    f = 0 := by
  have c (i : V) : (TriangleForest.onesMatrix V *ᵥ f) i = ∑ j, f j := by
    simp [mulVec,dotProduct,TriangleForest.onesMatrix]
  have b (i : V) : ∑ j ∈ (𝓛) i, f j = 2/11 * ∑ j, f j - 4 * f i := by
    have d := congrFun a i
    rw [projE,smul_mulVec,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
      Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,c,Pi.zero_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,_root_.SimpleGraph.adjMatrix_mulVec_apply] at d
    linarith
  rcases le_total 0 (∑ j, f j) with l|l
  · exact squareSyzygy_path_sign h w q l b
  apply neg_eq_zero.mp
  apply squareSyzygy_path_sign h w
  · intro j n
    simp [q j n]
  · simp only [Pi.neg_apply,sum_neg_distrib]
    linarith
  intro i
  simp only [Pi.neg_apply,sum_neg_distrib,b]
  ring

end Conway99.Correspondence
