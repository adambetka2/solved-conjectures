module

public import Conway99.SquareSyzygyPositiveSupport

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
local notation "𝓟" => squareSyzygyPositive (V:=V)

lemma squareSyzygy_positive_exists (h : G.IsSRGWith 99 14 1 2)
    (p : f ∈ eigenspaceE G) (a : f ≠ 0) : ((𝓟) f).Nonempty := by
  obtain ⟨x,b⟩ : ∃ x, f x ≠ 0 := by
    by_contra! e
    exact a (funext e)
  by_contra v
  have t (i : V) : f i ≤ 0 := le_of_not_gt fun q => v ⟨i,squareSyzygy_positive.mpr q⟩
  have d : ∑ i, f i < 0 := sum_neg' (fun i _ => t i) ⟨x,mem_univ _,(t x).lt_of_ne b⟩
  exact d.ne (squareSyzygy_positive_total h p x)

theorem squareSyzygy_positive_twelve (h : G.IsSRGWith 99 14 1 2)
    (p : f ∈ eigenspaceE G) (a : f ≠ 0) : 12 ≤ (squareSyzygyNonzero f).card := by
  have u := squareSyzygy_positive_six h p (squareSyzygy_positive_exists h p a)
  have w := (eigenspaceE G).neg_mem p
  have v := squareSyzygy_positive_six h w (squareSyzygy_positive_exists h w (neg_ne_zero.mpr a))
  have d : Disjoint ((𝓟) f) ((𝓟) (-f)) := by
    refine disjoint_left.mpr fun i b c => ?_
    have s := squareSyzygy_positive.mp b
    have t := squareSyzygy_positive.mp c
    rw [Pi.neg_apply] at t
    linarith
  have t : (𝓟) f ∪ (𝓟) (-f) ⊆ squareSyzygyNonzero f := by
    intro i b
    apply squareSyzygy_nonzero.mpr
    rcases mem_union.mp b with c|c
    · exact (squareSyzygy_positive.mp c).ne'
    have r := squareSyzygy_positive.mp c
    rw [Pi.neg_apply] at r
    exact (neg_pos.mp r).ne
  have b := card_le_card t
  rw [card_union_of_disjoint d] at b
  omega

def squareSyzygyPositiveSigns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  signs G ⊓ LinearMap.ker (LinearMap.mulRight ℚ (G.adjMatrix ℚ) - (3:ℚ) • LinearMap.id)

local notation "𝓔" => squareSyzygyPositiveSigns G

lemma squareSyzygy_positive_iff :
    Z ∈ (𝓔) ↔ Opposed G Z ∧ Z * (A) = (3:ℚ) • Z := by
  rw [squareSyzygyPositiveSigns,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ => sub_eq_zero

lemma squareSyzygy_positive_row (p : Z ∈ (𝓔)) (i : V) :
    Z i ∈ eigenspaceE G := by
  have t := congrArg (fun X : 𝓐 => X i) (squareSyzygy_positive_iff.mp p).2
  change (Z i) ᵥ* (A) = (3 : ℚ) • Z i at t
  rw [← mulVec_transpose,TriangleForest.adjMatrix_transpose] at t
  exact (mem_eigenspaceE_iff _).mpr t

theorem squareSyzygy_positive_distance (h : G.IsSRGWith 99 14 1 2) :
    SquareSyzygyDistance (𝓔) 12 :=
  fun _ p i => squareSyzygy_positive_twelve h (squareSyzygy_positive_row p i)

theorem squareSyzygy_positive_cost (h : G.IsSRGWith 99 14 1 2) (p : S ≤ (𝓔)) :
    (finrank ℚ S : ℚ) ≤ ∑ j, squareSyzygyRowCost 12 ((𝓑) S j) :=
  (squareSyzygy_copy_signs (p.trans inf_le_left)).dimension h (by decide)
    ((squareSyzygy_positive_distance h).mono p)

end Conway99.Correspondence
