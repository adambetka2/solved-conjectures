module

public import Conway99.SquareSyzygyMinimalLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}


local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

local notation "n₀" => squareSyzygyLoad G g t
local notation "K₀" => squareSyzygyLinks G

open TriangleForest
local notation "π₀" => projF G
local notation "m₀" => squareSyzygyTurnCost G g t
lemma squareSyzygy_minimal_marker (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) (i : V) :
    (n₀) i = if i ∈ (P₀) then 4 else 0 := by
  split
  · next m => exact squareSyzygy_minimal_labels h p q e m
  next m => simp [squareSyzygyLoad,squareSyzygy_empty_root m]

theorem squareSyzygy_minimal_partition (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    (P₀).card = 45 ∧ ∀ i, (G.neighborFinset i ∩ (P₀)).card =
      if i ∈ (P₀) then 8 else 5 := by
  have w (S : Finset V) : ∑ i ∈ S, (n₀) i = ((S ∩ (P₀)).card : ℤ) * 4 := by
    simp only [squareSyzygy_minimal_marker h p q e,← sum_filter,filter_mem_eq_inter,
      sum_const,nsmul_eq_mul]
  constructor
  · have u : ∑ i, (n₀) i = 180 := e
    rw [w,univ_inter] at u
    omega
  intro i
  have u := squareSyzygy_minimal_load h p q e i
  rw [w,squareSyzygy_minimal_marker h p q e] at u
  split_ifs at u ⊢ <;> omega

theorem squareSyzygy_minimal_neighbors (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (d : circuit G j u k v) :
    Disjoint ((K₀) i j k) ((K₀) i u v) ∧
    G.neighborFinset i ∩ (P₀) = (K₀) i j k ∪ (K₀) i u v := by
  have m := squareSyzygy_minimal_labels h p q e (squareSyzygy_label.mpr ⟨j,k,s⟩)
  have w : Disjoint ((K₀) i j k) ((K₀) i u v) := by
    refine disjoint_left.mpr ?_
    intro x a b
    have r := squareSyzygy_minimal_overlap h p q e s m d a b
    rw [squareSyzygy_minimal_labels h p q e (mem_inter.mp (s.links h p a)).1] at r
    omega
  refine ⟨w,?_⟩
  rw [inter_comm]
  symm
  apply eq_of_subset_of_card_le (union_subset (s.links h p) ((s.diagonal h p d).links h p))
  rw [card_union_of_disjoint w,s.four h,(s.diagonal h p d).four h,inter_comm,
    (squareSyzygy_minimal_partition h p q e).2,ite_eq_left
      (show i ∈ (P₀) from squareSyzygy_label.mpr ⟨j,k,s⟩)]

end Conway99.Correspondence
