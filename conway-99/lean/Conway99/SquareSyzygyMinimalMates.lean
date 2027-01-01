module

public import Conway99.SquareSyzygyMinimalPartition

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
local notation "W₀" => squareSyzygyOuterNodes G g t
variable {S T : Finset V}
open scoped Classical
noncomputable def squareSyzygyMates (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i : V) :=
  univ.filter (fun j => ∃ k, SquareSyzygyLevel G g t i j k)

local notation "M₀" => squareSyzygyMates G g t

lemma squareSyzygy_mates : j ∈ (M₀) i ↔ ∃ k, (L₀) i j k := by
  simp [squareSyzygyMates]

lemma squareSyzygy_mates_symm : j ∈ (M₀) i ↔ i ∈ (M₀) j := by
  rw [squareSyzygy_mates,squareSyzygy_mates]
  exact ⟨by rintro ⟨k,s⟩; exact ⟨k,s.flip⟩,by rintro ⟨k,s⟩; exact ⟨k,s.flip⟩⟩

lemma squareSyzygy_mates_labels : (M₀) i ⊆ (P₀) := by
  intro j u
  obtain ⟨k,s⟩ := squareSyzygy_mates.mp u
  exact squareSyzygy_label.mpr ⟨i,k,s.flip⟩

lemma squareSyzygy_mates_empty (m : i ∉ (P₀)) : (M₀) i = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro j l
  exact m (squareSyzygy_mates_labels (squareSyzygy_mates_symm.mp l))

lemma squareSyzygy_minimal_pair (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) : (D₀) i j k := by
  have n := squareSyzygy_minimal_labels h p q e (squareSyzygy_label.mpr ⟨j,k,s⟩)
  apply s.root_single h p
  unfold squareSyzygyLoad at n
  omega

theorem squareSyzygy_minimal_mates (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) : (M₀) i = {j,k} ∪ common G j k := by
  ext a
  rw [squareSyzygy_mates,mem_union,mem_insert,mem_singleton]
  constructor
  · rintro ⟨b,l⟩
    rcases squareSyzygy_minimal_pair h p q e s a b l with t|t|t
    · exact Or.inl (Or.inl t.1)
    · exact Or.inl (Or.inr t.1)
    exact Or.inr (mem_common.mpr ⟨t.2.2.1,t.2.2.2.1.symm⟩)
  rintro ((rfl|rfl)|m)
  · exact ⟨k,s⟩
  · exact ⟨j,s.swap⟩
  obtain ⟨b,d⟩ := squareSyzygy_circuit_through h s.flip.swap.1 m
  exact ⟨b,s.diagonal h p d⟩

lemma squareSyzygy_mate_partition : Disjoint ({j,k} : Finset V) (common G j k) := by
  refine disjoint_left.mpr ?_
  intro a m l
  simp only [mem_insert,mem_singleton] at m
  obtain ⟨b,c⟩ := mem_common.mp l
  rcases m with rfl|rfl
  · exact b.ne rfl
  exact c.ne rfl

theorem squareSyzygy_mates_size (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (m : i ∈ (P₀)) : ((M₀) i).card = 4 := by
  obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
  rw [squareSyzygy_minimal_mates h p q e s,card_union_of_disjoint
    (squareSyzygy_mate_partition (G:=G) (j:=j) (k:=k)),two h s.flip.swap.1,
    card_pair (mem_across.mp s.flip.swap.1).1]

end Conway99.Correspondence
