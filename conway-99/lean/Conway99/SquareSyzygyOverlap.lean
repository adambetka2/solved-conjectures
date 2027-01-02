module

public import Conway99.SquareSyzygyLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ} {S : Finset V}

local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t

def squareSyzygyLinks (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k : V) :=
  common G i j ∪ common G i k

local notation "B₀" => squareSyzygyLinks G

lemma SquareSyzygyLevel.four (h : G.IsSRGWith 99 14 1 2) (s : (L₀) i j k) :
    ((B₀) i j k).card = 4 := by
  rw [squareSyzygyLinks,card_union_of_disjoint (far_disjoint s.2.1),
    two h s.1, two h s.swap.1]

lemma SquareSyzygyLevel.links (h : G.IsSRGWith 99 14 1 2) (p : g ∈ LinearMap.ker (G₀))
    (s : (L₀) i j k) : (B₀) i j k ⊆ (P₀) ∩ G.neighborFinset i := by
  apply union_subset
  · exact fun _ a => mem_inter.mpr ⟨SquareSyzygyLevel.neighbor h p s a, (mem_inter.mp a).1⟩
  exact fun _ a => mem_inter.mpr ⟨SquareSyzygyLevel.neighbor h p s.swap a, (mem_inter.mp a).1⟩

lemma squareSyzygy_tip_pair (h : G.IsSRGWith 99 14 1 2) (q : circuit G j u k v) :
    x ∈ tips G j k ↔ G.Adj j x ∧ (G.Adj u x ∨ G.Adj v x) := by
  rw [mem_tips,q.parents h]
  simp [G.adj_comm x u,G.adj_comm x v]

lemma squareSyzygy_overlap (h : G.IsSRGWith 99 14 1 2) (q : circuit G j u k v) (i : V) :
    (B₀) i j k ∩ (B₀) i u v =
      (tips G j k ∩ G.neighborFinset i) ∪ (tips G k j ∩ G.neighborFinset i) := by
  ext x
  have r : circuit G k u j v := q.rot.rot.rev
  simp only [squareSyzygyLinks,mem_inter,mem_union,mem_common,
    squareSyzygy_tip_pair h q,squareSyzygy_tip_pair h r,_root_.SimpleGraph.mem_neighborFinset]
  tauto

lemma squareSyzygy_overlap_count (h : G.IsSRGWith 99 14 1 2) (q : circuit G j u k v)
    (i : V) : (((B₀) i j k ∩ (B₀) i u v).card : ℤ) =
      Diagonal.turn G j k i + Diagonal.turn G k j i := by
  have a : k ∈ across G j := mem_across.mpr ⟨q.1,q.missing h⟩
  have d : Disjoint (tips G j k ∩ G.neighborFinset i) (tips G k j ∩ G.neighborFinset i) :=
    (tips_disjoint h a).mono inter_subset_left inter_subset_left
  rw [squareSyzygy_overlap h q,card_union_of_disjoint d,Nat.cast_add,
    Diagonal.turn,Diagonal.turn,hit_eq,hit_eq]

theorem SquareSyzygyLevel.inside (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) :
    8 ≤ hit G (P₀) i + Diagonal.turn G j k i + Diagonal.turn G k j i := by
  obtain ⟨u,v,q⟩ := circuit_of_across h s.flip.swap.1
  have a := SquareSyzygyLevel.diagonal h p s q
  have n := card_le_card (union_subset (SquareSyzygyLevel.links h p s)
    (SquareSyzygyLevel.links h p a))
  have b := card_union_add_card_inter ((B₀) i j k) ((B₀) i u v)
  rw [SquareSyzygyLevel.four h s,SquareSyzygyLevel.four h a] at b
  rw [hit_eq,add_assoc,← squareSyzygy_overlap_count h q]
  omega

theorem SquareSyzygyLevel.degree (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) :
    4 ≤ hit G (P₀) i := by
  rw [hit_eq]
  have b := card_le_card (SquareSyzygyLevel.links h p s)
  rw [SquareSyzygyLevel.four h s] at b
  omega

end Conway99.Correspondence
