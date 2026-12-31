module

public import Conway99.SquareSyzygySignatures

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}

noncomputable def squareSyzygyRootPairs (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i : V) : Finset (V × V) := by
  classical
  exact univ.filter (fun z => SquareSyzygyLevel G g t i z.1 z.2)

local notation "R₀" => squareSyzygyRootPairs G g t

lemma squareSyzygy_root_pair : (j,k) ∈ (R₀) i ↔ (L₀) i j k := by
  classical
  simp [squareSyzygyRootPairs]

lemma SquareSyzygyLevel.orbit (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) (q : circuit G j u k v) :
    squareSyzygyFour j u k v ⊆ (R₀) i := by
  rintro ⟨x,y⟩ m
  have b := s.diagonal h p q
  simp only [squareSyzygyFour,mem_insert,mem_singleton] at m
  rcases m with e|e|e|e <;> rw [e,squareSyzygy_root_pair]
  · exact s
  · exact s.swap
  · exact b
  exact b.swap

theorem squareSyzygy_root_four (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : i ∈ (P₀)) : 4 ≤ ((R₀) i).card := by
  obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
  obtain ⟨u,v,q⟩ := circuit_of_across h s.flip.swap.1
  rw [← squareSyzygy_four_count q]
  exact card_le_card (s.orbit h p q)

theorem SquareSyzygyLevel.root_eight (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (n : ¬ (D₀) i j k) : 8 ≤ ((R₀) i).card := by
  unfold SquareSyzygySingle at n
  push Not at n
  obtain ⟨x,y,z,m⟩ := n
  obtain ⟨u,v,q⟩ := circuit_of_across h s.flip.swap.1
  obtain ⟨a,b,r⟩ := circuit_of_across h z.flip.swap.1
  have l : squareSyzygySignature G x y ≠ squareSyzygySignature G j k := by
    intro e
    rcases squareSyzygy_same_square e q.1 r.1 with t|t|t <;> grind
  have k := card_le_card (union_subset (s.orbit h p q) (z.orbit h p r))
  rw [card_union_of_disjoint (squareSyzygy_four_disjoint h q r l),
    squareSyzygy_four_count q,squareSyzygy_four_count r] at k
  exact k

theorem SquareSyzygyLevel.root_single (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (n : ((R₀) i).card < 8) : (D₀) i j k :=
  by_contra fun l => (not_le_of_gt n) (s.root_eight h p l)

lemma squareSyzygy_empty_root (m : i ∉ (P₀)) : (R₀) i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨j,k⟩ a
  exact m (squareSyzygy_label.mpr ⟨_,_,squareSyzygy_root_pair.mp a⟩)

end Conway99.Correspondence
