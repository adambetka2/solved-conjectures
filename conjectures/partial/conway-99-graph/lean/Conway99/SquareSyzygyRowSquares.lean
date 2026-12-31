module

public import Conway99.SquareSyzygyOuterCycles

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

theorem squareSyzygy_three_signatures (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) (v : (L₀) i x y) (m : (L₀) i a b)
    (q : ((R₀) i).card < 12) :
    (Z₀) x y = (Z₀) j k ∨ (Z₀) a b = (Z₀) j k ∨ (Z₀) a b = (Z₀) x y := by
  by_contra! w
  obtain ⟨l,r,α⟩ := circuit_of_across h s.flip.swap.1
  obtain ⟨c,d,β⟩ := circuit_of_across h v.flip.swap.1
  obtain ⟨e,f,γ⟩ := circuit_of_across h m.flip.swap.1
  have n := card_le_card (union_subset (union_subset (s.orbit h p α) (v.orbit h p β))
    (m.orbit h p γ))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨squareSyzygy_four_disjoint h α γ w.2.1,squareSyzygy_four_disjoint h β γ w.2.2⟩),
    card_union_of_disjoint (squareSyzygy_four_disjoint h α β w.1),
    squareSyzygy_four_count α,squareSyzygy_four_count β,squareSyzygy_four_count γ] at n
  omega

lemma SquareSyzygyAxis.bridge_only (h : G.IsSRGWith 99 14 1 2)
    (u : G.Adj (r.left c).val (r.right d).val) : c = r.move d := by
  have m : (r.left c).val ∈ common G (r.right d).val a :=
    mem_common.mpr ⟨u.symm,(r.first_square c).2.2.2.1⟩
  rw [(r.middle_square d).parents h,mem_insert,mem_singleton] at m
  exact r.left.injective (Subtype.ext (m.resolve_left (ne_of_mem_of_not_mem
    (r.left c).property (notMem_erase _ _))))

def SquareSyzygyAxis.signature (r : SquareSyzygyAxis G i a b)
    (c d : ↥(exterior G i a b)) := squareSyzygySignature G (r.left c).val (r.right d).val

lemma SquareSyzygyAxis.same (h : G.IsSRGWith 99 14 1 2)
    (u : r.signature e f = r.signature c d) :
    (e = c ∧ f = d) ∨ (e = r.move d ∧ c = r.move f ∧ G.Adj (r.left c).val (r.left e).val) := by
  rcases squareSyzygy_same_square u (r.separated h c d) (r.separated h e f) with v|v|v
  · exact Or.inl ⟨r.left.injective (Subtype.ext v.1),r.right.injective (Subtype.ext v.2)⟩
  · exact (r.separated h e d v.1).elim
  exact Or.inr ⟨r.bridge_only h v.2.2.2.1,r.bridge_only h v.2.2.2.2.2.symm,v.2.2.1⟩

end Conway99.Correspondence
