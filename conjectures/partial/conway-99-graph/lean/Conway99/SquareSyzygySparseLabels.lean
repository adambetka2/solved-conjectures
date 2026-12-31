module

public import Conway99.SquareSyzygySingleGrid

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
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "D₀" => SquareSyzygySingle G g t
local notation "B₀" => squareSyzygyLinks G

theorem SquareSyzygyLevel.contains_frame (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (m : Diagonal.turn G i j k = 2) (n : Diagonal.turn G j i k = 2) :
    Diagonal.frame G i j k ⊆ (P₀) := by
  intro x u
  rw [Diagonal.mem_frame,← (Diagonal.full_turn h s.1 s.swap.1).mp m,
    ← (Diagonal.full_turn h s.flip.1 s.flip.swap.1).mp n] at u
  rcases u with rfl|rfl|rfl|a|a|a
  · exact squareSyzygy_label.mpr ⟨_,_,s⟩
  · exact squareSyzygy_label.mpr ⟨_,_,s.flip⟩
  · exact squareSyzygy_label.mpr ⟨_,_,s.swap.flip⟩
  · exact s.neighbor h p a
  · exact s.swap.neighbor h p a
  exact s.flip.swap.neighbor h p a

def SquareSyzygySparse (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :=
  ∀ i j k, SquareSyzygyLevel G g t i j k → 0 < Diagonal.turn G i j k →
    SquareSyzygySingle G g t i j k

theorem SquareSyzygyLevel.sparse_grid (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (d : SquareSyzygySparse G g t) (m : 0 < Diagonal.turn G i j k) :
    Diagonal.frame G i j k ∈ Diagonal.grids G ∧ Diagonal.frame G i j k ⊆ (P₀) := by
  have u := d _ _ _ s m
  have l := (s.forced_turns h p u m).1
  have v := d _ _ _ s.flip (by omega)
  have w := (s.flip.forced_turns h p v (by omega)).1
  exact ⟨s.two_grid h p u v m,s.contains_frame h p w l⟩

theorem squareSyzygy_sparse_labels (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (n : (P₀).Nonempty)
    (d : SquareSyzygySparse G g t) :
    45 ≤ (P₀).card ∨ ∃ S ∈ Diagonal.grids G, S ⊆ (P₀) := by
  obtain ⟨i,m,e⟩ := squareSyzygy_label_short h p n
  obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
  have a := e j k s
  rw [Diagonal.turn_symm h j k i,Diagonal.turn_symm h k j i] at a
  by_cases q : 0 < Diagonal.turn G j i k
  · exact Or.inr ⟨_,s.flip.sparse_grid h p d q⟩
  by_cases r : 0 < Diagonal.turn G k i j
  · exact Or.inr ⟨_,s.swap.flip.sparse_grid h p d r⟩
  exact Or.inl (by omega)

theorem squareSyzygy_small_return (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (n : (P₀).Nonempty) (a : (P₀).card < 45)
    (q : ¬ ∃ S ∈ Diagonal.grids G, S ⊆ (P₀)) :
    ∃ i j k, (L₀) i j k ∧ SquareSyzygyMatched G i j k ∧ ¬ (D₀) i j k := by
  by_contra! r
  have u : SquareSyzygySparse G g t := fun i j k s l =>
    r i j k s (squareSyzygy_matched_iff.mpr l)
  exact (not_le_of_gt a) ((squareSyzygy_sparse_labels h p n u).resolve_right q)

end Conway99.Correspondence
