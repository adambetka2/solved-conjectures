module

public import Conway99.SquareSyzygyRowMinimum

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

lemma squareSyzygy_matched_pair (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) (v : circuit G i a j x) (w : circuit G i b k y) (l : G.Adj a b) :
    (τ₀) i j k = 2 ↔ G.Adj x y := by
  rw [Diagonal.full_turn h s.1 s.swap.1]
  constructor
  · intro m
    have r : y ∈ tips G i j := by rw [← m,w.parents h]; simp
    obtain ⟨_,u,f,z⟩ := mem_tips.mp r
    rw [v.parents h,mem_insert,mem_singleton] at f
    rcases f with rfl|rfl
    · exact (w.2.1 (Diagonal.unique h v.2.2.1 w.2.2.1 l w.2.2.2.2.2.symm z.symm)).elim
    exact z.symm
  intro m
  apply eq_of_subset_of_card_le _ (by rw [two h s.swap.1,tips_card h s.1])
  intro u e
  rw [w.parents h,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl
  · exact mem_tips.mpr ⟨w.2.2.1,a,by rw [v.parents h]; simp,l.symm⟩
  exact mem_tips.mpr ⟨w.2.2.2.2.2.symm,x,by rw [v.parents h]; simp,m.symm⟩

lemma SquareSyzygyAxis.Row.double_iff (h : G.IsSRGWith 99 14 1 2)
    (s : r.Row g t c d) :
    (τ₀) i (r.left c).val (r.right d).val = 2 ↔ G.Adj c.val d.val :=
  squareSyzygy_matched_pair h s (r.first_square c) (r.second_square d) r.ab

theorem SquareSyzygyAxis.Row.preserve_iff (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d) (v : G.Adj c.val d.val) :
    (τ₀) i (r.left (r.move d)).val (r.right c).val = 2 ↔ r.move d = d := by
  rw [(s.step h p).double_iff h]
  constructor
  · intro e
    exact Subtype.ext (Diagonal.unique h (r.first_square c).2.2.2.2.2.symm
      (r.first_square (r.move d)).2.2.2.2.2.symm e.symm (r.second_square d).2.2.2.2.2.symm v)
  intro e
  rw [e]
  exact v.symm

end Conway99.Correspondence
