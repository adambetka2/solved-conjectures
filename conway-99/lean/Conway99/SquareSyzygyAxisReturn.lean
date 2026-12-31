module

public import Conway99.SquareSyzygyAxisMove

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

def SquareSyzygySingle (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i j k : V) :=
  ∀ x y, SquareSyzygyLevel G g t i x y →
    (x = j ∧ y = k) ∨ (x = k ∧ y = j) ∨ circuit G j x k y

lemma squareSyzygy_common_independent (h : G.IsSRGWith 99 14 1 2) (l : j ≠ k)
    (m : x ∈ common G j k) (n : y ∈ common G j k) : ¬ G.Adj x y := by
  intro e
  have ⟨jx,kx⟩ := mem_common.mp m
  have ⟨jy,ky⟩ := mem_common.mp n
  exact l (Diagonal.unique h e jx.symm jy.symm kx.symm ky.symm)

local notation "D₀" => SquareSyzygySingle G g t

theorem SquareSyzygyAxis.Row.return_square (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d)
    (u : (D₀) i (r.left c).val (r.right d).val) :
    circuit G (r.left c).val (r.left (r.move d)).val (r.right d).val (r.right c).val := by
  rcases u _ _ (s.step h p) with m|m|m
  · exact (s.distinct (r.right.injective (Subtype.ext m.2))).elim
  · exact (r.separated h _ _ m.1).elim
  exact m

theorem SquareSyzygyAxis.Row.fixed (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d)
    (u : (D₀) i (r.left c).val (r.right d).val) :
    r.move c = c ∧ r.move d = d := by
  have q := s.return_square h p u
  rcases u _ _ (s.advance h p) with m|m|m
  · exact ⟨r.left.injective (Subtype.ext m.1),r.right.injective (Subtype.ext m.2)⟩
  · exact (r.separated h _ _ m.1).elim
  have l : (r.right c).val ∈ common G (r.left c).val (r.right d).val := by
    rw [q.parents h]; simp
  have n : (r.left (r.move c)).val ∈ common G (r.left c).val (r.right d).val := by
    rw [m.parents h]; simp
  exact (squareSyzygy_common_independent h q.1 l n (r.bridge c)).elim

theorem SquareSyzygyAxis.Row.closed (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d)
    (u : (D₀) i (r.left c).val (r.right d).val) :
    circuit G (r.left c).val (r.left d).val (r.right d).val (r.right c).val := by
  have q := s.return_square h p u
  rw [(s.fixed h p u).2] at q
  exact q

end Conway99.Correspondence
