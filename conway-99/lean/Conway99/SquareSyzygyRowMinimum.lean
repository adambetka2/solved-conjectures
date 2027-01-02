module

public import Conway99.SquareSyzygyRowSquares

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

lemma SquareSyzygyAxis.Row.fold (h : G.IsSRGWith 99 14 1 2)
    (s : r.Row g t c d) (m : r.signature (r.move d) c = r.signature c d) :
    c = r.move c ∧ G.Adj (r.left c).val (r.left (r.move d)).val := by
  rcases r.same h m with w|w
  · exact (s.distinct w.2).elim
  exact w.2

theorem SquareSyzygyAxis.Row.fold_of_move (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d)
    (q : ((R₀) i).card < 12) (n : r.move d ≠ d) :
    c = r.move c ∧ G.Adj (r.left c).val (r.left (r.move d)).val := by
  rcases squareSyzygy_three_signatures h p s (s.step h p) (s.advance h p) q with w|w|w
  · exact s.fold h w
  · rcases r.same h (c:=c) (d:=d) (e:=r.move c) (f:=r.move d) w with l|l
    · exact (n l.2).elim
    exact (s.distinct (r.move.injective l.1)).elim
  exact (n (r.move.injective ((s.step h p).fold h w).1.symm)).elim

theorem SquareSyzygyAxis.Row.right_fixed (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d)
    (q : ((R₀) i).card < 12) : r.move d = d := by
  by_contra n
  obtain ⟨l,u⟩ := s.fold_of_move h p q n
  have v := ((s.advance h p).fold_of_move h p q (r.move.injective.ne n)).2
  rw [← l] at v
  have w := Diagonal.unique h (r.first_square c).2.2.2.1
    (r.first_square (r.move d)).2.2.2.1 u (r.first_square (r.move (r.move d))).2.2.2.1 v
  exact n (r.move.injective (r.left.injective (Subtype.ext w.symm)))

theorem SquareSyzygyAxis.Row.both_fixed (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d)
    (q : ((R₀) i).card < 12) : r.move c = c ∧ r.move d = d :=
  ⟨(s.step h p).right_fixed h p q,s.right_fixed h p q⟩

end Conway99.Correspondence
