module

public import Conway99.SquareSyzygyAxis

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

def SquareSyzygyAxis.Row (r : SquareSyzygyAxis G i a b) (g : ↥(squareSyzygyTriples G) → ℚ)
    (t : ℚ) (c d : ↥(exterior G i a b)) :=
  SquareSyzygyLevel G g t i (r.left c).val (r.right d).val

theorem SquareSyzygyAxis.Row.step (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d) :
    r.Row g t (r.move d) c := by
  have q : (L₀) i (r.left c).val (r.right d).val := s
  have l := SquareSyzygyLevel.diagonal h p q.swap.flip (r.first_square c)
  have m := SquareSyzygyLevel.diagonal h p l.swap.flip (r.middle_square d)
  exact (SquareSyzygyLevel.diagonal h p m.swap.flip (r.second_square c).rot.rot.rot).flip

theorem SquareSyzygyAxis.Row.advance (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d) :
    r.Row g t (r.move c) (r.move d) :=
  (s.step h p).step h p

theorem SquareSyzygyAxis.Row.iterate (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d) (n : ℕ) :
    r.Row g t ((r.move ^ n) c) ((r.move ^ n) d) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact ih.advance h p

lemma SquareSyzygyAxis.Row.distinct (s : r.Row g t c d) : c ≠ d := by
  rintro rfl
  have m : (L₀) i (r.left c).val (r.right c).val := s
  have l : c.val ∈ common G i (r.left c).val := mem_common.mpr
    ⟨(r.first_square c).2.2.2.2.2.symm,(r.first c).symm⟩
  exact (mem_far.mp m.2.1).2.2 _ l (r.second c).symm

lemma SquareSyzygyAxis.Row.separate (s : r.Row g t c d) : c ≠ r.move d := by
  rintro rfl
  have m : (L₀) i (r.left (r.move d)).val (r.right d).val := s
  exact (mem_across.mp (mem_far.mp m.2.1).2.1).2 (r.bridge d).symm

lemma SquareSyzygyAxis.separated (h : G.IsSRGWith 99 14 1 2)
    (r : SquareSyzygyAxis G i a b) (c d : ↥(exterior G i a b)) :
    (r.left c).val ≠ (r.right d).val := by
  intro m
  have l := (r.first_square c).2.2.2.1
  rw [m] at l
  exact (r.second_square d).1 (Diagonal.unique h r.ab r.ia.symm r.ib.symm l
    (r.second_square d).2.2.2.1)

end Conway99.Correspondence
