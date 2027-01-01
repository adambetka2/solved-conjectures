module

public import Conway99.SquareSyzygyMatchedRows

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

def SquareSyzygyLocked (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k : V) :=
  ∀ (a b : V) (r : SquareSyzygyAxis G i a b) (c d : ↥(exterior G i a b)),
    (r.left c).val = j → (r.right d).val = k → r.move d = d

lemma SquareSyzygyLevel.locked (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) (q : ((R₀) i).card < 12) :
    SquareSyzygyLocked G i j k := by
  rintro a b r c d rfl rfl
  exact SquareSyzygyAxis.Row.right_fixed h p (show r.Row g t c d from s) q

lemma squareSyzygy_last_corner (h : G.IsSRGWith 99 14 1 2)
    (m : circuit G i a j x) (n : circuit G i a j y) : x = y := by
  have u : x ∈ common G i j := by rw [m.parents h]; simp
  rw [n.parents h,mem_insert,mem_singleton] at u
  exact u.resolve_left m.2.1.symm

theorem SquareSyzygyLocked.side (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) (q : SquareSyzygyLocked G i j k)
    (m : circuit G i a j x) (n : circuit G i b k y) (l : G.Adj a b)
    (w : circuit G i a u y) : G.Adj k u := by
  have ma : a ∈ common G i j := by rw [m.parents h]; simp
  have nb : b ∈ common G i k := by rw [n.parents h]; simp
  obtain ⟨r,c,d,rfl,rfl,_⟩ := s.chart h ma nb l
  have e := q a b r c d rfl rfl
  have f := r.bridge d
  rw [e] at f
  have k := r.first_square d
  rw [squareSyzygy_last_corner h (r.second_square d) n] at k
  rw [squareSyzygy_last_corner h k.rot.rev w.rot.rev] at f
  exact f

theorem SquareSyzygyAxis.Row.locked_square (h : G.IsSRGWith 99 14 1 2)
    (s : r.Row g t c d) (v : G.Adj c.val d.val)
    (q : SquareSyzygyLocked G i (r.left c).val (r.right d).val)
    (n : SquareSyzygyLocked G i (r.right d).val (r.left c).val) :
    circuit G (r.left c).val (r.left d).val (r.right d).val (r.right c).val := by
  have z : (L₀) i (r.left c).val (r.right d).val := s
  exact ⟨r.separated h c d,r.separated h d c,
    n.side h z.swap (r.second_square d).rev (r.first_square c).rev v.symm (r.first_square d).rev,
    (q.side h z (r.first_square c) (r.second_square d) r.ab (r.first_square d)).symm,
    q.side h z (r.first_square c).rev (r.second_square d).rev v (r.second_square c).rev,
    (n.side h z.swap (r.second_square d) (r.first_square c) r.ab.symm (r.second_square c)).symm⟩

end Conway99.Correspondence
