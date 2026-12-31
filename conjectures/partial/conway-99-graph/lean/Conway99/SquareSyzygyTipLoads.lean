module

public import Conway99.SquareSyzygyNeighborLoad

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

lemma SquareSyzygyAxis.Row.open_pair (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (s : r.Row g t c d)
    (v : ((R₀) i).card < 8) : ¬G.Adj c.val d.val := by
  intro n
  have z : (L₀) i (r.left c).val (r.right d).val := s
  have l := z.double_twelve h p q ((s.double_iff h).mpr n)
  omega

theorem SquareSyzygyAxis.Row.axis_load (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (s : r.Row g t c d)
    (v : ((R₀) i).card < 8) : 8 ≤ ((R₀) a).card := by
  have z : (L₀) i (r.left c).val (r.right d).val := s
  have l := z.transfer h p (r.first_square c)
  have w := z.diagonal h p (s.closed h p (z.root_single h p v))
  have e := w.transfer h p (r.first_square d)
  by_contra! n
  rcases l.root_single h p n _ _ e with x|x|x
  · exact s.distinct (Subtype.ext x.1.symm)
  · exact (r.second d).ne x.1
  exact s.open_pair h p q v x.2.2.1

theorem SquareSyzygyAxis.Row.side_load (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (s : r.Row g t c d)
    (v : ((R₀) i).card < 8) : 8 ≤ ((R₀) c.val).card := by
  have z : (L₀) i (r.left c).val (r.right d).val := s
  have l := z.transfer h p (r.first_square c).rev
  have w := s.closed h p (z.root_single h p v)
  have t : SquareSyzygyMatched G c.val a (r.right d).val :=
    ⟨_,mem_common.mpr ⟨r.first c,(r.first_square c).2.2.2.1⟩,
      _,mem_common.mpr ⟨r.second c,w.2.2.2.2.1⟩,w.2.2.2.2.2.symm⟩
  by_contra! n
  have e := (l.forced_turns h p (l.root_single h p n) (squareSyzygy_matched_iff.mp t)).2
  rw [Diagonal.turn_symm h _ c.val a] at e
  have x : d.val ∈ tips G (r.right d).val a := mem_tips.mpr
    ⟨(r.second d).symm,_,mem_common.mpr ⟨w.2.2.2.1.symm,(r.first_square d).2.2.2.1⟩,r.first d⟩
  rw [← (Diagonal.full_turn h l.swap.flip.swap.1 l.swap.flip.1).mp e] at x
  exact s.open_pair h p q v (mem_common.mp x).2

end Conway99.Correspondence
