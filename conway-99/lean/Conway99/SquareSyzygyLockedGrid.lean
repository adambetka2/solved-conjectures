module

public import Conway99.SquareSyzygyLockedRows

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

theorem SquareSyzygyLevel.locked_grid (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) (v : (τ₀) i j k = 2)
    (q : SquareSyzygyLocked G i j k) (n : SquareSyzygyLocked G i k j) :
    Diagonal.frame G i j k ∈ Diagonal.grids G := by
  obtain ⟨a,l,b,m,w⟩ := squareSyzygy_matched_iff.mpr (show 0 < (τ₀) i j k by omega)
  obtain ⟨r,c,d,rfl,rfl,z⟩ := s.chart h l m w
  have t := z.locked_square h ((z.double_iff h).mp v) q n
  have e := squareSyzygy_overlap_count h t i
  rw [← SquareSyzygyAxis.Row.links h r c d,inter_self,SquareSyzygyLevel.four h s,
    Diagonal.turn_symm h _ _ i,Diagonal.turn_symm h (r.right d).val (r.left c).val i] at e
  have l := Diagonal.turn_bounds h s.flip.1 (r.right d).val
  have u := Diagonal.turn_bounds h s.swap.flip.1 (r.left c).val
  exact Diagonal.triple_grid h s.1 s.2.1 ⟨v,by omega,by omega⟩

theorem SquareSyzygyLevel.double_twelve (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (s : (L₀) i j k)
    (v : (τ₀) i j k = 2) : 12 ≤ ((R₀) i).card := by
  by_contra! n
  exact q _ _ _ s (s.locked_grid h v (s.locked h p n) (s.swap.locked h p n))

theorem SquareSyzygyLevel.unlocked (h : G.IsSRGWith 99 14 1 2)
    (q : (F₀)) (s : (L₀) i j k) (v : (τ₀) i j k = 2) :
    ¬SquareSyzygyLocked G i j k ∨ ¬SquareSyzygyLocked G i k j := by
  by_contra! n
  exact q _ _ _ s (s.locked_grid h v n.1 n.2)

end Conway99.Correspondence
