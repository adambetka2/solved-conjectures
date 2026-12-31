module

public import Conway99.SquareSyzygyLockedGrid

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
variable {c d e f w l : V}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

lemma squareSyzygy_one_turn (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) (v : (τ₀) i j k ≠ 2) (l : a ∈ common G i j)
    (m : b ∈ common G i k) (w : G.Adj a b) : (τ₀) i j k = 1 := by
  have t := squareSyzygy_matched_iff.mp
    (show SquareSyzygyMatched G i j k from ⟨_,l,_,m,w⟩)
  have r := Diagonal.turn_bounds h s.1 k
  omega

lemma squareSyzygy_unique_match (h : G.IsSRGWith 99 14 1 2)
    (n : (τ₀) i j k = 1) (l : a ∈ common G i j) (m : b ∈ common G i k) (w : G.Adj a b)
    (v : c ∈ common G i j) (p : d ∈ common G i k) (r : G.Adj c d) :
    a = c ∧ b = d := by
  rw [Diagonal.turn,hit_eq] at n
  have t : (tips G i j ∩ G.neighborFinset k).card ≤ 1 := by omega
  have e : b = d := card_le_one.mp t _ (mem_inter.mpr ⟨mem_tips.mpr
    ⟨(mem_common.mp m).1,a,l,w.symm⟩,by simpa using (mem_common.mp m).2⟩)
    _ (mem_inter.mpr ⟨mem_tips.mpr ⟨(mem_common.mp p).1,c,v,r.symm⟩,
      by simpa using (mem_common.mp p).2⟩)
  subst d
  exact ⟨Diagonal.unique h (mem_common.mp m).1 (mem_common.mp l).1 w.symm
    (mem_common.mp v).1 r.symm,rfl⟩

def SquareSyzygyEscape (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k x y : V) :=
  ∃ a b w, a ∈ common G i x ∧ circuit G i b y w ∧ G.Adj a b ∧
    circuit G i a j w ∧ circuit G b a x k

theorem SquareSyzygyEscape.inverse (h : G.IsSRGWith 99 14 1 2)
    (n : (τ₀) i x y = 1) (s : SquareSyzygyEscape G i j k x y)
    (z : SquareSyzygyEscape G i u v x y) : (j,k) = (u,v) := by
  obtain ⟨a,b,w,l,m,p,q,r⟩ := s
  obtain ⟨c,d,e,f,t,o,g,k⟩ := z
  have s : b ∈ common G i y := by rw [m.parents h]; simp
  have z : d ∈ common G i y := by rw [t.parents h]; simp
  obtain ⟨rfl,rfl⟩ := squareSyzygy_unique_match h n l s p f z o
  have a := squareSyzygy_last_corner h m t
  subst e
  exact Prod.ext (squareSyzygy_last_corner h q.rot.rev g.rot.rev)
    (squareSyzygy_last_corner h r k)

theorem SquareSyzygyLevel.escape (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) (v : (τ₀) i j k = 2)
    (n : ¬SquareSyzygyLocked G i j k) :
    ∃ x y, (L₀) i x y ∧ (τ₀) i x y = 1 ∧ SquareSyzygyEscape G i j k x y := by
  unfold SquareSyzygyLocked at n
  push Not at n
  obtain ⟨a,b,r,c,d,rfl,rfl,l⟩ := n
  have z : r.Row g t c d := s
  have q := (z.preserve_iff h p ((z.double_iff h).mp v)).not.mpr l
  have t := z.step h p
  have e : a ∈ common G i (r.left (r.move d)).val := by
    rw [(r.first_square (r.move d)).parents h]; simp
  have u : b ∈ common G i (r.right c).val := by rw [(r.second_square c).parents h]; simp
  exact ⟨_,_,t,squareSyzygy_one_turn h t q e u r.ab,
    a,b,c.val,e,r.second_square c,r.ab,r.first_square c,(r.middle_square d).rot⟩

end Conway99.Correspondence
