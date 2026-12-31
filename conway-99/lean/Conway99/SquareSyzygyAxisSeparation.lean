module

public import Conway99.SquareSyzygyFieldMoves

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

open Rigidity
variable {h : G.IsSRGWith 99 14 1 2}
local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓧" => squareSyzygyFields h univ
local notation "κ₀" => LinearMap.ker (squareSyzygyBlockTest h univ)
variable {r : SquareSyzygyAxis G i a b} {c d e l : ↥(exterior G i a b)}

local notation "Φ" => squareSyzygyFieldAt (V:=V)

lemma squareSyzygy_side_cross (h : G.IsSRGWith 99 14 1 2)
    (l : G.Adj i a) (m : G.Adj i b) (w : G.Adj a b)
    (q : c.val ∈ exterior G i a b) (t : j ∈ exterior G a i b)
    (u : d.val ∈ exterior G i a b) (s : G.Adj d.val j) (n : c ≠ d) :
    j ∈ across G c.val := by
  refine mem_across.mpr ⟨?_,fun p => n (Subtype.ext ?_)⟩
  · intro y
    have e := (mem_across.mp (side_apart h l m w t)).2
    exact e (y ▸ ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp
      (mem_erase.mp (mem_erase.mp q).2).2))
  exact (Transport.other_corner h l.symm w m t).unique ⟨q,p.symm⟩ ⟨u,s.symm⟩

lemma SquareSyzygyAxis.apart_left (h : G.IsSRGWith 99 14 1 2)
    (r : SquareSyzygyAxis G i a b) (n : c ≠ d) :
    (r.left d).val ∈ across G c.val :=
  squareSyzygy_side_cross h r.ia r.ib r.ab c.property (r.left d).property
    d.property (r.first d) n

lemma SquareSyzygyAxis.apart_right (h : G.IsSRGWith 99 14 1 2)
    (r : SquareSyzygyAxis G i a b) (n : c ≠ d) :
    (r.right d).val ∈ across G c.val := by
  have t : (r.right d).val ≠ c.val := by
    intro e
    have w := (mem_across.mp (side_apart h r.ib r.ia r.ab.symm (r.right d).property)).2
    exact w (e.symm ▸ (r.first_square c).2.2.2.2.2.symm)
  refine mem_across.mpr ⟨t.symm,fun p => n (Subtype.ext ?_)⟩
  apply (Transport.other_corner h r.ib.symm r.ab.symm r.ia (r.right d).property).unique
  · exact ⟨by rw [squareSyzygy_exterior_rev]; exact c.property,p.symm⟩
  exact ⟨by rw [squareSyzygy_exterior_rev]; exact d.property,(r.second d).symm⟩

lemma SquareSyzygyAxis.apart_bridge (h : G.IsSRGWith 99 14 1 2)
    (r : SquareSyzygyAxis G i a b) (n : c ≠ r.move d) :
    (r.left c).val ∈ across G (r.right d).val := by
  refine mem_across.mpr ⟨(r.separated h c d).symm,fun p => n (r.left.injective (Subtype.ext ?_))⟩
  have u : (r.right d).val ∈ exterior G b a i := by
    rw [squareSyzygy_exterior_rev]
    exact (r.right d).property
  apply (Transport.other_corner h r.ab.symm r.ib.symm r.ia.symm u).unique
  · exact ⟨by rw [squareSyzygy_exterior_rev]; exact (r.left c).property,p⟩
  exact ⟨by rw [squareSyzygy_exterior_rev]; exact (r.left (r.move d)).property,r.bridge d⟩

end Conway99.Correspondence
