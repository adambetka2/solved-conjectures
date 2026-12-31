module

public import Conway99.SquareSyzygyAxisSeparation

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

local notation "U" => exterior G i a b
def SquareSyzygyAxis.step (r : SquareSyzygyAxis G i a b) : Equiv.Perm (↥(U) × ↥(U)) where
  toFun p := (r.move p.2,p.1)
  invFun p := (p.2,r.move.symm p.1)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def SquareSyzygyAxis.cost (r : SquareSyzygyAxis G i a b)
    (Y : ↥(𝓧)) (p : ↥(U) × ↥(U)) : ℚ :=
  (Φ) h Y (r.right p.2).val i (r.left p.1).val +
  (Φ) h Y p.1.val (r.right p.2).val a +
  (Φ) h Y (r.left (r.move p.2)).val p.1.val b

omit [Fintype V] in
lemma squareSyzygy_cost_rotate (x y z : V) :
    ({x,y,z} : Finset V) = {y,z,x} := by
  ext
  simp
  tauto

lemma SquareSyzygyAxis.cost_difference (r : SquareSyzygyAxis G i a b)
    (Y : ↥(𝓧)) (f : Finset V → ℚ)
    (w : ∀ i j u k v, circuit G j u k v →
      (j ∈ across G i ∧ k ∈ across G i ∨ u ∈ across G i ∧ v ∈ across G i) →
      (Φ) h Y i j k = f {i,j,k} - f {i,u,v}) (p : ↥(U) × ↥(U))
    (n : r.step p ≠ p) :
    r.cost Y p = f {i,(r.left p.1).val,(r.right p.2).val} -
      f {i,(r.left (r.move p.2)).val,(r.right p.1).val} := by
  obtain ⟨c,d⟩ := p
  have t : c ≠ d ∨ c ≠ r.move d := or_iff_not_imp_left.mpr fun w u =>
    n (Prod.ext u.symm (not_not.mp w))
  have p := w (r.right d).val _ _ _ _ (r.first_square c)
  have q := w c.val _ _ _ _ (r.middle_square d)
  have s := w (r.left (r.move d)).val _ _ _ _ (r.second_square c).rot.rot.rot
  have z := p (by
    rcases t with l|l
    · exact Or.inr ⟨reverse (side_apart h r.ab r.ia.symm r.ib.symm
        (by rw [squareSyzygy_exterior_rev]; exact (r.right d).property)),
        reverse (r.apart_right h l)⟩
    exact Or.inl ⟨reverse (side_apart h r.ib r.ia r.ab.symm (r.right d).property),
      r.apart_bridge h l⟩)
  have y := q (by
    rcases t with l|l
    · exact Or.inl ⟨r.apart_right h l,reverse (side_apart h r.ia.symm r.ab r.ib c.property)⟩
    exact Or.inr ⟨reverse (side_apart h r.ib.symm r.ab.symm r.ia
      (by rw [squareSyzygy_exterior_rev]; exact c.property)), r.apart_left h l⟩)
  have x := s (by
    rcases t with l|l
    · exact Or.inr ⟨reverse (side_apart h r.ia r.ib r.ab (r.left (r.move d)).property),
        reverse (r.apart_bridge h (r.move.injective.ne l.symm))⟩
    exact Or.inl ⟨reverse (r.apart_left h l),reverse (side_apart h r.ab.symm r.ib.symm r.ia.symm
      (by rw [squareSyzygy_exterior_rev]; exact (r.left (r.move d)).property))⟩)
  change (Φ) h Y (r.right d).val i (r.left c).val + (Φ) h Y c.val (r.right d).val a +
    (Φ) h Y (r.left (r.move d)).val c.val b = _
  rw [z,y,x,squareSyzygy_cost_rotate (r.right d).val i,
    ← squareSyzygy_cost_rotate c.val (r.right d).val a,
    squareSyzygy_cost_rotate (r.left (r.move d)).val c.val b,
    insert_comm (r.left (r.move d)).val i]
  ring

end Conway99.Correspondence
