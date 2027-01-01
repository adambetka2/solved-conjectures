module

public import Conway99.SquareSyzygyClawRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

variable {S : Finset V} {w c d l r : V}
local notation "δ₀" => squareSyzygyExtend G
local notation "I₀" => SquareSyzygyClaw G g t
local notation "F₀" => SquareSyzygyFlag G g t
local notation "S₀" => squareSyzygySource G
local notation "W₀" => squareSyzygyClaws G g t
local notation "c₀" => squareSyzygyCenter G g t
variable {X Y Z : ↥(squareSyzygyClaws G g t)}
open scoped Classical
local notation "B₀" => squareSyzygyClawGraph G g t
local notation "A₀" => @squareSyzygyAux V _ _ G _ g t
variable {h : G.IsSRGWith 99 14 1 2}
local notation "T₀" => squareSyzygyLevelRows h g t
variable {U Z' : ↥(squareSyzygyClaws G g t)}

lemma SquareSyzygyFlag.isolated (p : (F₀) x a y) (m : i ∈ ({x,a,y} : Finset V)) :
    ¬ G.Adj y i := squareSyzygy_isolated (mem_across.mp p.2.1).2 (mem_across.mp p.2.2.1).2 m

lemma SquareSyzygyFlag.recover (p : (F₀) x a y) (q : (F₀) u b z)
    (e : ({x,a,y} : Finset V) = {u,b,z}) :
    y = z ∧ ((x = u ∧ a = b) ∨ (x = b ∧ a = u)) := by
  have n : x ≠ z := fun l => q.isolated (i:=a) (by rw [← e]; simp) (l ▸ p.1)
  have m : a ≠ z := fun l => q.isolated (i:=x) (by rw [← e]; simp) (l ▸ p.1.symm)
  have d : z ∈ ({x,a,y} : Finset V) := by rw [e]; simp
  simp only [mem_insert,mem_singleton] at d
  refine ⟨((d.resolve_left n.symm).resolve_left m.symm).symm,?_⟩
  have r : ({u,b,z} : Finset V) = {z,u,b} := by rw [pair_comm b z,insert_comm u z]
  exact squareSyzygy_pair_in (by rw [← r,← e]; simp) (by rw [← r,← e]; simp) n m p.1.ne

lemma SquareSyzygyStep.recover (p : SquareSyzygyStep X Y y) (q : SquareSyzygyStep U Z z)
    (a : (c₀) X = (c₀) U) (b : (c₀) Y = (c₀) Z) (e : y = z) : X = U ∧ Y = Z := by
  apply And.intro
  · apply Subtype.ext
    exact Prod.ext a (by rw [p.2.1,q.2.1,a,b,e])
  apply Subtype.ext
  exact Prod.ext b (by rw [p.2.2,q.2.2,a,b,e])

theorem squareSyzygy_claw_edge_unique
    (p : SquareSyzygyStep X Y y) (q : SquareSyzygyStep U Z z)
    (d : ({(c₀) X,(c₀) Y,y} : Finset V) = {(c₀) U,(c₀) Z,z}) : s(X,Y) = s(U,Z) := by
  obtain ⟨e,⟨a,b⟩|⟨a,b⟩⟩ := p.1.recover q.1 d
  · obtain ⟨rfl,rfl⟩ := p.recover q a b e
    rfl
  obtain ⟨rfl,rfl⟩ := p.recover q.swap a b e
  exact Sym2.eq_swap

def SquareSyzygyClawEdge (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ)
    (e : Sym2 ↥(squareSyzygyClaws G g t)) (S : Finset V) : Prop :=
  ∃ X Y y, SquareSyzygyStep X Y y ∧ e = s(X,Y) ∧ S = {squareSyzygyCenter G g t X,
    squareSyzygyCenter G g t Y,y}

theorem squareSyzygy_claw_edge (h : G.IsSRGWith 99 14 1 2)
    (e : Sym2 ↥(W₀)) (m : e ∈ (B₀).edgeFinset) :
    ∃ S ∈ squareSyzygyLevelRows h g t, SquareSyzygyClawEdge G g t e S ∧
      ∃ i ∈ S, ∃ j ∈ S, G.Adj i j := by
  induction e using Sym2.inductionOn with
  | mk X Y =>
    have u := (_root_.SimpleGraph.mem_edgeSet _).mp (_root_.SimpleGraph.mem_edgeFinset.mp m)
    have p := squareSyzygy_step u
    exact ⟨_,p.1.row h,⟨X,Y,_,p,rfl,rfl⟩,_,by simp,_,by simp,p.1.1⟩

end Conway99.Correspondence
