module

public import Conway99.SquareSyzygyClawMoves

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

def SquareSyzygyStep (X Y : ↥(squareSyzygyClaws G g t)) (y : V) :=
  (F₀) ((c₀) X) ((c₀) Y) y ∧ X.val.2 = (S₀) ((c₀) X) ((c₀) Y) y ∧
  Y.val.2 = (S₀) ((c₀) Y) ((c₀) X) y

lemma SquareSyzygyStep.swap (m : SquareSyzygyStep X Y y) : SquareSyzygyStep Y X y :=
  ⟨m.1.reverse,m.2.2,m.2.1⟩

noncomputable def squareSyzygyClawGraph (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : _root_.SimpleGraph ↥(squareSyzygyClaws G g t) where
  Adj X Y := ∃ y, SquareSyzygyStep X Y y
  symm := ⟨by rintro X Y ⟨y,m⟩; exact ⟨y,m.swap⟩⟩
  loopless := ⟨by rintro X ⟨y,m⟩; exact m.1.1.ne rfl⟩

noncomputable def squareSyzygyAux (X Y : ↥(squareSyzygyClaws G g t)) : V :=
  if e : ∃ y, SquareSyzygyStep X Y y then e.choose else (c₀) X

local notation "B₀" => squareSyzygyClawGraph G g t

lemma squareSyzygy_step (m : (B₀).Adj X Y) : SquareSyzygyStep X Y (squareSyzygyAux X Y) := by
  change ∃ y, SquareSyzygyStep X Y y at m
  rw [squareSyzygyAux,dite_eq_left m]
  exact m.choose_spec

lemma squareSyzygy_neighbor_leaf (m : (B₀).Adj X Y) : (c₀) Y ∈ X.val.2 := by
  rw [(squareSyzygy_step m).2.1,squareSyzygySource]
  exact mem_insert_self _ _

lemma squareSyzygy_aux_symm (h : G.IsSRGWith 99 14 1 2)
    (m : (B₀).Adj X Y) : squareSyzygyAux X Y = squareSyzygyAux Y X := by
  have p := squareSyzygy_step m
  have q := (squareSyzygy_step m.symm).swap
  exact p.1.determined h q.1 (p.2.1.symm.trans q.2.1)

theorem squareSyzygy_neighbor_unique (h : G.IsSRGWith 99 14 1 2)
    (m : (B₀).Adj X Y) (n : (B₀).Adj X Z) (e : (c₀) Y = (c₀) Z) :
    Y = Z := by
  have p := squareSyzygy_step m
  have q := squareSyzygy_step n
  obtain ⟨q₁,q₂,q₃⟩ := q
  rw [← e] at q₁ q₂ q₃
  have a := p.1.determined h q₁ (p.2.1.symm.trans q₂)
  apply Subtype.ext
  exact Prod.ext e (by rw [q₃,← a,p.2.2])

theorem squareSyzygy_neighbor_exists (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : a ∈ X.val.2) :
    ∃ Y, (B₀).Adj X Y ∧ (c₀) Y = a := by
  obtain ⟨y,u,v⟩ := (squareSyzygy_claw_vertex X).move h p m
  let Y : ↥(W₀) := ⟨(a,(S₀) a ((c₀) X) y),
    squareSyzygy_mem_claws.mpr (u.reverse.source h p)⟩
  exact ⟨Y,⟨y,u,v,rfl⟩,rfl⟩

end Conway99.Correspondence
