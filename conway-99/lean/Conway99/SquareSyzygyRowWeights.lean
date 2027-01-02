module

public import Conway99.SquareSyzygyRowOverlap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓡" => squareSyzygyFormRow (V:=V)
variable {S T : Submodule ℚ (Matrix V V ℚ)}
local notation "𝓓" => squareSyzygyDelete (V:=V)
local notation "𝓑" => squareSyzygyRowRank (V:=V)
local notation "𝓛" => G.neighborFinset

noncomputable def squareSyzygyVertexWeight (x : V) : ℚ := ((Fintype.equivFin V x).val : ℚ)

omit [DecidableEq V] in
lemma squareSyzygy_vertex_injective : Function.Injective (squareSyzygyVertexWeight (V:=V)) := by
  intro i j e
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  exact Nat.cast_injective (R:=ℚ) e

lemma SquareSyzygyCopy.corner (p : SquareSyzygyCopy G S) (h : G.IsSRGWith 99 14 1 2)
    (b : Z ∈ squareSyzygyDelete S x) (e : G.Adj x i) (f : G.Adj x j) :
    Z i j = 0 := by
  obtain ⟨q,d⟩ := squareSyzygy_member_delete.mp b
  by_cases u : i = j
  · rw [u,p.diag Z q]
  by_cases v : G.Adj i j
  · exact p.edge Z q v
  obtain ⟨y,a,c⟩ := exists_mem_ne (show 1 < (common G i j).card by
    rw [two h (mem_across.mpr ⟨u,v⟩)]; decide) x
  have t := mem_common.mp a
  exact p.flip _ q ⟨u,c.symm,e.symm,f,t.2,t.1.symm⟩ (d y)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma SquareSyzygyCopy.read (p : SquareSyzygyCopy G S)
    (d : X ∈ S) (e : Y ∈ S) (r : V → ℚ)
    (b : ∀ i j, G.Adj x i → G.Adj x j → (X + r i • Y) i j = 0)
    (q : circuit G x i y j) : X x y + r i * Y x y = 0 := by
  have m : X + r i • Y ∈ S := S.add_mem d (S.smul_mem _ e)
  exact p.flip _ m q (b i j q.2.2.1 q.2.2.2.2.2.symm)

theorem SquareSyzygyCopy.two_rows (p : SquareSyzygyCopy G S)
    (h : G.IsSRGWith 99 14 1 2) (d : X ∈ S) (e : Y ∈ S)
    {r : V → ℚ} (a : Function.Injective r)
    (b : ∀ i j, G.Adj x i → G.Adj x j → (X + r i • Y) i j = 0) :
    (∀ y, X x y = 0) ∧ (∀ y, Y x y = 0) := by
  suffices ∀ y, X x y = 0 ∧ Y x y = 0 from ⟨fun y => (this y).1,fun y => (this y).2⟩
  intro y
  by_cases u : x = y
  · rw [u]
    exact ⟨p.diag _ d _,p.diag _ e _⟩
  by_cases v : G.Adj x y
  · exact ⟨p.edge _ d v,p.edge _ e v⟩
  obtain ⟨i,j,q⟩ := circuit_of_across h (mem_across.mpr ⟨u,v⟩)
  have f := p.read d e r b q
  have g := p.read d e r b q.rev
  have t : (r i - r j) * Y x y = 0 := by rw [sub_mul]; linarith
  have w := (mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr (a.ne q.2.1))
  rw [w,mul_zero,add_zero] at f
  exact ⟨f,w⟩

end Conway99.Correspondence
