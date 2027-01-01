module

public import Conway99.LineStarArray

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

lemma lineStar_ends (r : R) (u : G.Adj x i) (v : G.Adj x j) (e : G.Adj i j) :
    ∃ a : Fin 7, (i = r.pt a false ∧ j = r.pt a true) ∨
      (i = r.pt a true ∧ j = r.pt a false) := by
  obtain ⟨a,s,eq⟩ := r.onto _ u
  subst i
  have K := Diagonal.unique r.h u v e (r.touch a (!s)) (r.flip a s)
  cases s
  · exact ⟨a,Or.inl ⟨rfl,K⟩⟩
  · exact ⟨a,Or.inr ⟨rfl,K⟩⟩

theorem lineStar_zero_sum (r : R) (t : ℚ) (p : X ∈ C) (a : Fin 7) :
    ∑ b, lineStarArray r t X a b = 0 := by
  have e := (closed_period_iff r.h).mp p
  have u := r.touch a false
  have v := r.touch a true
  have w := lineStar_pair r a
  have s := dual_product_symm r.h e.1.1.1
  have t₁ := e.2 u v w
  have t₂ := e.2 v u w.symm
  rw [lineStarArray_total r t e.1,lineStarLoad_apply,s.apply x (r.pt a false),
    s.apply x (r.pt a true)]
  rw [s.apply (r.pt a false) (r.pt a true)] at t₂
  linarith

lemma lineStar_opposite (r : R) (p : X ∈ P) (u : G.Adj x i) (v : G.Adj x j)
    (e : G.Adj i j) (w : ∀ a, ∑ b, lineStarArray r t X a b = 0) :
    2 * (X * A) i j = (X * A) i x + (X * A) j x := by
  obtain ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := lineStar_ends r u v e
  · have H := w a
    rw [lineStarArray_total r t p,lineStarLoad_apply] at H
    exact sub_eq_zero.mp H
  · have H := w a
    rw [lineStarArray_total r t p,lineStarLoad_apply] at H
    rw [(dual_product_symm r.h p.1.1).apply (r.pt a false) (r.pt a true),add_comm]
    exact sub_eq_zero.mp H

theorem lineStar_closed_iff (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P)
    (roots : ∀ x, Cells.Root G x false) (s : V → ℚ) :
    X ∈ C ↔ ∀ x a, ∑ b, lineStarArray (roots x) (s x) X a b = 0 := by
  refine ⟨fun q x a => lineStar_zero_sum (roots x) (s x) q a, ?_⟩
  intro u
  apply (closed_period_iff h).mpr
  refine ⟨p,?_⟩
  intro i j k e v w
  have d := lineStar_opposite (roots i) p e v w (u i)
  have f := lineStar_opposite (roots j) p e.symm w v (u j)
  have z := dual_product_symm h p.1.1
  rw [z.apply i j,z.apply i k] at d
  rw [z.apply j k] at f
  linarith

end Conway99.Correspondence
