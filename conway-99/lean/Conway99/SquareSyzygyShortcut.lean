module

public import Conway99.SquareSyzygyChartOrder

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)

local notation "C₀" => univ.image c
local notation "Y₀" => squareSyzygyChartLabels B f

variable (n₁ : Fintype.card W < 18)
local notation "D₀" => squareSyzygyDistant B

structure SquareSyzygyShortcut (B : _root_.SimpleGraph W) (G : _root_.SimpleGraph V)
    (c : W → V) (x a b z : W) : Prop where
  start : B.Adj x a
  central : B.Adj a b
  finish : B.Adj b z
  left : x ≠ b
  right : a ≠ z
  closes : G.Adj (c x) (c z)

variable (e₀ : SquareSyzygyShortcut B G c x a b z)

include e₀ in
omit [Fintype W] [DecidableEq W] [DecidableRel B.Adj] [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] in
lemma SquareSyzygyShortcut.flip : SquareSyzygyShortcut B G c z b a x :=
  ⟨e₀.finish.symm,e₀.central.symm,e₀.start.symm,e₀.right.symm,e₀.left.symm,e₀.closes.symm⟩

include r e₀ in
omit [DecidableEq W] in
theorem SquareSyzygyChart.shortcut_triangle :
    G.Adj (c x) (f a b) ∧ G.Adj (c z) (f a b) :=
  mem_common.mp (r.three e₀.start e₀.central e₀.left e₀.finish e₀.right).2

include r e₀ h p₀ in
lemma SquareSyzygyChart.shortcut_label (m : B.Adj a u) (l : x ≠ u) (d : b ≠ u) :
    f a u = c z := by
  apply r.transfer h p₀ m (mem_across.mp (r.corner e₀.central e₀.finish e₀.right)).1
  intro i e q
  rw [r.neighbors e₀.start.symm e₀.central m e₀.left l d,
    mem_insert,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl
  · exact e₀.closes
  · exact r.side e₀.finish
  exact (q rfl).elim

include r e₀ h p₀ in
theorem SquareSyzygyChart.shortcut_turn :
    ∃ p i, SquareSyzygyShortcut B G c x a p i ∧ b ≠ p ∧
      c i = f a b ∧ f a p = c z := by
  obtain ⟨p,m,l,d⟩ := r.third x a b
  have t := r.shortcut_triangle e₀
  have v := r.shortcut_label h p₀ e₀ m l d
  have u : G.Adj (f p a) (f a b) := by rw [r.reflected m.symm,v]; exact t.2
  obtain ⟨i,w,q,k⟩ := r.reach h p₀ m.symm (r.linked m.symm e₀.central d.symm) u
  exact ⟨p,i,⟨e₀.start,m,w,l,q.symm,by rw [k]; exact t.1⟩,d,k,v⟩

end Conway99.Correspondence
