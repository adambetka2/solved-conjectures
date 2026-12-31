module

public import Conway99.SquareSyzygyRimTransfer

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (t : SquareSyzygyTheta B x z)
local notation "U₀" => squareSyzygyThetaSide B
local notation "H₀" => squareSyzygyCore B
local notation "J₀" => squareSyzygyRim B
local notation "R₀" => squareSyzygySurplus B

variable (h₂ : (squareSyzygySurplus B x z).card = 2)
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)
variable (k : SquareSyzygyColor B G c x z u v y₀)

structure SquareSyzygyArm (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z a b u v : W) : Prop where
  xa : B.Adj x a
  ab : B.Adj a b
  zb : B.Adj z b
  au : B.Adj a u
  bv : B.Adj b v
  mu : u ∈ squareSyzygyThetaSide B x z
  mv : v ∈ squareSyzygyThetaSide B z x

variable (l₀ : SquareSyzygyArm B x z a b u v)

include l₀ in
lemma SquareSyzygyArm.flip : SquareSyzygyArm B z x b a v u :=
  ⟨l₀.zb,l₀.ab.symm,l₀.xa,l₀.bv,l₀.au,l₀.mv,l₀.mu⟩

include r t in
lemma SquareSyzygyTheta.arm (m : B.Adj x a) (l : B.Adj a b) (n : B.Adj z b) :
    ∃ u v, SquareSyzygyArm B x z a b u v := by
  obtain ⟨u,d,e,f₁⟩ := r.third x a b
  obtain ⟨v,j,o,f₂⟩ := r.third z b a
  exact ⟨u,v,m,l,n,d,j,t.side_extra m n l d e f₁,t.flip.side_extra n m l.symm j o f₂⟩

include t r l₀ in
lemma SquareSyzygyArm.separate : ¬ B.Adj u v := by
  intro e
  have n : a ≠ v := fun q =>
    t.flip.off_core r l₀.mv (squareSyzygy_mem_core.mpr (.inr (.inr (q ▸ l₀.xa))))
  have d := t.long.branch l₀.au e n l₀.ab l₀.bv
  exact t.off_core r l₀.mu (squareSyzygy_mem_core.mpr (.inr (.inr (d.symm ▸ l₀.zb))))

include t r l₀ in
lemma SquareSyzygyArm.next (m : B.Adj u i) (n : i ≠ a) :
    i ∈ (J₀) x z ∪ (R₀) x z := by
  apply (t.outer r i).mpr
  intro q
  have x₀ := (r.layer_clear (squareSyzygy_mem_side.mp l₀.mu).1).1
  exact n (t.long.branch (t.stem r l₀.mu m.symm q) m.symm x₀ l₀.xa l₀.au)

include t r l₀ h p₀ k in
theorem SquareSyzygyArm.empty (n : ((R₀) x z).card = 0) (m : G.Adj (c x) y₀) :
    G.Adj (c b) y₀ := by
  have d : c u ≠ y₀ := by
    obtain ⟨i,e₁,e₂,z₁⟩ := squareSyzygy_mem_layer.mp (squareSyzygy_mem_side.mp l₀.mu).1
    exact fun f₁ => (mem_across.mp (r.corner e₁ e₂ z₁)).2 (f₁.symm ▸ m)
  have f₁ : f u a = y₀ := by
    apply r.transfer h p₀ l₀.au.symm d
    intro i p q
    have e := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp p
    have w := l₀.next r t e q
    rw [card_eq_zero.mp n,union_empty] at w
    exact k _ w e.ne.symm (fun g => l₀.separate r t (g ▸ e))
  have o : b ≠ u := fun g => t.off_core r l₀.mu
    (squareSyzygy_mem_core.mpr (.inr (.inr (g ▸ l₀.zb))))
  rw [← f₁,r.reflected l₀.au.symm]
  exact r.linked l₀.ab.symm l₀.au o

include t r l₀ h₂ k h p₀ in
theorem SquareSyzygyArm.filled : G.Adj (c a) y₀ := by
  obtain ⟨w,m,e⟩ := t.surplus_next r h₂ (mem_union_left _ l₀.mu)
  have n : a ≠ w := fun p => (squareSyzygy_mem_surplus.mp m).1
    (squareSyzygy_mem_core.mpr (.inl (.inr (p ▸ l₀.xa))))
  rw [← t.rim_transfer r h₂ h p₀ k m e,r.reflected e]
  exact r.linked l₀.au e.symm n

end Conway99.Correspondence
