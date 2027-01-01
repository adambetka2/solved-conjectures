module

public import Conway99.SquareSyzygyOuterOrbit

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

variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)

variable (r : SquareSyzygyOrbit B G f)
  (p₁ : SquareSyzygyRing B x a b z i)

include r h p₁ in
theorem SquareSyzygyOrbit.no_pentagon : False := by
  obtain ⟨i₀,l₀,u₀,v₀⟩ := r.third x a b
  obtain ⟨i₁,l₁,u₁,v₁⟩ := r.third a b z
  obtain ⟨i₂,l₂,u₂,v₂⟩ := r.third b z i
  obtain ⟨i₃,l₃,u₃,v₃⟩ := r.third z i x
  obtain ⟨i₄,l₄,u₄,v₄⟩ := r.third i x a
  have a₀ := r.ring_ne p₁
  have a₁ := r.ring_ne p₁.turn
  have a₂ := r.ring_ne p₁.turn.turn
  have a₃ := r.ring_ne p₁.turn.turn.turn
  have a₄ := r.ring_ne p₁.turn.turn.turn.turn
  have q : SquareSyzygyBelt G (f x a) (f a b) (f b z) (f z i) (f i x)
      (f a i₀) (f b i₁) (f z i₂) (f i i₃) (f x i₄) :=
    ⟨r.link p₁.xa p₁.ab p₁.bz a₀ a₁ l₀ l₁ u₀ v₀ u₁,
      r.link p₁.ab p₁.bz p₁.zi a₁ a₂ l₁ l₂ u₁ v₁ u₂,
      r.link p₁.bz p₁.zi p₁.ix a₂ a₃ l₂ l₃ u₂ v₂ u₃,
      r.link p₁.zi p₁.ix p₁.xa a₃ a₄ l₃ l₄ u₃ v₃ u₄,
      r.link p₁.ix p₁.xa p₁.ab a₄ a₀ l₄ l₀ u₄ v₄ u₀⟩
  exact q.impossible h

include r h in
theorem SquareSyzygyOrbit.no_layer_edge (v : a ∈ squareSyzygyLayer B x)
    (w : b ∈ squareSyzygyLayer B x) : ¬ B.Adj a b := by
  intro u
  obtain ⟨i,s,p,_⟩ := squareSyzygy_mem_layer.mp v
  obtain ⟨j,q,k,_⟩ := squareSyzygy_mem_layer.mp w
  exact r.no_pentagon h (show SquareSyzygyRing B i a b j x from ⟨p,u,k.symm,q.symm,s⟩)

end Conway99.Correspondence
