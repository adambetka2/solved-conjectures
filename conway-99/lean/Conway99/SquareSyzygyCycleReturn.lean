module

public import Conway99.SquareSyzygyCycleChart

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
  (s : circuit B x a z b)

include r h p₀ s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.tip_ne : f x a ≠ f x b := by
  intro l
  have d := (r.tip s.rev).1
  rw [← l] at d
  have v := r.tip_far h p₀ s.rot.rev
  rw [r.reflected s.2.2.1.symm] at v
  exact v d

include r h p₀ s in
lemma SquareSyzygyChart.tip_neighbor (m : B.Adj x w) (n : a ≠ w) (d : b ≠ w) :
    ∃ i, B.Adj w i ∧ i ≠ x ∧ c i = f x a := by
  have l := r.outward h p₀ s m n d
  apply r.reach h p₀ m.symm (r.linked m.symm s.2.2.1 n.symm)
  rw [r.reflected m.symm,l]
  exact (r.tip s).2

include r h p₀ s in
theorem SquareSyzygyChart.tip_step :
    ∃ w i, B.Adj w i ∧ c i = f x a ∧ f w i = c a := by
  obtain ⟨w,m,n,d⟩ := r.third a x b
  obtain ⟨i,p,q,l⟩ := r.tip_neighbor h p₀ s m n d
  obtain ⟨j,u,v,k₁⟩ := r.tip_neighbor h p₀ s.rev m d n
  have k₂ : i ≠ j := fun z₁ => r.tip_ne h p₀ s (l.symm.trans ((congrArg c z₁).trans k₁))
  refine ⟨w,i,p,l,?_⟩
  apply r.transfer h p₀ p (mem_across.mp (r.corner m.symm s.2.2.1 n.symm)).1
  intro z₁ e₁ e₂
  rw [r.neighbors m.symm u p v.symm q.symm k₂.symm,mem_insert,mem_insert,mem_singleton] at e₁
  rcases e₁ with rfl|rfl|rfl
  · exact r.side s.2.2.1
  · rw [k₁]
    exact (r.tip s.rev).1.symm
  exact (e₂ rfl).elim

include r h p₀ s in
theorem SquareSyzygyChart.tip_return :
    ∃ i j, B.Adj i j ∧ c i = f x a ∧ c j = c z := by
  obtain ⟨w,i,p,l,q⟩ := r.tip_step h p₀ s
  have d : G.Adj (c i) (c z) := by rw [l]; exact (r.tip s).2.symm
  have k₁ : G.Adj (f i w) (c z) := by rw [r.reflected p.symm,q]; exact r.side s.2.2.2.1
  obtain ⟨j,u,_,v⟩ := r.reach h p₀ p.symm d k₁
  exact ⟨i,j,u,l,v⟩

end Conway99.Correspondence
