module

public import Conway99.SquareSyzygyCycleReturn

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

include r in
omit [DecidableEq W] in
lemma SquareSyzygyChart.independent (m : B.Adj i x) (n : B.Adj x b) : ¬ G.Adj (c i) (c b) := by
  by_cases e : i = b
  · rw [e]
    exact G.loopless.irrefl _
  exact (mem_across.mp (r.corner m n e)).2

omit [DecidableEq W] [Fintype V] in
lemma squareSyzygy_two_preimages (d : i ≠ j) (m : c i = y₀) (n : c j = y₀) :
    2 ≤ (univ.filter fun p => c p = y₀).card := by
  classical
  rw [← card_pair d]
  apply card_le_card
  intro l e
  rcases mem_insert.mp e with rfl|e
  · exact mem_filter.mpr ⟨mem_univ _,m⟩
  rw [mem_singleton.mp e]
  exact mem_filter.mpr ⟨mem_univ _,n⟩

include r h p₀ s in
lemma SquareSyzygyChart.two_centers : 2 ≤ (univ.filter fun i => c i = c z).card := by
  obtain ⟨i,j,e,l,q⟩ := r.tip_return h p₀ s
  apply squareSyzygy_two_preimages (i:=j) (j:=z) _ q rfl
  intro m
  have d := r.independent (show B.Adj i z from m ▸ e) s.2.2.2.2.1
  rw [l] at d
  exact d (r.tip s).1.symm

include r h p₀ s in
lemma SquareSyzygyChart.two_tips : 2 ≤ (univ.filter fun i => c i = f x a).card := by
  obtain ⟨i,j,e,l,q⟩ := r.tip_return h p₀ s
  obtain ⟨u,v,p,m,n⟩ := r.tip_return h p₀ s.rot.rev
  rw [r.reflected s.2.2.1.symm] at m
  apply squareSyzygy_two_preimages (i:=i) (j:=u) _ l m
  intro d
  have t := r.independent e.symm (show B.Adj i v from d.symm ▸ p)
  rw [q,n] at t
  exact t (r.side s.2.2.2.2.1)

include r h p₀ s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.tip_next : f x a ≠ f a z := by
  intro e
  have m := (r.tip s.rot).1
  rw [← e] at m
  exact r.tip_far h p₀ s m

include r h p₀ s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.tip_opposite : f x a ≠ f z b := by
  intro e
  have m := (r.tip s.rot.rot).2
  rw [← e] at m
  exact r.tip_far h p₀ s m

include r p₀ s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.tip_out : f x a ∉ ({c x,c a,c z,c b} : Finset V) := by
  simp only [mem_insert,mem_singleton]
  rintro (e|e|e|e)
  · exact p₀ s.2.2.1 e.symm
  · exact p₀ s.2.2.1.symm ((r.reflected s.2.2.1.symm).trans e).symm
  · exact (r.tip s).2.ne e.symm
  exact (r.tip s).1.ne e.symm

end Conway99.Correspondence
