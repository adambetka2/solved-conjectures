module

public import Conway99.SquareSyzygyFiveRing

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

local notation "I₀" => squareSyzygyIncidence B

local notation "E₀" => squareSyzygyChartEnds B f
local notation "A₀" => squareSyzygyChartAround G c
local notation "U₀" => squareSyzygyChartUnused B G c f

variable (n₂ : Fintype.card W = 16)

variable {D : Finset V} {t₁ t₂ t₃ : V}

variable {i' k' z' x' d' : W}

variable (p₁ : SquareSyzygyRing B x a b z i)
  (p₂ : SquareSyzygyRing B x u v z i)
  (a₀ : a ≠ u) (b₀ : b ≠ v)

include r h p₀ n₁ p₁ in
lemma SquareSyzygyChart.ring_end : b ∈ (E₀) (f i x) := by
  have t := squareSyzygy_mem_chart_labels.mpr
    (show ∃ u v, B.Adj u v ∧ f u v = f i x from ⟨i,x,p₁.ix,rfl⟩)
  apply r.two_neighbors h p₀ n₁ t p₁.ab.symm p₁.bz (r.ring_ne p₁.turn)
  · rw [r.reflected p₁.ix]
    exact r.linked p₁.xa.symm p₁.ix.symm (r.ring_ne p₁.turn.turn.turn.turn).symm
  exact r.linked p₁.zi p₁.ix (r.ring_ne p₁.turn.turn.turn)

include r h p₀ n₁ p₁ p₂ b₀ in
theorem SquareSyzygyChart.ring_heavy :
    4 < ((E₀) (f i x)).card :=
  r.more_ends h p₀ p₁.ix (r.ring_end h p₀ n₁ p₁) (r.ring_end h p₀ n₁ p₂)
    (r.ring_ne p₁.turn.turn) (r.ring_ne p₁).symm
    (r.ring_ne p₂.turn.turn) (r.ring_ne p₂).symm b₀
    (r.no_triangle p₁.bz p₂.bz.symm)

include r h p₀ n₁ p₁ p₂ a₀ in
theorem SquareSyzygyChart.ring_third (m : B.Adj i j)
    (k : x ≠ j) (l : z ≠ j) : 4 < ((E₀) (f i j)).card := by
  have t := r.ring_opposite h p₀ n₁ p₁ m k l
  have w := r.ring_opposite h p₀ n₁ p₂ m k l
  have d : i ∈ (E₀) (f a b) := by rw [← t]; exact r.end_pair m (by simp)
  have e : u ∈ (E₀) (f a b) := by rw [← t,w]; exact r.end_pair p₂.ab (by simp)
  rw [t]
  have v : u ≠ b := fun p => r.no_triangle p₁.xa p₁.ab (p ▸ p₂.xa)
  exact r.more_ends h p₀ p₁.ab d e
    (r.ring_ne p₁.turn.turn.turn.turn) (r.ring_ne p₁.turn.turn).symm a₀.symm v
    (r.ring_ne p₂.turn.turn.turn.turn) (r.no_triangle p₁.ix p₂.xa)

end Conway99.Correspondence
