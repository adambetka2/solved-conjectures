module

public import Conway99.SquareSyzygyRingNeighbors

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

include r h p₀ n₂ p₁ in
theorem SquareSyzygyChart.no_ring : False := by
  let D := ({f x a,f a b,f b z,f z i,f i x} : Finset V)
  have w : D ⊆ (Y₀) := by
    intro t m
    simp only [D,mem_insert,mem_singleton] at m
    rw [squareSyzygy_mem_chart_labels]
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,_,p₁.xa,rfl⟩
    · exact ⟨_,_,p₁.ab,rfl⟩
    · exact ⟨_,_,p₁.bz,rfl⟩
    · exact ⟨_,_,p₁.zi,rfl⟩
    · exact ⟨_,_,p₁.ix,rfl⟩
  have t : D.card = 5 := by
    obtain ⟨e₁,e₂⟩ := r.ring_unequal h p₀ p₁
    obtain ⟨e₃,e₄⟩ := r.ring_unequal h p₀ p₁.turn
    obtain ⟨e₅,e₆⟩ := r.ring_unequal h p₀ p₁.turn.turn
    obtain ⟨e₇,e₈⟩ := r.ring_unequal h p₀ p₁.turn.turn.turn
    obtain ⟨e₉,e₁₀⟩ := r.ring_unequal h p₀ p₁.turn.turn.turn.turn
    unfold D
    rw [card_insert_of_notMem (by simp [e₁,e₂,e₈.symm,e₉.symm]),
      card_eq_four.mpr ⟨_,_,_,_,e₃,e₄,e₁₀.symm,e₅,e₆,e₇,rfl⟩]
  apply r.five_large h p₀ n₂ w t
  intro y m
  simp only [D,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact r.ring_six h p₀ n₂ p₁.turn.turn.turn.turn
  · exact r.ring_six h p₀ n₂ p₁
  · exact r.ring_six h p₀ n₂ p₁.turn
  · exact r.ring_six h p₀ n₂ p₁.turn.turn
  · exact r.ring_six h p₀ n₂ p₁.turn.turn.turn

include r h p₀ in
theorem SquareSyzygyChart.minimum (x : W) : 18 ≤ Fintype.card W := by
  by_contra! p
  have t := r.sixteen_nodes h p₀ x
  have f := B.sum_degrees_eq_twice_card_edges
  have d : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [d,sum_const,card_univ,smul_eq_mul] at f
  obtain ⟨_,_,_,_,_,v⟩ := r.ring h p₀ p x
  exact r.no_ring h p₀ (by omega) v

end Conway99.Correspondence
