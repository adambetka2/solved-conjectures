module

public import Conway99.SquareSyzygyRingEnds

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

include r h p₀ n₂ p₁ p₂ a₀ in
theorem SquareSyzygyChart.no_branch : False := by
  have n : Fintype.card W < 18 := by omega
  have k : b ≠ v := by
    intro w
    subst v
    exact a₀ (r.branch_small h p₀ n p₁.xa p₁.ab (r.ring_ne p₁) p₂.xa p₂.ab)
  obtain ⟨j,l,m,q⟩ := r.third x i z
  have t := r.ring_heavy h p₀ n p₁ p₂ k
  have u := r.ring_heavy h p₀ n p₁.back p₂.back a₀
  have v := r.ring_third h p₀ n p₁ p₂ a₀ l m q
  let D := ((N₀) i).image (f i)
  have w : D ⊆ (Y₀) := by
    intro y e
    obtain ⟨b,e₁,rfl⟩ := mem_image.mp e
    exact squareSyzygy_mem_chart_labels.mpr
      ⟨i,b,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp e₁,rfl⟩
  have g : D.card = 3 := by
    unfold D
    rw [card_image_of_injOn (r.label_injective h p₀ i),r.degree]
  apply r.three_heavy h p₀ n₂ w g
  intro y e
  obtain ⟨b,e₁,rfl⟩ := mem_image.mp e
  rw [r.neighbors p₁.ix p₁.zi.symm l (r.ring_ne p₁.turn.turn.turn).symm m q,
    mem_insert,mem_insert,mem_singleton] at e₁
  rcases e₁ with rfl|rfl|rfl
  · exact t
  · exact u
  · exact v

include r h p₀ n₂ p₁ in
theorem SquareSyzygyChart.ring_apart (l : B.Adj i j)
    (v : z ≠ j) :
    Disjoint (((N₀) a).erase b) (((N₀) j).erase i) := by
  apply disjoint_left.mpr
  intro d e t
  obtain ⟨_,m⟩ := mem_erase.mp e
  obtain ⟨_,k⟩ := mem_erase.mp t
  have A := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  have J := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k
  have y : SquareSyzygyRing B i j d a x := ⟨l,J,A.symm,p₁.xa.symm,p₁.ix.symm⟩
  exact r.no_branch h p₀ n₂ p₁.turn.back y v

end Conway99.Correspondence
