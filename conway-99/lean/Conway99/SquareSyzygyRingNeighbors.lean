module

public import Conway99.SquareSyzygyRingBranches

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

include r in
lemma SquareSyzygyChart.nearby (e : B.Adj a b) :
    ((N₀) a).erase b ⊆ (A₀) (f a b) := by
  intro i m
  obtain ⟨p,q⟩ := mem_erase.mp m
  exact squareSyzygy_mem_around.mpr
    (r.linked ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp q).symm e p).symm

include r n₂ h p₀ p₁ in
theorem SquareSyzygyChart.ring_six : 6 ≤ ((A₀) (f a b)).card := by
  obtain ⟨j,l,u,v⟩ := r.third x i z
  have t := r.ring_opposite h p₀ (by omega) p₁ l u v
  have s := r.nearby p₁.ab
  have d := r.nearby p₁.ab.symm
  rw [r.reflected p₁.ab.symm] at d
  have e := r.nearby l.symm
  rw [r.reflected l.symm,t] at e
  have p := card_le_card (union_subset (union_subset s d) e)
  have g : Disjoint (((N₀) a).erase b) (((N₀) b).erase a) := by
    apply disjoint_left.mpr
    intro w m k
    exact r.no_triangle p₁.ab
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp k).2)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp m).2)
  have y := disjoint_union_left.mpr
    ⟨r.ring_apart h p₀ n₂ p₁ l v,r.ring_apart h p₀ n₂ p₁.back l u⟩
  rw [card_union_of_disjoint y,card_union_of_disjoint g,
    card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p₁.ab),
    card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p₁.ab.symm),
    card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr l.symm),
    r.degree,r.degree,r.degree] at p
  exact p

include r h p₀ p₁ in
lemma SquareSyzygyChart.ring_unequal : f x a ≠ f a b ∧ f x a ≠ f b z := by
  have w := r.linked p₁.xa p₁.ab (r.ring_ne p₁)
  have s := r.linked p₁.ab.symm p₁.xa.symm (r.ring_ne p₁).symm
  rw [r.reflected p₁.xa.symm] at s
  exact ⟨fun d => r.label_far h p₀ p₁.xa (d.symm ▸ w),
    fun d => r.label_far h p₀ p₁.bz (d ▸ s)⟩

end Conway99.Correspondence
