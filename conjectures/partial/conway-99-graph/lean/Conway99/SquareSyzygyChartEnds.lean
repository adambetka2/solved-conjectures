module

public import Conway99.SquareSyzygyCubicBoundary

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

def squareSyzygyChartEnds (B : _root_.SimpleGraph W) [DecidableRel B.Adj]
    (f : W → W → V) (y : V) :=
  univ.filter fun i => y ∈ (B.neighborFinset i).image (f i)

def squareSyzygyChartAround (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (c : W → V) (y : V) :=
  univ.filter fun i => G.Adj y (c i)

def squareSyzygyChartUnused (B : _root_.SimpleGraph W) [DecidableRel B.Adj]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : W → V) (f : W → W → V) (y : V) :=
  univ \ (squareSyzygyChartEnds B f y ∪ squareSyzygyChartAround G c y)

local notation "E₀" => squareSyzygyChartEnds B f
local notation "A₀" => squareSyzygyChartAround G c
local notation "U₀" => squareSyzygyChartUnused B G c f

omit [Fintype V] [DecidableEq W] in
lemma squareSyzygy_mem_ends : x ∈ (E₀) y₀ ↔ ∃ a, B.Adj x a ∧ f x a = y₀ := by
  simp [squareSyzygyChartEnds]

omit [Fintype V] [DecidableEq W] [DecidableEq V] in
lemma squareSyzygy_mem_around : x ∈ (A₀) y₀ ↔ G.Adj y₀ (c x) := by
  simp [squareSyzygyChartAround]

include r h p₀ in
lemma SquareSyzygyChart.ends_disjoint (y₀ : V) : Disjoint ((E₀) y₀) ((A₀) y₀) := by
  apply disjoint_left.mpr
  intro i e v
  obtain ⟨j,m,rfl⟩ := squareSyzygy_mem_ends.mp e
  exact r.label_far h p₀ m (squareSyzygy_mem_around.mp v).symm

include r h p₀ in
lemma SquareSyzygyChart.ends_card (y₀ : V) :
    ((E₀) y₀).card + ((A₀) y₀).card + ((U₀) y₀).card = Fintype.card W := by
  rw [← card_union_of_disjoint (r.ends_disjoint h p₀ y₀),add_comm,
    squareSyzygyChartUnused,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

include r h p₀ n₁ in
theorem SquareSyzygyChart.around_hits (y₀ : V) :
    hit G (C₀) y₀ = ((A₀) y₀).card := by
  have b : (C₀) ∩ G.neighborFinset y₀ = ((A₀) y₀).image c := by
    ext y
    simp only [mem_inter,mem_image,mem_univ,true_and,_root_.SimpleGraph.mem_neighborFinset,
      squareSyzygy_mem_around]
    constructor
    · rintro ⟨⟨x,rfl⟩,e⟩
      exact ⟨x,e,rfl⟩
    rintro ⟨x,e,rfl⟩
    exact ⟨⟨x,rfl⟩,e⟩
  rw [hit_eq,b,card_image_of_injective _ (r.injective h p₀ n₁)]

include r h p₀ n₁ in
lemma SquareSyzygyChart.around_lower (e : y₀ ∈ (Y₀)) :
    4 ≤ ((A₀) y₀).card := by
  have u := r.label_hits e
  rw [r.around_hits h p₀ n₁] at u
  omega

end Conway99.Correspondence
