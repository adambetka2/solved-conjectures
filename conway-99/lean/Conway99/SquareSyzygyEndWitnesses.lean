module

public import Conway99.SquareSyzygyHeavyLabels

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

include r h p₀ n₁ in
lemma SquareSyzygyChart.two_neighbors (v : y₀ ∈ (Y₀))
    (p : B.Adj x a) (q : B.Adj x b) (u : a ≠ b)
    (w : G.Adj (c a) y₀) (l : G.Adj (c b) y₀) :
    x ∈ (E₀) y₀ := by
  by_contra g
  have t := r.outside_ends h p₀ n₁ v g
  apply u
  exact card_le_one.mp t a (mem_inter.mpr ⟨squareSyzygy_mem_around.mpr w.symm,
    (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p⟩) b
    (mem_inter.mpr ⟨squareSyzygy_mem_around.mpr l.symm,
    (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr q⟩)

include r h p₀ in
lemma SquareSyzygyChart.end_unique (u : B.Adj x a) (p : B.Adj x b)
    (v : b ∈ (E₀) (f x a)) : b = a := by
  by_contra e
  exact disjoint_left.mp (r.ends_disjoint h p₀ _) v
    (squareSyzygy_mem_around.mpr (r.linked p.symm u e).symm)

include r h p₀ in
theorem SquareSyzygyChart.more_ends (u : B.Adj x a) (m : k ∈ (E₀) (f x a))
    (l : j ∈ (E₀) (f x a)) (k₁ : k ≠ x) (k₂ : k ≠ a)
    (j₁ : j ≠ x) (j₂ : j ≠ a) (n : k ≠ j) (p : ¬ B.Adj k j) :
    4 < ((E₀) (f x a)).card := by
  obtain ⟨b,v,t⟩ := squareSyzygy_mem_ends.mp m
  have d := r.end_pair v
  rw [t] at d
  have b₁ : b ≠ x := by
    rintro rfl
    apply k₂
    exact r.end_unique h p₀ u v.symm (d (by simp))
  have b₂ : b ≠ a := by
    rintro rfl
    apply k₁
    exact r.end_unique h p₀ u.symm v.symm (by rw [r.reflected u.symm]; exact d (by simp))
  have a₁ : ({x,a,k,j} : Finset W) ⊆ (E₀) (f x a) := by
    intro w e
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl
    · exact r.end_pair u (by simp)
    · exact r.end_pair u (by simp)
    · exact d (by simp)
    · exact l
  have z : b ∉ ({x,a,k,j} : Finset W) := by
    have q : b ≠ j := fun y => p (y ▸ v)
    simp [b₁,b₂,v.ne.symm,q]
  have g := card_le_card (insert_subset (show b ∈ (E₀) (f x a) from d (by simp)) a₁)
  rw [card_insert_of_notMem z,card_eq_four.mpr
    ⟨_,_,_,_,u.ne,k₁.symm,j₁.symm,k₂.symm,j₂.symm,n,rfl⟩] at g
  exact g

end Conway99.Correspondence
