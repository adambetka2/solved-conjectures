module

public import Conway99.SquareSyzygyChartEnds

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

include r in
lemma SquareSyzygyChart.end_pair (e : B.Adj x a) :
    {x,a} ⊆ (E₀) (f x a) := by
  intro i m
  rw [mem_insert,mem_singleton] at m
  rw [squareSyzygy_mem_ends]
  rcases m with rfl|rfl
  · exact ⟨_,e,rfl⟩
  exact ⟨_,e.symm,r.reflected e.symm⟩

include r h p₀ in
lemma SquareSyzygyChart.pair_repeated (v : y₀ ∈ (Y₀))
    (p : 2 < ((E₀) y₀).card) : 4 ≤ ((E₀) y₀).card := by
  obtain ⟨x,a,m,rfl⟩ := squareSyzygy_mem_chart_labels.mp v
  obtain ⟨i,u,l⟩ := not_subset.mp (show ¬ (E₀) (f x a) ⊆ {x,a} by
    intro t
    have q := card_le_card t
    rw [card_pair m.ne] at q
    omega)
  obtain ⟨j,k,e⟩ := squareSyzygy_mem_ends.mp u
  rw [mem_insert,mem_singleton,not_or] at l
  have b : j ≠ x := by
    rintro rfl
    have w := r.linked k m l.2
    rw [← e] at w
    exact r.label_far h p₀ k w
  have d : j ≠ a := by
    rintro rfl
    have w := r.linked k m.symm l.1
    rw [r.reflected m.symm,← e] at w
    exact r.label_far h p₀ k w
  have z : ({x,a,i,j} : Finset W) ⊆ (E₀) (f x a) := by
    have q := r.end_pair k
    rw [e] at q
    have t := r.end_pair m
    intro y a₁
    simp only [mem_insert,mem_singleton] at a₁
    rcases a₁ with rfl|rfl|rfl|rfl
    · exact t (by simp)
    · exact t (by simp)
    · exact q (by simp)
    · exact q (by simp)
  have w := card_le_card z
  rw [card_eq_four.mpr ⟨_,_,_,_,m.ne,Ne.symm l.1,b.symm,Ne.symm l.2,d.symm,k.ne,rfl⟩] at w
  exact w

include r in
lemma SquareSyzygyChart.end_lower (v : x ∈ (E₀) y₀) : 2 ≤ (d₀) ((A₀) y₀) x := by
  obtain ⟨a,m,rfl⟩ := squareSyzygy_mem_ends.mp v
  have b : ((N₀) x).erase a ⊆ (A₀) (f x a) ∩ (N₀) x := by
    intro i u
    obtain ⟨p,q⟩ := mem_erase.mp u
    exact mem_inter.mpr ⟨squareSyzygy_mem_around.mpr
      (r.linked ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp q).symm m p).symm,q⟩
  have t := card_le_card b
  rw [card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr m),r.degree] at t
  exact t

include r in
lemma SquareSyzygyChart.end_closed (v : x ∈ (E₀) y₀) (m : B.Adj x i) :
    i ∈ (E₀) y₀ ∪ (A₀) y₀ := by
  obtain ⟨a,l,rfl⟩ := squareSyzygy_mem_ends.mp v
  by_cases t : i = a
  · exact mem_union_left _ (r.end_pair l (by simp [t]))
  exact mem_union_right _ (squareSyzygy_mem_around.mpr (r.linked m.symm l t).symm)

end Conway99.Correspondence
