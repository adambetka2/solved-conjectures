module

public import Conway99.SquareSyzygyOutsideLabels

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

def squareSyzygyChartLabels (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (f : W → W → V) :=
  univ.biUnion fun i => (B.neighborFinset i).image (f i)

local notation "Y₀" => squareSyzygyChartLabels B f

omit [Fintype V] [DecidableEq W] in
lemma squareSyzygy_mem_chart_labels : y₀ ∈ (Y₀) ↔ ∃ x a, B.Adj x a ∧ f x a = y₀ := by
  simp [squareSyzygyChartLabels]

include r in
lemma SquareSyzygyChart.node_hits (m : y₀ ∈ (C₀)) :
    3 ≤ hit G (C₀) y₀ := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp m
  rw [hit_eq]
  have z : ((N₀) w).card ≤ ((C₀) ∩ G.neighborFinset (c w)).card := by
    apply card_le_card_of_injOn c
    · intro i a
      exact mem_inter.mpr ⟨mem_image_of_mem c (mem_univ i),
        (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
          (r.side ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp a))⟩
    intro i a j b e
    by_contra d
    exact (mem_across.mp (r.corner ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp a).symm
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp b) d)).1 e
  rw [r.degree] at z
  exact_mod_cast z

include r in
lemma SquareSyzygyChart.label_side (e : B.Adj x a) :
    (((N₀) x).erase a).image c ⊆ (C₀) ∩ G.neighborFinset (f x a) ∧
    ((((N₀) x).erase a).image c).card = 2 := by
  constructor
  · intro l m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    obtain ⟨p,q⟩ := mem_erase.mp u
    exact mem_inter.mpr ⟨mem_image_of_mem c (mem_univ i),
      (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
        (r.linked ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp q).symm e p).symm⟩
  rw [card_image_of_injOn,card_erase_of_mem
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e),r.degree]
  · intro i d j b q
    by_contra k
    exact (mem_across.mp (r.corner
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp d).2).symm
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp b).2) k)).1 q

include r in
theorem SquareSyzygyChart.label_hits (m : y₀ ∈ (Y₀)) :
    4 ≤ hit G (C₀) y₀ := by
  obtain ⟨x,a,e,rfl⟩ := squareSyzygy_mem_chart_labels.mp m
  obtain ⟨u,i⟩ := r.label_side e
  obtain ⟨v,j⟩ := r.label_side e.symm
  rw [r.reflected e.symm] at v
  have t := card_le_card (union_subset u v)
  have w : Disjoint ((((N₀) x).erase a).image c) ((((N₀) a).erase x).image c) := by
    apply disjoint_left.mpr
    intro l d k
    obtain ⟨p,d₁,rfl⟩ := mem_image.mp d
    obtain ⟨q,k₁,t₁⟩ := mem_image.mp k
    obtain ⟨d₂,d₃⟩ := mem_erase.mp d₁
    obtain ⟨k₂,k₃⟩ := mem_erase.mp k₁
    exact (r.three ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp d₃).symm e d₂
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k₃) k₂.symm).1 t₁.symm
  rw [card_union_of_disjoint w,i,j] at t
  rw [hit_eq]
  omega

end Conway99.Correspondence
