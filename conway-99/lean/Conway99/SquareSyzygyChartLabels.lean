module

public import Conway99.SquareSyzygyChartHits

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

include r h p₀ in
lemma SquareSyzygyChart.label_far (e : B.Adj x a) : ¬ G.Adj (c x) (f x a) := by
  obtain ⟨i,u,q⟩ := r.uncolored h (p₀ e.symm)
  rw [r.reflected e.symm] at q
  by_cases d : i = x
  · exact d ▸ q
  rw [r.reflected e] at q
  exact (q (r.linked ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u).symm e.symm d)).elim

include r h p₀ in
lemma SquareSyzygyChart.label_injective (x : W) :
    Set.InjOn (f x) (↑((N₀) x) : Set W) := by
  intro i d j b q
  by_contra k
  have m := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp d
  have l := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp b
  have z := r.linked m.symm l k
  rw [← q,r.reflected m] at z
  exact r.label_far h p₀ m.symm z

include r h p₀ in
lemma SquareSyzygyChart.five_labels (e : B.Adj x a) :
    5 ≤ (Y₀).card := by
  have u : ((N₀) x).image (f x) ⊆ (Y₀) := by
    intro l d
    obtain ⟨b,v,rfl⟩ := mem_image.mp d
    exact squareSyzygy_mem_chart_labels.mpr
      ⟨x,b,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v,rfl⟩
  have v : (((N₀) a).erase x).image (f a) ⊆ (Y₀) := by
    intro l d
    obtain ⟨b,t,rfl⟩ := mem_image.mp d
    exact squareSyzygy_mem_chart_labels.mpr
      ⟨a,b,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp t).2,rfl⟩
  have d : Disjoint (((N₀) x).image (f x)) ((((N₀) a).erase x).image (f a)) := by
    apply disjoint_left.mpr
    intro l k g
    obtain ⟨b,t,rfl⟩ := mem_image.mp k
    obtain ⟨i,w,q⟩ := mem_image.mp g
    obtain ⟨w₁,w₂⟩ := mem_erase.mp w
    have z := r.linked e ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp w₂) w₁.symm
    rw [q] at z
    exact r.label_far h p₀ ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp t) z
  have j := card_le_card (union_subset u v)
  have k : Set.InjOn (f a) (↑(((N₀) a).erase x) : Set W) :=
    (r.label_injective h p₀ a).mono (by intro i w; exact (mem_erase.mp w).2)
  rw [card_union_of_disjoint d,card_image_of_injOn (r.label_injective h p₀ x),
    card_image_of_injOn k,card_erase_of_mem
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e.symm),r.degree,r.degree] at j
  exact j

include r h in
theorem SquareSyzygyChart.outside :
    8 * (18 - ((C₀).card : ℤ)) * ((Y₀) \ (C₀)).card ≤ 3 * ((C₀).card : ℤ)^2 :=
  squareSyzygy_outside_labels h (disjoint_left.mpr fun _ m v => (mem_sdiff.mp v).2 m) (fun _ m => r.node_hits m)
    (fun _ m => r.label_hits (mem_sdiff.mp m).1)

end Conway99.Correspondence
