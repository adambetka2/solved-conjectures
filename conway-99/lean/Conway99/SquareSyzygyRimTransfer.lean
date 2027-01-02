module

public import Conway99.SquareSyzygyRimColor

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (t : SquareSyzygyTheta B x z)
local notation "U₀" => squareSyzygyThetaSide B
local notation "H₀" => squareSyzygyCore B
local notation "J₀" => squareSyzygyRim B
local notation "R₀" => squareSyzygySurplus B

variable (h₂ : (squareSyzygySurplus B x z).card = 2)
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)
variable (k : SquareSyzygyColor B G c x z u v y₀)

include r t h₂ k in
lemma SquareSyzygyTheta.rim_color (m : w ∈ (R₀) x z) : c w ≠ y₀ := by
  intro l
  have e (i : W) (p : i ∈ (N₀) w) : ∃ j : W, j ∈ ({u,v} : Finset W) ∧ B.Adj i j ∧ w ≠ j := by
    have d := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp p
    obtain ⟨j,a,b⟩ := t.rim_link r h₂ m d
    have wj : w ≠ j := fun z => (squareSyzygy_mem_surplus.mp m).2 (z.symm ▸ a)
    refine ⟨j,?_,b,wj⟩
    by_contra q
    simp only [mem_insert,mem_singleton,not_or] at q
    have hv := k _ a q.1 q.2
    rw [← l] at hv
    exact (mem_across.mp (r.corner d b wj)).2 hv.symm
  have : Nonempty W := ⟨w⟩
  choose! g hg using e
  have v₀ : ((N₀) w).card ≤ ({u,v} : Finset W).card := by
    apply card_le_card_of_injOn g
    · exact fun i n => (hg i n).1
    intro i p j q d
    exact t.long.branch ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp p) (hg i p).2.1 (hg i p).2.2
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp q) (by rw [d]; exact (hg j q).2.1)
  rw [r.degree] at v₀
  have q := card_insert_le u ({v} : Finset W)
  rw [card_singleton] at q
  omega

include r t h₂ k h in
lemma SquareSyzygyTheta.rim_miss (m : w ∈ (R₀) x z) : B.Adj w u ∨ B.Adj w v := by
  obtain ⟨i,p,q⟩ := r.uncolored h (t.rim_color r h₂ k m)
  have f := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp p
  by_contra! n
  exact q (k _ (t.rim_neighbors r h₂ m p) (fun d => n.1 (d ▸ f)) (fun d => n.2 (d ▸ f)))

include r t h₂ k h p₀ in
theorem SquareSyzygyTheta.rim_transfer (m : w ∈ (R₀) x z) (e : B.Adj w u) :
    f w u = y₀ := by
  obtain ⟨b,n,d⟩ := exists_mem_ne (show 1 < ((R₀) x z).card by rw [h₂]; decide) w
  have v₀ := t.surplus_separate r h₂ n m d
  have l := (t.rim_miss r h₂ h k n).resolve_left fun a => disjoint_left.mp v₀
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr a)
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e)
  apply r.transfer h p₀ e (t.rim_color r h₂ k m)
  intro i a q
  exact k i (t.rim_neighbors r h₂ m a) q (fun b => disjoint_left.mp v₀
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr l) (b ▸ a))

end Conway99.Correspondence
