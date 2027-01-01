module

public import Conway99.SquareSyzygyRimPartition

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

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

include r h in
lemma SquareSyzygyChart.uncolored (m : c w ≠ y₀) :
    ∃ i ∈ (N₀) w, ¬ G.Adj (c i) y₀ := by
  by_contra! p
  have v : ((N₀) w).card ≤ (common G (c w) y₀).card := by
    apply card_le_card_of_injOn c
    · intro i a
      exact mem_common.mpr ⟨r.side ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp a),(p i a).symm⟩
    intro i a j b e
    by_contra d
    exact (mem_across.mp (r.corner ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp a).symm
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp b) d)).1 e
  rw [r.degree] at v
  by_cases a : G.Adj (c w) y₀
  · rw [one h a] at v
    omega
  rw [two h (mem_across.mpr ⟨m,a⟩)] at v
  omega

include r h p₀ in
theorem SquareSyzygyChart.transfer (e : B.Adj w d) (m : c w ≠ y₀)
    (q : ∀ i ∈ (N₀) w, i ≠ d → G.Adj (c i) y₀) : f w d = y₀ := by
  have l := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e
  obtain ⟨a,b,n,v⟩ := card_eq_two.mp
    (show (((N₀) w).erase d).card = 2 by rw [card_erase_of_mem l,r.degree])
  have u : a ∈ ((N₀) w).erase d := by rw [v]; simp
  have z : b ∈ ((N₀) w).erase d := by rw [v]; simp
  obtain ⟨a₁,a₂⟩ := mem_erase.mp u
  obtain ⟨b₁,b₂⟩ := mem_erase.mp z
  have e₁ := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp a₂
  have e₂ := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp b₂
  have g : circuit G (c w) (c a) (f w d) (c b) :=
    ⟨p₀ e,(mem_across.mp (r.corner e₁.symm e₂ n)).1,r.side e₁,r.linked e₁.symm e a₁,
      (r.linked e₂.symm e b₁).symm,(r.side e₂).symm⟩
  have k : y₀ ∈ common G (c a) (c b) := mem_common.mpr ⟨q _ a₂ a₁,q _ b₂ b₁⟩
  rw [g.rot.parents h,mem_insert,mem_singleton] at k
  exact (k.resolve_right m.symm).symm

def SquareSyzygyColor (B : _root_.SimpleGraph W) [DecidableRel B.Adj]
    (G : _root_.SimpleGraph V) (c : W → V) (x z u v : W) (y : V) :=
  ∀ i ∈ squareSyzygyRim B x z, i ≠ u → i ≠ v → G.Adj (c i) y

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma SquareSyzygyColor.flip (k : SquareSyzygyColor B G c x z u v y₀) :
    SquareSyzygyColor B G c z x v u y₀ := by
  intro i l n m
  rw [squareSyzygy_rim_swap] at l
  exact k i l m n

end Conway99.Correspondence
