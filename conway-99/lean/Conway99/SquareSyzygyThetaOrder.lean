module

public import Conway99.SquareSyzygyThetaColor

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
variable (l₀ : SquareSyzygyArm B x z a b u v)

include t r h in
theorem SquareSyzygyTheta.mark :
    ∃ a y, B.Adj x a ∧ y ∈ common G (c x) (c z) ∧ SquareSyzygyMark B f x z a y := by
  have P (i : W) (m : i ∈ (N₀) x) :
      ∃ j, B.Adj z j ∧ B.Adj i j ∧ c x ≠ c z ∧ f i j ∈ common G (c x) (c z) := by
    have d := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
    obtain ⟨j,l,n⟩ := t.other d
    exact ⟨j,l,n,r.three d n (fun e => t.non (e.symm ▸ l.symm)) l.symm
      (fun e => t.non (e ▸ d))⟩
  have : Nonempty W := ⟨x⟩
  choose! g hg using P
  have d : ¬ Set.InjOn (fun i => f i (g i)) ↑((N₀) x) := by
    intro q
    have v := card_le_card_of_injOn (t:=common G (c x) (c z)) (fun i => f i (g i))
      (fun i m => (hg i m).2.2.2) q
    rw [r.degree] at v
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < ((N₀) x).card by rw [r.degree]; decide)
    by_cases w : G.Adj (c x) (c z)
    · rw [one h w] at v
      omega
    rw [two h (mem_across.mpr ⟨(hg _ m).2.2.1,w⟩)] at v
    omega
  unfold Set.InjOn at d
  push Not at d
  obtain ⟨i,m,j,n,e,q⟩ := d
  have l := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  have o := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n
  obtain ⟨a,u,v,w⟩ := r.third i x j
  refine ⟨a,f j (g j),u,(hg _ n).2.2.2,?_⟩
  intro b d₁ p₁ p₂ p₃ p₄
  have s := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p₁
  rw [r.neighbors l o u q v w,mem_insert,mem_insert,mem_singleton] at s
  rcases s with rfl|rfl|rfl
  · rw [t.partner p₁ p₃ p₂ (hg _ m).1 (hg _ m).2.1]
    exact e
  · rw [t.partner p₁ p₃ p₂ (hg _ n).1 (hg _ n).2.1]
  exact (p₄ rfl).elim

include t r h p₀ in
theorem SquareSyzygyTheta.order : 18 ≤ Fintype.card W := by
  obtain ⟨a,y,m,l,d⟩ := t.mark r h
  obtain ⟨b,n,e⟩ := t.other m
  obtain ⟨u,v,k₀⟩ := t.arm r m e n
  exact k₀.order r t h p₀ (k₀.colored r t d) (mem_common.mp l).1 (mem_common.mp l).2

include r h p₀ in
theorem SquareSyzygyChart.girth (s : SquareSyzygyLong B) (x : W) : 18 ≤ Fintype.card W := by
  by_contra! n
  obtain ⟨a,z,_,m⟩ := s.full r n x
  exact n.not_ge ((s.theta r m).order r h p₀)

end Conway99.Correspondence
