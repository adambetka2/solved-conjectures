module

public import Conway99.SquareSyzygyDistantRoom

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

local notation "R₀" => (D₀) x \ insert z ((N₀) z)
variable (m₀ : x ≠ z) (v₀ : c x = c z)

include r h in
lemma SquareSyzygyChart.room_single (e : B.Adj z d) (k : B.Adj z a)
    (u : G.Adj (c z) (c i)) (l : G.Adj (c d) (c i)) (t : G.Adj (c a) (c i)) : d = a := by
  by_contra q
  exact (mem_across.mp (r.corner e.symm k q)).1
    (squareSyzygy_triangle_unique h u (r.side e) l.symm (r.side k) t.symm)

include r h p₀ n₁ m₀ v₀ in
theorem SquareSyzygyChart.room_label (e : B.Adj z d) :
    ∃ i ∈ (R₀), G.Adj (c x) (c i) ∧ G.Adj (c d) (c i) := by
  by_contra k
  have t := r.room_full h p₀ n₁ m₀ v₀ e k
  obtain ⟨a,u,w,_⟩ := r.third d z d
  have l : ¬ ∃ i ∈ (R₀), G.Adj (c x) (c i) ∧ G.Adj (c a) (c i) := by
    rintro ⟨i,p,b,y⟩
    rw [← t] at p
    have q := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp p).2
    rw [v₀] at b
    exact w (r.room_single h e u b (r.side q) y)
  obtain ⟨i,p,b,_⟩ := r.third z a z
  have j : i ∈ ((N₀) a).erase z := mem_erase.mpr
    ⟨b.symm,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p⟩
  rw [r.room_full h p₀ n₁ m₀ v₀ u l,← t] at j
  have q := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp j).2
  exact w (r.branch_small h p₀ n₁ e q b u p)

include r h p₀ n₁ in
theorem SquareSyzygyChart.injective : Function.Injective c := by
  intro x z v
  by_contra m
  have y (d) (e : d ∈ (N₀) z) :=
    r.room_label h p₀ n₁ m v ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp e)
  have w : Nonempty W := ⟨x⟩
  choose! g q l s using y
  have b : ((N₀) z).card ≤ ((D₀) x \ insert z ((N₀) z)).card := by
    apply card_le_card_of_injOn g
    · exact fun i e => q i e
    intro i e j t p
    have u := l i e
    rw [v] at u
    exact r.room_single h ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp e)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp t) u (s i e) (by rw [p]; exact s j t)
  rw [r.degree] at b
  have a := r.room h p₀ n₁ m v
  omega

end Conway99.Correspondence
