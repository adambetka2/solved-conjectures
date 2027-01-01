module

public import Conway99.SquareSyzygyCubicLayer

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

include r in
theorem SquareSyzygyChart.layer_cap (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyClear B c f x) (z : W) : (d₀) ((L₀) x) z ≤ 2 := by
  let T := (L₀) x ∩ (N₀) z
  change T.card ≤ 2
  by_cases e : B.Adj x z
  · have u : T ⊆ ((N₀) z).erase x := fun b m =>
      mem_erase.mpr ⟨(r.layer_clear (mem_inter.mp m).1).1.symm,(mem_inter.mp m).2⟩
    have d := card_le_card u
    rw [card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e.symm),r.degree] at d
    exact d
  have n (b : W) (m : b ∈ T) :
      ∃ a : W, B.Adj x a ∧ B.Adj a b ∧ x ≠ b ∧ c x ≠ c z ∧ f a b ∈ common G (c x) (c z) := by
    obtain ⟨a,u,v,q⟩ := squareSyzygy_mem_layer.mp (mem_inter.mp m).1
    have l := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp m).2
    exact ⟨a,u,v,q,r.three u v q l.symm (fun d => e (d ▸ u))⟩
  rcases T.eq_empty_or_nonempty with u|⟨b,m⟩
  · simp [u]
  have : Nonempty W := ⟨x⟩
  choose! a ha using n
  have d : T.card ≤ (common G (c x) (c z)).card := by
    apply card_le_card_of_injOn (fun i => f (a i) i)
    · exact fun i k => (ha i k).2.2.2.2
    intro i p j q l
    exact (s.separate (ha i p).1 (ha i p).2.1 (ha i p).2.2.1
      (ha j q).1 (ha j q).2.1 (ha j q).2.2.1 l).2
  by_cases l : G.Adj (c x) (c z)
  · rw [one h l] at d
    omega
  rwa [two h (mem_across.mpr ⟨(ha b m).2.2.2.1,l⟩)] at d

include r in
lemma SquareSyzygyChart.layer_zero (x : W) : (d₀) ((L₀) x) x = 0 := by
  rw [squareSyzygyCountAt,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro b m
  exact (r.layer_clear (mem_inter.mp m).1).2
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp m).2)

include r in
theorem SquareSyzygyChart.expansion (h : G.IsSRGWith 99 14 1 2)
    (e : B.Adj x y) (s : SquareSyzygyClear B c f x) (t : SquareSyzygyClear B c f y) :
    18 ≤ Fintype.card W := by
  refine squareSyzygy_cubic_sets r.degree
    ⟨r.layer_size h s,fun _ m _ n => r.layer_independent h s m n,r.layer_cap h s⟩
    ⟨r.layer_size h t,fun _ m _ n => r.layer_independent h t m n,r.layer_cap h t⟩
    (r.layers_disjoint h s e) ?_ ?_ e.ne (r.layer_zero x) (r.layer_zero y)
  · intro l
    exact (mem_union.mp l).elim (fun k => (r.layer_clear k).1 rfl)
      (fun k => (r.layer_clear k).2 e.symm)
  intro l
  exact (mem_union.mp l).elim (fun k => (r.layer_clear k).2 e)
    (fun k => (r.layer_clear k).1 rfl)

end Conway99.Correspondence
