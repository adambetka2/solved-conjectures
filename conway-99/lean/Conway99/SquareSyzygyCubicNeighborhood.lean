module

public import Conway99.SquareSyzygyCubicIncidence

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

include r in
lemma SquareSyzygyChart.neighbor_internal (m : S ⊆ (N₀) x) :
    (I₀) (insert x S) (insert x S) ≤ 2 * S.card := by
  have v : x ∉ S := fun k => (by simpa using m k : False)
  rw [squareSyzygyIncidence,sum_insert v]
  have z (y : W) (q : y ∈ S) : (d₀) (insert x S) y ≤ 1 := by
    have d : insert x S ∩ (N₀) y ⊆ {x} := by
      intro i e
      obtain ⟨l,u⟩ := mem_inter.mp e
      rw [mem_singleton]
      by_contra g
      have j := (mem_insert.mp l).resolve_left g
      exact r.no_triangle ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (m q))
        ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u)
        ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (m j))
    exact (card_le_card d).trans (card_singleton x).le
  have p := sum_le_sum (s:=S) z
  rw [sum_const,smul_eq_mul] at p
  have l := squareSyzygy_at_lt (B:=B) (mem_insert_self x S)
  rw [card_insert_of_notMem v] at l
  omega

include r h p₀ n₁ in
lemma SquareSyzygyChart.neighbor_external (S : Finset W)
    (y : W) (v : y ∈ S \ insert x (S ∩ (N₀) x)) :
    (d₀) (insert x (S ∩ (N₀) x)) y ≤ 1 := by
  obtain ⟨m,l⟩ := mem_sdiff.mp v
  have a : x ≠ y := fun q => l (mem_insert.mpr (.inl q.symm))
  have b : ¬ B.Adj x y := fun u => l (mem_insert_of_mem
    (mem_inter.mpr ⟨m,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr u⟩))
  apply card_le_one.mpr
  intro i e j d
  have g (i : W) (v : i ∈ insert x (S ∩ (N₀) x) ∩ (N₀) y) :
      B.Adj x i ∧ B.Adj i y := by
    simp only [mem_inter,mem_insert,_root_.SimpleGraph.mem_neighborFinset] at v
    rcases v with ⟨rfl|u,k⟩
    · exact (b k.symm).elim
    exact ⟨u.2,k.symm⟩
  exact r.branch_small h p₀ n₁ (g i e).1 (g i e).2 a (g j d).1 (g j d).2

lemma squareSyzygy_two_inside (a : S.card ≤ 2) :
    (I₀) S S ≤ S.card := by
  have b := sum_le_sum (s:=S) fun i m => show (d₀) S i ≤ 1 from
    Nat.le_of_lt_succ (lt_of_lt_of_le (squareSyzygy_at_lt m) a)
  simpa [squareSyzygyIncidence] using b

end Conway99.Correspondence
