module

public import Conway99.SquareSyzygyShortLevels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

def squareSyzygyCountAt (B : _root_.SimpleGraph W) [DecidableRel B.Adj]
    (S : Finset W) (x : W) : ℕ := (S ∩ B.neighborFinset x).card

local notation "d₀" => squareSyzygyCountAt B

def SquareSyzygySix (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (S : Finset W) : Prop :=
  S.card = 6 ∧ (∀ x ∈ S, ∀ y ∈ S, ¬ B.Adj x y) ∧ (∀ x, squareSyzygyCountAt B S x ≤ 2)

lemma squareSyzygy_cubic_sum (d : ∀ x, ((N₀) x).card = 3) (S : Finset W) :
    ∑ x, (d₀) S x = S.card * 3 := by
  calc
    _ = ∑ x, ∑ y ∈ S, if B.Adj y x then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole,Nat.cast_id,squareSyzygyCountAt]
      congr 1
      ext y
      simp only [mem_inter,mem_filter,_root_.SimpleGraph.mem_neighborFinset]
      exact and_congr_right fun _ => B.adj_comm x y
    _ = _ := by
      rw [sum_comm]
      calc
        _ = ∑ _y ∈ S, 3 := by
          apply sum_congr rfl
          intro y _
          rw [sum_boole,Nat.cast_id,← d y]
          congr 1
          ext x
          simp
        _ = _ := by simp

lemma SquareSyzygySix.zero (s : SquareSyzygySix B S) (m : x ∈ S) :
    (d₀) S x = 0 := by
  rw [squareSyzygyCountAt,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro y n
  exact s.2.1 x m y (mem_inter.mp n).1
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp n).2)

lemma squareSyzygy_at_disjoint (d : ∀ x, ((N₀) x).card = 3)
    (s : Disjoint S T) (x : W) : (d₀) S x + (d₀) T x ≤ 3 := by
  rw [squareSyzygyCountAt,squareSyzygyCountAt,← card_union_of_disjoint
    (Disjoint.mono (show S ∩ (N₀) x ⊆ S from inter_subset_left)
       (show T ∩ (N₀) x ⊆ T from inter_subset_left) s),← d x]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

theorem squareSyzygy_cubic_sets (d : ∀ x, ((N₀) x).card = 3)
    (s : SquareSyzygySix B S) (t : SquareSyzygySix B T)
    (e : Disjoint S T) (a : x ∉ S ∪ T) (b : y ∉ S ∪ T) (c : x ≠ y)
    (p : (d₀) S x = 0) (q : (d₀) T y = 0) :
    18 ≤ Fintype.card W := by
  let U := insert x (insert y (S ∪ T))
  have u : U.card = 14 := by
    unfold U
    rw [card_insert_of_notMem (by simp [a,c]),
      card_insert_of_notMem b,card_union_of_disjoint e,s.1,t.1]
  have r (z : W) : (d₀) S z + (d₀) T z + (if z ∈ U then 1 else 0) ≤ 3 := by
    split
    next m =>
      simp only [U,mem_insert,mem_union] at m
      have l := s.2.2 z
      have n := t.2.2 z
      rcases m with rfl|rfl|m|m
      · omega
      · omega
      · rw [s.zero m]; omega
      · rw [t.zero m]; omega
    next => simpa using squareSyzygy_at_disjoint d e z
  have v := sum_le_sum (s:=univ) fun z _ => r z
  rw [sum_add_distrib,sum_add_distrib,squareSyzygy_cubic_sum d,
    squareSyzygy_cubic_sum d,sum_boole,sum_const,card_univ,smul_eq_mul,s.1,t.1] at v
  have h : univ.filter (fun z => z ∈ U) = U := by ext; simp
  rw [h,u] at v
  have w := B.sum_degrees_eq_twice_card_edges
  have g : ∀ z, B.degree z = 3 := fun z => by simpa using d z
  simp only [g,sum_const,card_univ,smul_eq_mul] at w
  omega

end Conway99.Correspondence
