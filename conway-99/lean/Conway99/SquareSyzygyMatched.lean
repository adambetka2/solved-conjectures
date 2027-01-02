module

public import Conway99.SquareSyzygyExterior

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

lemma squareSyzygy_spare (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x a) (f : G.Adj x b) (g : G.Adj x d) :
    ∃ c, Corner G x a c ∧ Corner G x b c ∧ Corner G x d c := by
  let T : Finset V := {a,b,d}
  have m : T.card ≤ 3 := by
    have r := card_insert_le a ({b,d} : Finset V)
    have t := card_insert_le b ({d} : Finset V)
    rw [card_singleton] at t
    exact r.trans (by omega)
  have l : (T ∪ T.image (mate h x)).card < (G.neighborFinset x).card := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
    have u : (T.image (mate h x)).card ≤ T.card := card_image_le
    exact lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨c,p,q⟩ := exists_mem_notMem_of_card_lt_card l
  have v := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp p
  have w (i : V) (t : G.Adj x i) (r : i ∈ T) : Corner G x i c := by
    refine ⟨t,v,fun k => q (mem_union_left _ (k ▸ r)),fun j => ?_⟩
    exact q (mem_union_right _ (mem_image.mpr ⟨i,r,mate_eq h t v j⟩))
  exact ⟨c,w _ e (by simp [T]),w _ f (by simp [T]),w _ g (by simp [T])⟩

lemma squareSyzygy_unmatched (h : G.IsSRGWith 99 14 1 2)
    (p : Opposed G X) (s : SquareSyzygyLocal G x X)
    (q : circuit G x a y b) (n : Corner G x i a) (m : Corner G x i b) :
    X i y = 0 := by
  refine squareSyzygy_local_zero h p s n.1 (mem_across.mpr ⟨q.1,q.missing h⟩) ?_
  intro l
  have d : mate h x i ∈ common G x y := mem_common.mpr ⟨(mate_adj h n.1).1,l⟩
  rw [q.parents h] at d
  simp only [mem_insert,mem_singleton] at d
  exact d.elim (n.left h).2.2.1 (m.left h).2.2.1

lemma squareSyzygy_local_pair (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X)
    (q : circuit G x a y b) (r : circuit G x (mate h x a) z c)
    (k : Corner G x b c) :
    X (mate h x a) y = -X a z := by
  have q₀ := squareSyzygy_site_corner h q
  have r₀ := squareSyzygy_site_corner h r
  have m := r₀.left h
  rw [mate_mate h q₀.1] at m
  have t := squareSyzygy_local_skew h p s q r
  rw [squareSyzygy_unmatched h p.1 s r (q₀.swap.right h) k,
    squareSyzygy_unmatched h p.1 s q m.swap k.swap] at t
  linarith

theorem squareSyzygy_local_constant (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X)
    (q : circuit G x a y b) (r : circuit G x a z d) :
    X (mate h x a) y = X (mate h x a) z := by
  have q₀ := squareSyzygy_site_corner h q
  have r₀ := squareSyzygy_site_corner h r
  obtain ⟨c,k,l,m⟩ := squareSyzygy_spare h q₀.1 q₀.2.1 r₀.2.1
  obtain ⟨t,u⟩ := squareSyzygy_site h (k.left h)
  exact (squareSyzygy_local_pair h p s q u l).trans (squareSyzygy_local_pair h p s r u m).symm

end Conway99.Correspondence
