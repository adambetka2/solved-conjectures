module

public import Conway99.PrismReturns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

local notation "H" => _root_.SimpleGraph.adjMatrix ℚ (parallel G)

lemma bend_exclusion (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    ¬ (parallel G).Adj a (bend h b) := by
  intro q
  exact (tip_right h b).ne (congrArg (fun e : G.Dart => e.snd) (parallel_inj h p q rfl))

lemma bend_budget (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b)
    (q : (parallel G).Adj a d) :
    H d (bend h b) + H b (bend h d) + H d b ≤ firstContact b d := by
  by_cases e : (parallel G).Adj d b
  · have u : G.Adj b.fst d.fst := (square_iff.mp e).2.2.2.2.2
    simp [firstContact,bend_exclusion h e,bend_exclusion h e.symm,e,u]
  simpa [e] using bend_pair h p q

lemma directed_turn_loss (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b ∈ (parallel G).neighborFinset a, (2 * twice a (bend h b) + twice a b) ≤ 12 := by
  let S := (parallel G).neighborFinset a
  let f (b d : G.Dart) := H d (bend h b)
  have g (b : G.Dart) (m : b ∈ S) : (∑ d ∈ S, (f b d + f d b + H d b)) ≤ 1 := by
    have p := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
    rw [← first_neighbor h p.symm]
    exact sum_le_sum fun d n => bend_budget h p ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n)
  have t := sum_le_sum g
  simp only [sum_add_distrib, sum_const, S, _root_.SimpleGraph.card_neighborFinset_eq_degree,
    parallel_degree h] at t
  rw [sum_comm (f := fun b d => f d b)] at t
  have l (b : G.Dart) (m : b ∈ S) : 2 * twice a (bend h b) + twice a b =
      2 * (∑ d ∈ S, f b d) + ∑ d ∈ S, H d b := by
    have p := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
    have e := (square_iff.mp p).2.2.2.2.2.symm
    have n : a ≠ bend h b :=
      fun i => e.ne (show a.fst = (bend h b).fst from congrArg (fun k : G.Dart => k.fst) i)
    rw [twice,twice,near_reverse h (show G.Adj a.fst (bend h b).fst from e),
      near_reverse h e,add_zero,add_zero,two_off p.ne,two_off n]
  rw [sum_congr rfl l,sum_add_distrib,← mul_sum]
  unfold S
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat,mul_one] at t
  linarith

lemma turn_loss (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b, once a b * (twice a b + otherTurns h (twice a) b) ≤ 24 := by
  have t := directed_turn_loss h a.symm
  rw [reverse_neighborhood] at t
  have f (b : G.Dart) : twice a.symm (bend h b.symm) = twice a (turn h b) := by
    rw [bend_turn,← twice_reverse a (turn h b),twice_flip]
  simp_rw [f,twice_reverse] at t
  have s (b : G.Dart) : twice a (turn h (turn h b)) = twice a (bend h b) := by
    rw [← bend_twice,twice_flip]
  rw [once_dots _ _ (by intro b; rw [twice_flip,turns_flip h (twice_flip a)])]
  have u := directed_turn_loss h a
  simp only [otherTurns,s,sum_add_distrib,← mul_sum] at t u ⊢
  linarith

noncomputable def bendMass (h : G.IsSRGWith 99 14 1 2) : ℚ := ∑ a, cornerCount h a

theorem turn_budget (h : G.IsSRGWith 99 14 1 2) : returnMass G + bendMass h ≤ 1386*24 := by
  have t := sum_le_sum (s := univ) (fun a _ => turn_loss h a)
  simp only [mul_add,sum_add_distrib,sum_const,card_univ,dart_count h,nsmul_eq_mul] at t
  unfold returnMass dartPair bendMass cornerCount
  simp only [otherTurns] at t
  simpa only [Nat.cast_ofNat] using t

end Conway99.Correspondence
