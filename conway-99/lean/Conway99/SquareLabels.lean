module

public import Conway99.ProductClasses

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {K : Type*} [AddCommGroup K] {f : V → K} {x y z u v : V}

def SquareLabel (G : _root_.SimpleGraph V) (f : V → K) : Prop :=
  ∀ ⦃x u y v⦄, circuit G x u y v → f x + f y = f u + f v

lemma exterior_label (h : G.IsSRGWith 99 14 1 2) (b : G.Dart) (f : V → K) :
    ∑ x ∈ exterior G b.fst b.snd (tip h b), f x =
      ∑ x ∈ G.neighborFinset b.fst, f x - f b.snd - f (tip h b) := by
  have m : b.snd ∈ G.neighborFinset b.fst := by simp
  have n : tip h b ∈ (G.neighborFinset b.fst).erase b.snd :=
    mem_erase.mpr ⟨(tip_right h b).ne.symm, by simpa using tip_left h b⟩
  unfold exterior
  rw [← sum_erase_add _ f m,← sum_erase_add _ f n]
  abel

lemma label_edge (h : G.IsSRGWith 99 14 1 2) (p : SquareLabel G f) (a : G.Adj x u) :
    ∑ y ∈ G.neighborFinset u, f y - 11 • f u = ∑ y ∈ G.neighborFinset x, f y - 11 • f x := by
  let b : G.Dart := ⟨(x,u),a⟩
  have s : ∑ d ∈ (parallel G).neighborFinset b, (f b.fst + f d.snd) =
      ∑ d ∈ (parallel G).neighborFinset b, (f b.snd + f d.fst) := by
    refine sum_congr rfl fun d m => ?_
    exact p (square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))
  have t := exterior_label h b.symm f
  rw [tip_flip] at t
  change _ = ∑ x ∈ G.neighborFinset u, f x - f x - f (tip h b) at t
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,parallel_degree h,
    parallel_sum h (tip_left h b) (tip_right h b) f,
    parallel_sum_snd h (tip_left h b) (tip_right h b) f,exterior_label] at s
  change 12 • f x + ∑ x ∈ exterior G b.symm.fst b.symm.snd (tip h b), f x =
    12 • f u + (∑ y ∈ G.neighborFinset x, f y - f u - f (tip h b)) at s
  rw [t] at s
  have e : (∑ y ∈ G.neighborFinset u, f y - 11 • f u) -
      (∑ y ∈ G.neighborFinset x, f y - 11 • f x) =
      (12 • f x + (∑ y ∈ G.neighborFinset u, f y - f x - f (tip h b))) -
        (12 • f u + (∑ y ∈ G.neighborFinset x, f y - f u - f (tip h b))) := by abel
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr s))

lemma label_twice (h : G.IsSRGWith 99 14 1 2) (f : V → K) (x : V) :
    ∑ u ∈ G.neighborFinset x, ∑ y ∈ G.neighborFinset u, f y =
      12 • f x - ∑ y ∈ G.neighborFinset x, f y + 2 • ∑ y, f y := by
  have a : ∑ u ∈ G.neighborFinset x, ∑ y ∈ G.neighborFinset u, f y =
      ∑ y, (Diagonal.common G x y).card • f y := by
    have q (u : V) : ∑ y ∈ G.neighborFinset u, f y = ∑ y, if G.Adj u y then f y else 0 := by
      rw [← sum_filter,_root_.SimpleGraph.neighborFinset_eq_filter]
    simp only [q]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter,sum_const]
    congr 2
    ext u
    simp [Diagonal.mem_common,_root_.SimpleGraph.adj_comm]
  have c (y : V) : (Diagonal.common G x y).card • f y =
      (if y = x then 12 • f y else 0) - (if G.Adj x y then f y else 0) + 2 • f y := by
    by_cases e : y = x
    · subst e
      have d : (Diagonal.common G y y).card = 14 := by
        have i : Diagonal.common G y y = G.neighborFinset y := by
          ext u
          simp [Diagonal.mem_common]
        rw [i,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular y]
      rw [d]
      simp only [ite_true,_root_.SimpleGraph.irrefl,ite_false]
      abel
    rw [Diagonal.card_common]
    by_cases g : G.Adj x y
    · rw [h.of_adj _ _ g]
      simp only [e,g,ite_true,ite_false]
      abel
    rw [h.of_not_adj (Ne.symm e) g]
    simp only [e,g,ite_false]
    abel
  rw [a]
  simp only [c,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← smul_sum]
  rw [← sum_filter,_root_.SimpleGraph.neighborFinset_eq_filter]

theorem label_order (h : G.IsSRGWith 99 14 1 2) (p : SquareLabel G f) (x y : V) :
    120 • f x = 120 • f y := by
  let S (x : V) := ∑ y ∈ G.neighborFinset x, f y
  have e {x u : V} (a : G.Adj x u) : S u - 11 • f u = S x - 11 • f x := label_edge h p a
  have g (x y : V) : S x - 11 • f x = S y - 11 • f y := by
    by_cases i : x = y
    · rw [i]
    by_cases a : G.Adj x y
    · exact (e a).symm
    obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨i,a⟩)
    exact ((e q.2.2.2.1).trans (e q.2.2.1)).symm
  have t (x : V) : 120 • f x = 2 • ∑ y, f y - 26 • (S x - 11 • f x) - 0 := by
    have a := label_twice h f x
    have b : ∑ u ∈ G.neighborFinset x, S u = 14 • (S x - 11 • f x) + 11 • S x := by
      have k (u : V) (_ : u ∈ G.neighborFinset x) : S u = (S x - 11 • f x) + 11 • f u := by
        rw [← g u x]; abel
      rw [sum_congr rfl k,sum_add_distrib,sum_const,← smul_sum,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x]
    change ∑ u ∈ G.neighborFinset x, S u = 12 • f x - S x + 2 • ∑ y, f y at a
    rw [b] at a
    have l : 120 • f x - (2 • ∑ y, f y - 26 • (S x - 11 • f x) - 0) =
        (14 • (S x - 11 • f x) + 11 • S x) - (12 • f x - S x + 2 • ∑ y, f y) := by abel
    exact sub_eq_zero.mp (l.trans (sub_eq_zero.mpr a))
  rw [t x,t y,g x y]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem label_difference (p : SquareLabel G f)
    (q : circuit G x u y v) : f y - f u = f v - f x := by
  have s := p q
  have e : f y - f u - (f v - f x) = f x + f y - (f u + f v) := by abel
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr s))

end Conway99.Correspondence
