module

public import Conway99.BalancedStars

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

lemma star_parallel (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    starWeight a b.fst = 1 ∧ starWeight a b.snd = 1 ∧
      starWeight a (mate h b.fst b.snd) = 0 := by
  let t := mate h b.fst b.snd
  have q := square_iff.mp p
  have l := q.2.2.2.2.2.symm
  have r := q.2.2.2.1
  have s : G.Adj b.fst t := (mate_adj h b.adj).1
  have v : G.Adj b.snd t := (mate_adj h b.adj).2
  have n : ¬G.Adj a.fst t := by
    intro e
    have m : t ∈ Diagonal.common G a.fst b.snd := Diagonal.mem_common.mpr ⟨e,v⟩
    rw [q.parents h,mem_insert,mem_singleton] at m
    exact q.rot.missing h ((m.resolve_right s.ne.symm) ▸ s.symm)
  have k : ¬G.Adj a.snd t := by
    intro e
    have m : t ∈ Diagonal.common G a.snd b.fst := Diagonal.mem_common.mpr ⟨e,s⟩
    rw [q.rot.parents h,mem_insert,mem_singleton] at m
    exact q.missing h ((m.resolve_left v.ne.symm) ▸ v.symm)
  have i : a.fst ≠ t := fun e => q.missing h (e.symm ▸ v.symm)
  have j : a.snd ≠ t := fun e => q.rot.missing h (e.symm ▸ s.symm)
  change _ ∧ _ ∧ starWeight a t = 0
  simp [star_apply,l,r,l.ne,r.ne,q.1,q.2.1,q.missing h,q.rot.missing h,n,k,i,j]

lemma star_once (h : G.IsSRGWith 99 14 1 2) (e : once a b ≠ 0) :
    once a b = 1 ∧ starWeight a b.fst = 1 ∧ starWeight a b.snd = 1 ∧
      starWeight a (mate h b.fst b.snd) = 0 := by
  have f : (parallel G).Adj a b → ¬(parallel G).Adj a b.symm :=
    fun p q => (square_iff.mp q).missing h (square_iff.mp p).2.2.2.2.2.symm
  by_cases p : (parallel G).Adj a b
  · exact ⟨by simp [once,p,f p],star_parallel h p⟩
  have q : (parallel G).Adj a b.symm := by
    by_contra v
    exact e (by simp [once,p,v])
  obtain ⟨u,v,w⟩ := star_parallel h q
  exact ⟨by simp [once,p,q],v,u,by
    rw [mate_eq h b.adj (mate_adj h b.adj.symm).2 (mate_adj h b.adj.symm).1]
    exact w⟩

lemma star_corner (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    once a (turn h b) + once a (turn h (turn h b)) ≤ starWeight a (mate h b.fst b.snd) := by
  by_cases p : once a (turn h b) = 0
  · rw [p,zero_add]
    by_cases q : once a (turn h (turn h b)) = 0
    · rw [q]
      exact star_nonneg _ _
    have t := star_once h q
    exact (t.1.trans t.2.1.symm).le
  have t := star_once h p
  have q : once a (turn h (turn h b)) = 0 := by
    by_contra n
    have w := (star_once h n).2.2.1
    have v := t.2.2.2
    exact zero_ne_one (v.symm.trans w)
  rw [q,add_zero]
  exact (t.1.trans t.2.2.1.symm).le

lemma star_two (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    twoSteps G a b * (starWeight a b.fst + starWeight a b.snd) ≤
      twoSteps G a b * firstContact a b + twoSteps G a b * firstContact a.symm b.symm := by
  by_cases z : twoSteps G a b = 0
  · simp [z]
  have p : ¬G.Adj a.fst b.snd := by
    intro e
    exact z (near_reverse h (b := b.symm) e)
  have q : ¬G.Adj a.snd b.fst := by
    intro e
    have r := near_reverse h (a := a.symm) (b := b) e
    rw [two_reverse] at r
    exact z r
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (steps_entries h a b).1
  change _ ≤ G.adjMatrix ℚ a.fst b.fst + G.adjMatrix ℚ a.snd b.snd
  rw [star_apply,star_apply,_root_.SimpleGraph.adjMatrix_apply G a.snd b.fst,
    _root_.SimpleGraph.adjMatrix_apply G a.fst b.snd,ite_eq_right p,ite_eq_right q]
  have d (x y : V) : (0 : ℚ) ≤ if x = y then 1 else 0 := by split <;> norm_num
  linarith [d a.fst b.fst,d a.fst b.snd,d a.snd b.fst,d a.snd b.snd]

noncomputable def cornerCount (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :=
  ∑ b, once a b * (twice a (turn h b) + twice a (turn h (turn h b)))

lemma corner_rotate (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    cornerCount h a = ∑ b, twice a b * (once a (turn h b) + once a (turn h (turn h b))) := by
  let r := rotation h
  have t (b : G.Dart) : r (r (r b)) = b := turn_thrice h b
  change (∑ b, once a b * (twice a (r b) + twice a (r (r b)))) =
    ∑ b, twice a b * (once a (r b) + once a (r (r b)))
  simp only [mul_add,sum_add_distrib]
  rw [← Equiv.sum_comp r (fun b => twice a b * once a (r (r b))),
    ← Equiv.sum_comp (r.trans r) (fun b => twice a b * once a (r b))]
  simp only [Equiv.trans_apply,t,mul_comm (once a _)]
  rw [add_comm]

lemma twice_star (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, twice a b * starTurn h a b) ≤ 48 - 2 * cornerCount h a := by
  let v (b : G.Dart) := starWeight a b.fst + starWeight a b.snd
  have t := sum_le_sum (s := univ) (fun b _ => star_two h a b)
  rw [sum_add_distrib,two_first h,two_second h] at t
  have r : (∑ b : G.Dart, twoSteps G a b.symm * v b) =
      ∑ b : G.Dart, twoSteps G a b * v b := by
    refine Eq.trans ?_ (reverse_sum (fun b => twoSteps G a b * v b))
    refine sum_congr rfl fun b _ => ?_
    have u : v b = v b.symm := add_comm _ _
    rw [u]
  have s : (∑ b, twice a b * v b) ≤ 48 := by
    simp only [twice,add_mul,sum_add_distrib,r]
    change (∑ b, twoSteps G a b * v b) ≤ _ at t
    linarith
  have k : cornerCount h a ≤ ∑ b, twice a b * starWeight a (mate h b.fst b.snd) := by
    rw [corner_rotate h]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (star_corner h a b)
      (add_nonneg (steps_entries h a b).1 (steps_entries h a b.symm).1)
  unfold v at s
  simp only [starTurn,mul_sub,sum_sub_distrib,mul_left_comm (twice a _) 2,← mul_sum]
  linarith

lemma once_card (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : ∑ b, once a b = 24 := by
  have d : ∑ b, (parallel G).adjMatrix ℚ a b = 12 := by
    simp [_root_.SimpleGraph.adjMatrix_apply,← _root_.SimpleGraph.neighborFinset_eq_filter,
      parallel_degree h]
  rw [show (fun b => once a b) = (fun b => (parallel G).adjMatrix ℚ a b +
    (parallel G).adjMatrix ℚ a b.symm) from rfl,sum_add_distrib,reverse_sum,d]
  norm_num

lemma folded_star (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, folded G a b * starTurn h a b) ≤ -144 - 2 * cornerCount h a := by
  have p (b : G.Dart) : once a b * starTurn h a b = 2 * once a b := by
    by_cases q : once a b = 0
    · simp [q]
    obtain ⟨_,u,v,z⟩ := star_once h q
    rw [starTurn,u,v,z]
    ring
  simp only [folded_sub,sub_mul,mul_assoc,p,sum_sub_distrib,← mul_sum,once_card h]
  linarith [twice_star h a]

lemma folded_turn (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    -4 * cornerCount h a ≤ ∑ b, folded G a b * folded G a (turn h b) := by
  have t := sum_le_sum (s := univ) (fun b _ => folded_pair h a b (turn h b))
  have s : (∑ b, once a (turn h b) * twice a b) = ∑ b, once a b * twice a (turn h (turn h b)) := by
    rw [← Equiv.sum_comp (rotation h) (fun b => once a b * twice a (turn h (turn h b)))]
    exact sum_congr rfl fun b _ => by
      change _ = once a (turn h b) * twice a (turn h (turn h (turn h b)))
      rw [turn_thrice]
  rw [← mul_sum,sum_add_distrib,s,← sum_add_distrib] at t
  simpa only [cornerCount,mul_add] using t

end Conway99.Correspondence
