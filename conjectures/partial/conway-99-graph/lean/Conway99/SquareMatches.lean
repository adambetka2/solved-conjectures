module

public import Conway99.TurnedRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "N" => G.neighborFinset
local notation "d" => impulse x y u v

def squareMatches (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (u v a b : V) : ℚ :=
  ∑ i ∈ common G a u, ∑ j ∈ common G a v, if circuit G a i b j then 1 else 0

def matchEnd (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a y i j : V) : ℚ :=
  ∑ b ∈ G.neighborFinset y, if circuit G a i b j then 1 else 0

lemma matches_nonneg (u v a b : V) : 0 ≤ squareMatches G u v a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma matches_rev (u v a b : V) : squareMatches G v u a b = squareMatches G u v a b := by
  rw [squareMatches,squareMatches,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if_congr ⟨circuit.rev,circuit.rev⟩ rfl rfl

lemma match_count (u v a y : V) :
    (∑ b ∈ N y, squareMatches G u v a b) =
    ∑ i ∈ common G a u, ∑ j ∈ common G a v, matchEnd G a y i j := by
  unfold squareMatches matchEnd
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma match_single (h : G.IsSRGWith 99 14 1 2) (a y i j : V) : matchEnd G a y i j ≤ 1 := by
  by_cases t : ∃ b ∈ N y, circuit G a i b j
  · obtain ⟨b,m,q⟩ := t
    rw [matchEnd,sum_eq_single_of_mem b m,ite_eq_left q]
    intro w _ u
    rw [ite_eq_right]
    intro f
    have e : w ∈ common G i j := mem_common.mpr ⟨f.2.2.2.1,f.2.2.2.2.1.symm⟩
    rw [q.rot.parents h,mem_insert,mem_singleton] at e
    exact u (e.resolve_right f.1.symm)
  push Not at t
  rw [matchEnd,sum_eq_zero (fun b m => ite_eq_right (t b m))]
  norm_num

lemma match_same (a y i : V) : matchEnd G a y i i = 0 := by
  refine sum_eq_zero fun b _ => ite_eq_right ?_
  exact fun q => q.2.1 rfl

lemma matches_pair (h : G.IsSRGWith 99 14 1 2) (q : circuit G a i b j) (u v : V) :
    squareMatches G u v a b = A u i * A v j + A u j * A v i := by
  have t (r s : V) : (if circuit G a r b s then (1 : ℚ) else 0) =
      (if r = i then if s = j then 1 else 0 else 0) +
      (if r = j then if s = i then 1 else 0 else 0) := by
    by_cases m : r = i
    · subst r
      have e : circuit G a i b s ↔ s = j := by
        refine ⟨fun f => ?_,fun k => k.symm ▸ q⟩
        rcases common_pair h f q with l|l
        · exact l.2
        exact (q.2.1 l.2).elim
      simp [e,q.2.1]
    by_cases n : r = j
    · subst r
      have e : circuit G a j b s ↔ s = i := by
        refine ⟨fun f => ?_,fun k => k.symm ▸ q.rev⟩
        rcases common_pair h f q with l|l
        · exact (q.2.1 l.1.symm).elim
        exact l.1
      simp [e,m]
    have w : ¬ circuit G a r b s := by
      intro f
      exact (common_pair h f q).elim (fun k => m k.1) (fun k => n k.2)
    simp [m,n,w]
  unfold squareMatches
  simp only [t,sum_add_distrib,← ite_sum_zero,sum_ite_eq',mem_common,q.2.2.1,
    q.2.2.2.2.2.symm,true_and,_root_.SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

lemma match_ordinary (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (m : G.Adj x a) (i : a ≠ u) (j : a ≠ v) :
    (∑ b ∈ N y, squareMatches G u v a b) ≤ 3 - 2 * A u a - 2 * A v a := by
  have l : x ∈ common G a u := mem_common.mpr ⟨m.symm,q.2.2.1.symm⟩
  have r : x ∈ common G a v := mem_common.mpr ⟨m.symm,q.2.2.2.2.2⟩
  have b (z : V) (w : a ≠ z) : (#(common G a z) : ℚ) = 2 - A z a := by
    rw [card_common,_root_.SimpleGraph.adjMatrix_apply]
    by_cases p : G.Adj a z
    · rw [ite_eq_left p.symm,h.of_adj _ _ p]; norm_num
    rw [ite_eq_right (fun k => p k.symm),h.of_not_adj w p]; norm_num
  have e : A u a * A v a = 0 := by
    by_cases k : G.Adj u a
    · have z : ¬ G.Adj v a := by
        intro s
        have t : a ∈ common G u v := mem_common.mpr ⟨k,s⟩
        rw [q.rot.parents h,mem_insert,mem_singleton] at t
        exact (t.elim (fun p => q.missing h (p ▸ m)) (fun p => m.ne p.symm))
      simp [z]
    simp [k]
  have g (i j : V) : matchEnd G a y i j ≤ 1 - (if i = x then if j = x then 1 else 0 else 0) := by
    by_cases n : i = x ∧ j = x
    · rw [n.1,n.2,match_same]; simp
    rw [show (if i = x then if j = x then (1 : ℚ) else 0 else 0) = 0 by
      by_cases s : i = x
      · simp [s,show j ≠ x from fun k => n ⟨s,k⟩]
      simp [s],sub_zero]
    exact match_single h _ _ _ _
  rw [match_count]
  have f := sum_le_sum (s := common G a u) fun i _ =>
    sum_le_sum (s := common G a v) fun j _ => g i j
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← ite_sum_zero,sum_ite_eq',
    ite_eq_left l,ite_eq_left r,b u i,b v j] at f
  linarith only [e,f]

lemma match_closed (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (∑ i ∈ N u, matchEnd G u y i x) ≤ 1 := by
  have t (i : V) (m : i ∈ N u) : matchEnd G u y i x ≤ if i = y then 1 else 0 := by
    by_cases k : i = y
    · rw [ite_eq_left k]
      exact match_single h _ _ _ _
    rw [ite_eq_right k,matchEnd,sum_eq_zero]
    intro b n
    apply ite_eq_right
    intro w
    have e : b ∈ common G x y := mem_common.mpr
      ⟨w.2.2.2.2.1.symm,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n⟩
    rw [q.parents h,mem_insert,mem_singleton] at e
    have f : i ∈ common G u v := mem_common.mpr
      ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m,(e.resolve_left w.1.symm) ▸ w.2.2.2.1.symm⟩
    rw [q.rot.parents h,mem_insert,mem_singleton] at f
    exact k (f.resolve_right w.2.1)
  apply (sum_le_sum t).trans
  rw [sum_ite_eq',ite_eq_left (by simpa using q.2.2.2.1)]

lemma common_sum (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x u) :
    (∑ i ∈ N x, A u i) = 1 := by
  simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
  have w : (N x).filter (G.Adj u) = common G x u := by ext; simp
  rw [w,card_common,h.of_adj _ _ e,Nat.cast_one]

lemma match_open (h : G.IsSRGWith 99 14 1 2) (e : G.Adj u y) :
    (∑ i ∈ N u, matchEnd G u y i y) ≤ 12 := by
  have t (i : V) (_ : i ∈ N u) :
      matchEnd G u y i y ≤ 1 - (if i = y then 1 else 0) - A y i := by
    by_cases k : i = y
    · subst i
      simp [match_same]
    rw [ite_eq_right k,sub_zero,_root_.SimpleGraph.adjMatrix_apply]
    by_cases p : G.Adj y i
    · rw [ite_eq_left p,sub_self,matchEnd,sum_eq_zero]
      exact fun _ _ => ite_eq_right (fun v => v.rot.missing h p.symm)
    rw [ite_eq_right p,sub_zero]
    exact match_single h _ _ _ _
  have f := common_sum h e
  apply (sum_le_sum t).trans
  rw [sum_sub_distrib,sum_sub_distrib,f,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular,sum_ite_eq',ite_eq_left (by simpa using e)]
  norm_num

lemma match_exceptional (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (∑ b ∈ N y, squareMatches G u v u b) ≤ 13 := by
  rw [match_count,q.rot.parents h,show common G u u = N u by ext; simp]
  simp only [sum_pair q.1.symm,sum_add_distrib]
  linarith only [match_open h q.2.2.2.1,match_closed h q]

theorem square_matches (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (∑ a ∈ N x, ∑ b ∈ N y, squareMatches G u v a b) ≤ 58 := by
  have t (a : V) (w : a ∈ N x) : (∑ b ∈ N y, squareMatches G u v a b) ≤
      3 - 2 * A u a - 2 * A v a + (if a = u then 10 else 0) + (if a = v then 10 else 0) := by
    by_cases i : a = u
    · subst a
      have n : ¬ G.Adj v u := fun p => q.rot.missing h p.symm
      norm_num [n,q.2.1]
      exact match_exceptional h q
    by_cases j : a = v
    · subst a
      have z := match_exceptional h q.rev
      simp_rw [matches_rev u v] at z
      norm_num [q.rot.missing h,q.2.1.symm]
      exact z
    rw [ite_eq_right i,ite_eq_right j,add_zero,add_zero]
    exact match_ordinary h q ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp w) i j
  apply (sum_le_sum t).trans
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,common_sum h q.2.2.1,
    common_sum h q.2.2.2.2.2.symm,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular x,sum_ite_eq',_root_.SimpleGraph.mem_neighborFinset,q.2.2.1,q.2.2.2.2.2.symm,↓reduceIte]
  norm_num

end Conway99.Correspondence
