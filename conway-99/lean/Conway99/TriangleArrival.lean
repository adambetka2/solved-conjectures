module

public import Conway99.DartArrival

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {z : V}

noncomputable def bend (h : G.IsSRGWith 99 14 1 2) (b : G.Dart) : G.Dart :=
  ⟨(b.fst,mate h b.fst b.snd),(mate_adj h b.adj).1⟩

lemma bend_turn (h : G.IsSRGWith 99 14 1 2) (b : G.Dart) :
    bend h b.symm = turn h b :=
  _root_.SimpleGraph.Dart.ext _ _ (Prod.ext rfl (mate_eq h b.adj.symm
    (mate_adj h b.adj).2 (mate_adj h b.adj).1))

lemma bend_twice (h : G.IsSRGWith 99 14 1 2) (b : G.Dart) :
    (bend h b).symm = turn h (turn h b) :=
  _root_.SimpleGraph.Dart.ext _ _ (turn_twice h b).symm

lemma bend_forbidden (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b)
    (q : (parallel G).Adj a d) (i : (parallel G).Adj d (bend h b))
    (j : (parallel G).Adj b (bend h d)) : False := by
  have t := square_iff.mp i
  have r := square_iff.mp j
  have x := (square_iff.mp p).2.2.2.2.2.symm
  have y := (square_iff.mp q).2.2.2.2.2.symm
  have m : (bend h b).snd ≠ a.snd := fun l => (square_iff.mp p).rot.missing h
    (l ▸ (bend h b).adj.symm)
  have n : (bend h d).snd ≠ a.snd := fun l => (square_iff.mp q).rot.missing h
    (l ▸ (bend h d).adj.symm)
  have b1 : G.Adj b.snd (bend h b).snd := (mate_adj h b.adj).2
  have d1 : G.Adj d.snd (bend h d).snd := (mate_adj h d.adj).2
  have u : b.snd ≠ d.snd := by
    intro l
    have e : b = d := (reversal G).injective (parallel_inj h (parallel_symm p) (parallel_symm q) l)
    exact t.2.2.2.2.2.ne (show b.fst = d.fst from congrArg (fun w : G.Dart => w.fst) e)
  have s : circuit G b.snd a.snd d.snd (bend h b).snd :=
    ⟨u,m.symm,(square_iff.mp p).2.2.2.1.symm,(square_iff.mp q).2.2.2.1,t.2.2.2.1,b1.symm⟩
  have v : (bend h d).snd ∈ Diagonal.common G b.snd d.snd :=
    Diagonal.mem_common.mpr ⟨r.2.2.2.1,d1⟩
  rw [s.parents h, mem_insert, mem_singleton] at v
  have l : (bend h d).snd = (bend h b).snd := v.resolve_left n
  exact (square_iff.mp q).missing h
    (show G.Adj a.fst d.snd from
      (Diagonal.unique h (show G.Adj b.fst d.fst from t.2.2.2.2.2) x.symm y.symm
        (show G.Adj b.fst (bend h d).snd from l.symm ▸ (bend h b).adj) (bend h d).adj) ▸ d1.symm)

lemma bend_pair (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b)
    (q : (parallel G).Adj a d) :
    (parallel G).adjMatrix ℚ d (bend h b) + (parallel G).adjMatrix ℚ b (bend h d) ≤
      firstContact b d := by
  simp only [firstContact, _root_.SimpleGraph.adjMatrix_apply]
  by_cases i : (parallel G).Adj d (bend h b)
  · have l : G.Adj b.fst d.fst := (square_iff.mp i).2.2.2.2.2
    rw [ite_eq_left i, ite_eq_right (bend_forbidden h p q i), ite_eq_left l, add_zero]
  rw [ite_eq_right i, zero_add]
  by_cases j : (parallel G).Adj b (bend h d)
  · have l : G.Adj b.fst d.fst := (square_iff.mp j).2.2.2.2.2.symm
    rw [ite_eq_left j, ite_eq_left l]
  rw [ite_eq_right j]
  split <;> norm_num

lemma bend_sum (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b ∈ (parallel G).neighborFinset a, twoSteps G a (bend h b) ≤ 6 := by
  let S := (parallel G).neighborFinset a
  let f (b d : G.Dart) := (parallel G).adjMatrix ℚ d (bend h b)
  have g (b : G.Dart) (m : b ∈ S) : (∑ d ∈ S, (f b d + f d b)) ≤ 1 := by
    have p := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
    rw [← first_neighbor h p.symm]
    exact sum_le_sum fun d n => bend_pair h p ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n)
  have t := sum_le_sum g
  simp only [sum_add_distrib, sum_const, S, _root_.SimpleGraph.card_neighborFinset_eq_degree,
    parallel_degree h] at t
  rw [sum_comm (f := fun b d => f d b)] at t
  have l (b : G.Dart) (m : b ∈ S) : twoSteps G a (bend h b) = ∑ d ∈ S, f b d := by
    apply two_off
    intro i
    exact (square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)).2.2.2.2.2.ne
      (show (bend h b).fst = a.fst from congrArg (fun k : G.Dart => k.fst) i.symm)
  rw [sum_congr rfl l]
  unfold S
  norm_num at t
  linarith

def twice (a b : G.Dart) := twoSteps G a b + twoSteps G a b.symm

def once (a b : G.Dart) := (parallel G).adjMatrix ℚ a b + (parallel G).adjMatrix ℚ a b.symm

lemma folded_sub (a b : G.Dart) : folded G a b = twice a b - 4 * once a b := by
  simp only [folded, Matrix.of_apply, arrival, twice, once]
  ring

lemma twice_flip (a b : G.Dart) : twice a b.symm = twice a b := by
  rw [twice, twice, _root_.SimpleGraph.Dart.symm_symm, add_comm]

lemma twice_reverse (a b : G.Dart) : twice a.symm b.symm = twice a b := by
  simp only [twice, two_reverse]

lemma bend_cost (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b ∈ (parallel G).neighborFinset a, twice a (bend h b) ≤ 6 := by
  refine le_trans (le_of_eq ?_) (bend_sum h a)
  refine sum_congr rfl fun b m => ?_
  have t := square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  rw [twice, near_reverse h (show G.Adj a.fst (bend h b).fst from t.2.2.2.2.2.symm), add_zero]

lemma bent_neighbors (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b ∈ (parallel G).neighborFinset a, (twice a (turn h b) + twice a (turn h (turn h b))) ≤
      12 := by
  have t := bend_cost h a.symm
  rw [reverse_neighborhood] at t
  have f (b : G.Dart) : twice a.symm (bend h b.symm) = twice a (turn h b) := by
    rw [bend_turn, ← twice_reverse a (turn h b), twice_flip]
  simp_rw [f] at t
  have s (b : G.Dart) : twice a (turn h (turn h b)) = twice a (bend h b) := by
    rw [← bend_twice, twice_flip]
  simp_rw [s, sum_add_distrib]
  linarith [bend_cost h a]

lemma bent_sum (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b, once a b * (twice a (turn h b) + twice a (turn h (turn h b))) ≤ 24 := by
  let f (b : G.Dart) := twice a (turn h b) + twice a (turn h (turn h b))
  have n (b : G.Dart) : f b.symm = f b := by
    unfold f
    rw [← bend_twice h b.symm, ← bend_twice h b, twice_flip, twice_flip, bend_turn,
      ← bend_turn h b.symm, _root_.SimpleGraph.Dart.symm_symm, add_comm]
  have z : ∑ b, (parallel G).adjMatrix ℚ a b * f b ≤ 12 := by
    change ((parallel G).adjMatrix ℚ *ᵥ f) a ≤ _
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    exact bent_neighbors h a
  change ∑ b, once a b * f b ≤ 24
  simp only [once, add_mul, sum_add_distrib]
  have e := reverse_sum (fun b => (parallel G).adjMatrix ℚ a b * f b)
  simp_rw [n] at e
  rw [e]
  linarith

lemma folded_pair (h : G.IsSRGWith 99 14 1 2) (a b d : G.Dart) :
    -4 * (once a b * twice a d + once a d * twice a b) ≤ folded G a b * folded G a d := by
  have t (u : G.Dart) : 0 ≤ twice a u :=
    add_nonneg (steps_entries h a u).1 (steps_entries h a u.symm).1
  have s (u : G.Dart) : 0 ≤ once a u := by
    simp only [once, _root_.SimpleGraph.adjMatrix_apply]
    split <;> split <;> norm_num
  rw [folded_sub, folded_sub]
  linarith [mul_nonneg (t b) (t d), mul_nonneg (s b) (s d)]

lemma folded_consecutive (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    -96 ≤ ∑ b, folded G a b * folded G a (turn h b) := by
  have s := sum_le_sum (s := univ) (fun b _ => folded_pair h a b (turn h b))
  have t := bent_sum h a
  simp only [← mul_sum, sum_add_distrib, mul_add] at s t
  have g : (∑ b, once a b * twice a (turn h (turn h b))) =
      ∑ b, once a (turn h b) * twice a b := by
    rw [← Equiv.sum_comp (rotation h) (fun b => once a b * twice a (turn h (turn h b)))]
    refine sum_congr rfl fun b _ => ?_
    change once a (turn h b) * twice a (turn h (turn h (turn h b))) = _
    rw [turn_thrice]
  rw [g] at t
  linarith

lemma folded_action (w : G.Dart → ℚ) (s : ∀ a, w a.symm = w a)
    (e : (parallel G).adjMatrix ℚ *ᵥ w = (-11 : ℚ) • w) :
    folded G *ᵥ w = (306 : ℚ) • w := by
  funext a
  have t := reverse_sum (fun b => arrival a b * w b)
  simp_rw [s] at t
  change (∑ b : G.Dart, (arrival a b + arrival a b.symm) * w b) = 306 * w a
  rw [show (∑ b : G.Dart, (arrival a b + arrival a b.symm) * w b) =
      (∑ b, arrival a b * w b) + (∑ b : G.Dart, arrival a b.symm * w b) by
        simp only [add_mul, sum_add_distrib], t]
  have v : (∑ b, arrival a b * w b) = (twoSteps G *ᵥ w) a -
      4 * ((parallel G).adjMatrix ℚ *ᵥ w) a := by
    simp only [arrival, Matrix.mulVec, dotProduct, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  rw [v, steps_eigen w e, e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Conway99.Correspondence
