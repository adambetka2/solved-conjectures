module

public import Conway99.LinkedRuns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

lemma reverse_double (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.double h) :
    (Walk.reverse w).double h := by
  refine ⟨(Walk.reverse_meets h w).mpr m.1,?_⟩
  have t (a : Walk G) : Walk.step h (Walk.step h (Walk.step h
      (Walk.reverse (Walk.step h (Walk.step h (Walk.step h a)))))) = Walk.reverse a := by
    rw [Walk.reverse_step,Walk.reverse_step,Walk.reverse_step]
  have e := t (Walk.step h (Walk.step h (Walk.step h w)))
  rw [double_period h m] at e
  rw [e]
  exact (Walk.reverse_meets h _).mpr m.2

lemma double_free (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.double h) :
    ¬ (Walk.step h (Walk.step h w)).meets := fun n => meets_next h n m.2

noncomputable def linkValue (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  met w * met (Walk.step h (Walk.step h w))

lemma pair_cases {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (p : a → b → ¬ c) (q : b → a → ¬ d) (r : c → d → ¬ a) (s : d → c → ¬ b) :
    (if a then (1 : ℚ) else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
      (if d then 1 else 0) ≤ 2 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    first
      | exact (p ha hb hc).elim
      | exact (q hb ha hd).elim
      | exact (r hc hd ha).elim
      | exact (s hd hc hb).elim
      | (simp only [ha,hb,hc,hd,↓reduceIte]; norm_num)

lemma link_bound (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    linkValue h w + linkValue h (Walk.reverse w) + linkValue h (swapWalk h w) +
      linkValue h (Walk.reverse (swapWalk h w)) ≤ 2 * (met w - doubled h w) := by
  classical
  have zero {z : Walk G} (n : ¬ z.meets) : linkValue h z = 0 := by
    unfold linkValue met
    rw [ite_eq_right n,zero_mul]
  have value {z : Walk G} (n : z.meets) : linkValue h z =
      if (Walk.step h (Walk.step h z)).meets then 1 else 0 := by
    unfold linkValue met
    rw [ite_eq_left n,one_mul]
  by_cases m : w.meets
  · have r := (Walk.reverse_meets h w).mpr m
    have s := (swap_meets h w).mpr m
    have t := (Walk.reverse_meets h (swapWalk h w)).mpr s
    rw [value m,value r,value s,value t]
    by_cases d : w.double h
    · have e := double_swap h d
      rw [ite_eq_right (double_free h d),ite_eq_right (double_free h (reverse_double h d)),
        ite_eq_right (double_free h e),ite_eq_right (double_free h (reverse_double h e))]
      unfold met doubled
      rw [ite_eq_left m,ite_eq_left d]
      norm_num
    · have k := pair_cases (a := (Walk.step h (Walk.step h w)).meets)
        (b := (Walk.step h (Walk.step h (Walk.reverse w))).meets)
        (c := (Walk.step h (Walk.step h (swapWalk h w))).meets)
        (d := (Walk.step h (Walk.step h (Walk.reverse (swapWalk h w)))).meets)
        (fun a b c => middle_walk h m a b c)
        (fun a b c => middle_walk h r a b (by rw [Walk.reverse_swap]; exact c))
        (fun a b c => middle_walk h s a b (by rw [swap_twice]; exact c))
        (fun a b c => middle_walk h t a b (by
          rw [Walk.reverse_swap,swap_twice]; exact c))
      unfold met doubled
      rw [ite_eq_left m,ite_eq_right d]
      linarith only [k]
  · have r : ¬ (Walk.reverse w).meets := fun n => m ((Walk.reverse_meets h w).mp n)
    have s : ¬ (swapWalk h w).meets := fun n => m ((swap_meets h w).mp n)
    have t : ¬ (Walk.reverse (swapWalk h w)).meets := fun n =>
      s ((Walk.reverse_meets h _).mp n)
    rw [zero m,zero r,zero s,zero t]
    unfold met doubled
    rw [ite_eq_right m,ite_eq_right fun n => m n.1]
    norm_num

lemma link_total (h : G.IsSRGWith 99 14 1 2) :
    2 * (∑ w, linkValue h w) ≤ (∑ w : Walk G, met w) - ∑ w, doubled h w := by
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have r1 (F : Walk G → ℚ) : (∑ w, F (Walk.reverse w)) = ∑ w, F w := Equiv.sum_comp R F
  have w1 (F : Walk G → ℚ) : (∑ w, F (swapWalk h w)) = ∑ w, F w :=
    Equiv.sum_comp (swapEquiv h) F
  have b := sum_le_sum (s := univ) fun w _ => link_bound h w
  have q1 := r1 (linkValue h)
  have q2 := w1 (linkValue h)
  have q3 := w1 fun w => linkValue h (Walk.reverse w)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at b
  linarith only [b,q1,q2,q3]

theorem window_total (h : G.IsSRGWith 99 14 1 2) :
    4 * (∑ w : Walk G, met w) - (∑ w, doubled h w) ≤
      16632 - 12 * ((prismPairs G).card : ℚ) + 2 * ∑ w, linkValue h w := by
  have s1 (F : Walk G → ℚ) : (∑ w, F (Walk.step h w)) = ∑ w, F w :=
    Equiv.sum_comp (Walk.step h) F
  have a := sum_le_sum (s := univ) fun w _ => window_bound h w
  have one : (∑ _w : Walk G, (1 : ℚ)) = 16632 := by
    rw [← around_walks fun _ _ _ _ => 1,around_count h]
  have pr : (∑ w : Walk G, walkPrism w) = 12 * ((prismPairs G).card : ℚ) := by
    rw [← prism_around h,around_walks]
    rfl
  have m1 := s1 met
  have m2 := s1 fun w => met (Walk.step h w)
  have m3 := s1 fun w => met (Walk.step h (Walk.step h w))
  have t1 := s1 (doubled h)
  have t2 := s1 fun w => doubled h (Walk.step h w)
  have t3 := s1 fun w => doubled h (Walk.step h (Walk.step h w))
  have l1 := s1 fun w => met w * met (Walk.step h (Walk.step h w))
  have o : (∑ w, linkValue h w) = ∑ w, met w * met (Walk.step h (Walk.step h w)) := rfl
  simp only [sum_add_distrib,sum_sub_distrib] at a
  rw [one,pr] at a
  linarith only [a,m1,m2,m3,t1,t2,t3,l1,o]

theorem met_third (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, met w) ≤ 5544 - 4 * ((prismPairs G).card : ℚ) := by
  linarith only [window_total h,link_total h]

end Conway99.Correspondence
