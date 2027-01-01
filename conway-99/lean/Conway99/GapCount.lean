module

public import Conway99.ForkCount

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q : V}

lemma double_ahead (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.double h)
    (n : Diagonal.directions G w.1.1 w.1.2.2.1 ≠ 0) : ¬ ahead h w := by
  obtain ⟨r,u,y,g,k,x,v,p,q,c,e,rfl⟩ := double_cases h m
  rintro ⟨t,xt,vt,tp⟩
  obtain ⟨p',l,i⟩ := step_two h c
  rw [i] at tp
  change G.Adj x t at xt
  change G.Adj v t at vt
  change G.Adj t p' at tp
  have s : p = p' := Coincidence.pair h l e.xg.symm e.xu.symm (e.end_apart h).1
  subst s
  obtain ⟨a,xa,ua⟩ := Diagonal.triangle h c.xu
  obtain ⟨b,vb,yb⟩ := Diagonal.triangle h c.vy
  by_cases o : G.Adj a b
  · exact c.double_skew h e xa ua vb yb o xt vt tp
  · exact n (flat_form h c xa ua vb yb o)

section Cases

variable {m0 m1 m2 m3 m4 d0 d4 f1 f2 f3 : Prop} [Decidable m0] [Decidable m1] [Decidable m2]
  [Decidable m3] [Decidable m4] [Decidable d0] [Decidable d4] [Decidable f1] [Decidable f2]
  [Decidable f3]

lemma gap_cases (n0 : m0 → ¬ m1) (n1 : m1 → ¬ m2) (n2 : m2 → ¬ m3) (n3 : m3 → ¬ m4)
    (a : m1 → f2) (b : m3 → f2) (c : m0 → f2) (d : m4 → f2) (e : m0 → m3 → d0)
    (f : m1 → m4 → d4) (i : d0 → m0) (j : d4 → m4) :
    (if m1 then (1 : ℚ) else 0) + (if m3 then 1 else 0) -
      (if m1 then 1 else 0) * (if m3 then 1 else 0) +
      (if m2 then 1 else 0) * (if f2 then 1 else 0) +
      (((if m0 then 1 else 0) - (if d0 then 1 else 0)) +
        ((if m4 then 1 else 0) - (if d4 then 1 else 0)) -
        ((if m0 then 1 else 0) - (if d0 then 1 else 0)) *
          ((if m4 then 1 else 0) - (if d4 then 1 else 0))) * (1 - (if m2 then 1 else 0)) ≤
      if f2 then 1 else 0 := by
  by_cases h1 : m1
  · have h0 : ¬ m0 := fun t => n0 t h1
    have h2 := n1 h1
    have g := a h1
    have k0 : ¬ d0 := fun t => h0 (i t)
    by_cases h4 : m4
    · have k4 := f h1 h4
      simp only [h0,h1,h2,h4,g,k0,k4,↓reduceIte]
      split <;> norm_num
    · have k4 : ¬ d4 := fun t => h4 (j t)
      simp only [h0,h1,h2,h4,g,k0,k4,↓reduceIte]
      split <;> norm_num
  by_cases h3 : m3
  · have h4 : ¬ m4 := n3 h3
    have h2 : ¬ m2 := fun t => n2 t h3
    have g := b h3
    have k4 : ¬ d4 := fun t => h4 (j t)
    by_cases h0 : m0
    · have k0 := e h0 h3
      simp only [h0,h1,h2,h3,h4,g,k0,k4,↓reduceIte]
      norm_num
    · have k0 : ¬ d0 := fun t => h0 (i t)
      simp only [h0,h1,h2,h3,h4,g,k0,k4,↓reduceIte]
      norm_num
  by_cases h2 : m2
  · simp only [h1,h2,h3,↓reduceIte]
    split <;> norm_num
  by_cases h0 : m0
  · have g := c h0
    simp only [h0,h1,h2,h3,g,↓reduceIte]
    by_cases h4 : m4 <;> by_cases k0 : d0 <;> by_cases k4 : d4 <;>
      first
        | exact (h4 (j k4)).elim
        | (simp only [h4,k0,k4,↓reduceIte]; norm_num)
  · have k0 : ¬ d0 := fun t => h0 (i t)
    by_cases h4 : m4
    · have g := d h4
      simp only [h0,h1,h2,h3,h4,g,k0,↓reduceIte]
      split <;> norm_num
    · have k4 : ¬ d4 := fun t => h4 (j t)
      simp only [h0,h1,h2,h3,h4,k0,k4,↓reduceIte]
      split <;> norm_num

lemma idle_gap_cases (n0 : m0 → ¬ m1) (n1 : m1 → ¬ m2) (n2 : m2 → ¬ m3) (n3 : m3 → ¬ m4)
    (a : m2 → f1) (b : m2 → f3) (c : m1 → f3) (d : m3 → f1) (e : m0 → f1) (f : m4 → f3)
    (i : d0 → m0) (j : d4 → m4) :
    (if m2 then (1 : ℚ) else 0) + (if m1 then 1 else 0) * (if f1 then 1 else 0) +
      (if m3 then 1 else 0) * (if f3 then 1 else 0) -
      (if m1 then 1 else 0) * (if m3 then 1 else 0) +
      ((if m0 then 1 else 0) - (if d0 then 1 else 0)) *
        ((if m4 then 1 else 0) - (if d4 then 1 else 0)) * (1 - (if m2 then 1 else 0)) ≤
      (if f1 then 1 else 0) * (if f3 then 1 else 0) := by
  by_cases h2 : m2
  · have h1 : ¬ m1 := fun t => n1 t h2
    simp only [h1,h2,n2 h2,a h2,b h2,↓reduceIte]
    norm_num
  by_cases h1 : m1
  · have h0 : ¬ m0 := fun t => n0 t h1
    have k0 : ¬ d0 := fun t => h0 (i t)
    have g := c h1
    by_cases h3 : m3
    · simp only [h0,h1,h2,h3,k0,g,d h3,↓reduceIte]
      norm_num
    · simp only [h0,h1,h2,h3,k0,g,↓reduceIte]
      split <;> norm_num
  by_cases h3 : m3
  · have h4 : ¬ m4 := n3 h3
    have k4 : ¬ d4 := fun t => h4 (j t)
    simp only [h1,h2,h3,h4,k4,d h3,↓reduceIte]
    split <;> norm_num
  by_cases h0 : m0
  · by_cases h4 : m4
    · simp only [h0,h1,h2,h3,h4,e h0,f h4,↓reduceIte]
      split <;> split <;> norm_num
    · have k4 : ¬ d4 := fun t => h4 (j t)
      simp only [h0,h1,h2,h3,h4,k4,↓reduceIte]
      split <;> split <;> norm_num
  · have k0 : ¬ d0 := fun t => h0 (i t)
    simp only [h0,h1,h2,h3,k0,↓reduceIte]
    split <;> split <;> norm_num

end Cases

noncomputable def lone (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ := met w - doubled h w

noncomputable def gapValue (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  lone h w * lone h (Walk.step h (Walk.step h (Walk.step h (Walk.step h w)))) *
    (1 - met (Walk.step h (Walk.step h w)))

lemma doubled_link (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    doubled h w * met (Walk.step h (Walk.step h w)) = 0 ∧
      met w * doubled h (Walk.step h (Walk.step h w)) = 0 := by
  classical
  unfold doubled met
  constructor
  · by_cases a : w.double h
    · rw [ite_eq_right (double_free h a),mul_zero]
    · rw [ite_eq_right a,zero_mul]
  · by_cases a : (Walk.step h (Walk.step h w)).double h
    · have b := double_free h (reverse_double h a)
      rw [Walk.reverse_two] at b
      rw [ite_eq_right fun n => b ((Walk.reverse_meets h w).mpr n),zero_mul]
    · rw [ite_eq_right a,mul_zero]

lemma gap_bound (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : let s := Walk.step h
    met (s w) + met (s (s (s w))) - linkValue h (s w) + met (s (s w)) * flat (s (s w)) +
      (lone h w - linkValue h w) + (lone h (s (s (s (s w)))) - linkValue h (s (s w))) -
        gapValue h w ≤ flat (s (s w)) := by
  classical
  intro s
  have one (w : Walk G) : met (s w) + met (s (s (s w))) - met (s w) * met (s (s (s w))) +
      met (s (s w)) * flat (s (s w)) +
      (lone h w + lone h (s (s (s (s w)))) - lone h w * lone h (s (s (s (s w))))) *
        (1 - met (s (s w))) ≤ flat (s (s w)) := by
    unfold lone met doubled flat
    exact gap_cases (meets_next h) (meets_next h) (meets_next h) (meets_next h)
      (flat_step h) (flat_back h) (flat_after h) (flat_before h) (fun a b => ⟨a,b⟩)
      (fun a b => ⟨b,by
        have t := double_period h (w := s w) ⟨a,b⟩
        change (s (s (s (s (s (s (s w))))))).meets
        change s (s (s (s (s (s (s w)))))) = s w at t
        rw [t]
        exact a⟩) (fun a => a.1) fun a => a.1
  have t := one w
  have a := (doubled_link h w).1
  have b := (doubled_link h (s (s w))).2
  change doubled h w * met (s (s w)) = 0 at a
  change met (s (s w)) * doubled h (s (s (s (s w)))) = 0 at b
  have q1 : linkValue h w = met w * met (s (s w)) := rfl
  have q2 : linkValue h (s (s w)) = met (s (s w)) * met (s (s (s (s w)))) := rfl
  have e1 : lone h w * (1 - met (s (s w))) = lone h w - linkValue h w := by
    rw [q1]
    unfold lone
    linear_combination a
  have e2 : lone h (s (s (s (s w)))) * (1 - met (s (s w))) =
      lone h (s (s (s (s w)))) - linkValue h (s (s w)) := by
    rw [q2]
    unfold lone
    linear_combination b
  have e3 : (lone h w + lone h (s (s (s (s w)))) - lone h w * lone h (s (s (s (s w))))) *
      (1 - met (s (s w))) = (lone h w - linkValue h w) +
        (lone h (s (s (s (s w)))) - linkValue h (s (s w))) - gapValue h w := by
    have g : gapValue h w = lone h w * lone h (s (s (s (s w)))) * (1 - met (s (s w))) := rfl
    linear_combination e1 + e2 + g
  have e4 : linkValue h (s w) = met (s w) * met (s (s (s w))) := rfl
  rw [e3] at t
  linarith only [t,e4]

theorem flat_gaps (h : G.IsSRGWith 99 14 1 2) :
    4 * (∑ w : Walk G, met w) - 2 * (∑ w, doubled h w) + (∑ w : Walk G, met w * flat w) -
      3 * (∑ w, linkValue h w) - (∑ w, gapValue h w) ≤ ∑ w : Walk G, flat w := by
  classical
  let s := Walk.step h
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have a := sum_le_sum (s := univ) fun w _ => gap_bound h w
  have l0 : (∑ w, lone h w) = (∑ w : Walk G, met w) - ∑ w, doubled h w := sum_sub_distrib _ _
  have m1 := s1 met
  have m2 := s1 fun w => met (s w)
  have m3 := s1 fun w => met (s (s w))
  have l1 := s1 (linkValue h)
  have l2 := s1 fun w => linkValue h (s w)
  have f1 := s1 flat
  have f2 := s1 fun w => flat (s w)
  have g1 := s1 fun w => met w * flat w
  have g2 := s1 fun w => met (s w) * flat (s w)
  have o1 := s1 (lone h)
  have o2 := s1 fun w => lone h (s w)
  have o3 := s1 fun w => lone h (s (s w))
  have o4 := s1 fun w => lone h (s (s (s w)))
  simp only [sum_add_distrib,sum_sub_distrib] at a
  linarith only [a,l0,m1,m2,m3,l1,l2,f1,f2,g1,g2,o1,o2,o3,o4]

theorem own_flats (h : G.IsSRGWith 99 14 1 2) :
    2 * (∑ w, linkValue h w) - (∑ w, middleValue h w) + (∑ w : Walk G, doubled h w * flat w) ≤
      ∑ w : Walk G, met w * flat w := by
  classical
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have r1 (F : Walk G → ℚ) : (∑ w, F (Walk.reverse w)) = ∑ w, F w := Equiv.sum_comp R F
  have one (w : Walk G) : linkValue h w + linkValue h (Walk.reverse w) - middleValue h w +
      doubled h w * flat w ≤ met w * flat w := by
    unfold middleValue linkValue met doubled flat
    by_cases m : w.meets
    · have n := (Walk.reverse_meets h w).mpr m
      rw [ite_eq_left m,ite_eq_left n]
      by_cases d : w.double h
      · rw [ite_eq_right (double_free h d),ite_eq_right (double_free h (reverse_double h d)),
          ite_eq_left d]
        norm_num
      · rw [ite_eq_right d]
        by_cases a : (Walk.step h (Walk.step h w)).meets
        · rw [ite_eq_left a,ite_eq_left (flat_before h a)]
          split <;> norm_num
        · rw [ite_eq_right a]
          by_cases b : (Walk.step h (Walk.step h (Walk.reverse w))).meets
          · have f := flat_before h b
            rw [reverse_directions h] at f
            rw [ite_eq_left b,ite_eq_left f]
            norm_num
          · rw [ite_eq_right b]
            split <;> norm_num
    · have n : ¬ (Walk.reverse w).meets := fun t => m ((Walk.reverse_meets h w).mp t)
      have d : ¬ w.double h := fun t => m t.1
      rw [ite_eq_right m,ite_eq_right n,ite_eq_right d]
      norm_num
  have a := sum_le_sum (s := univ) fun w _ => one w
  have b := r1 (linkValue h)
  simp only [sum_add_distrib,sum_sub_distrib] at a
  linarith only [a,b]

theorem skew_gaps (h : G.IsSRGWith 99 14 1 2) :
    2 * (∑ w, skewValue h w) ≤ 16632 - 12 * ((prismPairs G).card : ℚ) -
        2 * (∑ w : Walk G, met w) - (∑ w : Walk G, met w * flat w) + (∑ w, linkValue h w) -
        (∑ w, doubled h w) + (∑ w : Walk G, doubled h w * flat w) - (∑ w, gapValue h w) ∧
      2 * (∑ w, skewValue h w) ≤ 24 * ((prismPairs G).card : ℚ) - 4 * doubleCount G -
        (∑ w : Walk G, met w) + (∑ w : Walk G, met w * flat w) - (∑ w, doubled h w) +
          ∑ w : Walk G, doubled h w * flat w := by
  classical
  let s := Walk.step h
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have r1 (F : Walk G → ℚ) : (∑ w, F (Walk.reverse w)) = ∑ w, F w := Equiv.sum_comp R F
  have two (w : Walk G) : met (s (s w)) + met (s w) * flat (s w) +
      met (s (s (s w))) * flat (s (s (s w))) - met (s w) * met (s (s (s w))) +
        lone h w * lone h (s (s (s (s w)))) * (1 - met (s (s w))) ≤
          flat (s w) * flat (s (s (s w))) := by
    unfold lone met doubled flat
    exact idle_gap_cases (meets_next h) (meets_next h) (meets_next h) (meets_next h)
      (flat_back h) (flat_step h) (flat_after h) (flat_before h) (flat_step h) (flat_back h)
      (fun a => a.1) fun a => a.1
  have own (w : Walk G) : skewValue h w + skewValue h (Walk.reverse w) ≤
      2 * rungValue w - (met w + doubled h w) * (1 - flat w) := by
    have t := skew_met h w
    by_cases d : w.double h
    · have m := d.1
      by_cases f : Diagonal.directions G w.1.1 w.1.2.2.1 = 0
      · have e : flat w = 1 := by unfold flat; exact ite_eq_left f
        rw [e] at t ⊢
        linarith only [t]
      · have f' : Diagonal.directions G (Walk.reverse w).1.1 (Walk.reverse w).1.2.2.1 ≠ 0 := by
          rw [reverse_directions h]; exact f
        have r : runged w := by
          by_contra o
          exact f (flat_unprism h (meets_prism h m) o)
        unfold skewValue rungValue met doubled flat
        rw [ite_eq_right fun a => double_ahead h d f a.2,
          ite_eq_right fun a => double_ahead h (reverse_double h d) f' a.2,ite_eq_left r,
          ite_eq_left m,ite_eq_left d,ite_eq_right f]
        norm_num
    · have e : doubled h w = 0 := by unfold doubled; exact ite_eq_right d
      rw [e,add_zero]
      exact t
  have three (w : Walk G) : (met w + doubled h w) * (1 - flat w) ≤
      met w * (1 - flat w) * (1 - skewValue h w) +
        met w * (1 - flat w) * (1 - skewValue h (Walk.reverse w)) := by
    have t := own w
    by_cases m : w.meets
    · by_cases f : Diagonal.directions G w.1.1 w.1.2.2.1 = 0
      · have e : flat w = 1 := by unfold flat; exact ite_eq_left f
        rw [e]; norm_num
      · have r : runged w := by
          by_contra o
          exact f (flat_unprism h (meets_prism h m) o)
        have e : flat w = 0 := by unfold flat; exact ite_eq_right f
        have e1 : met w = 1 := by unfold met; exact ite_eq_left m
        have e2 : rungValue w = 1 := by unfold rungValue; exact ite_eq_left r
        rw [e,e1,e2] at t
        rw [e,e1]
        linarith only [t]
    · have e1 : met w = 0 := by unfold met; exact ite_eq_right m
      have e2 : doubled h w = 0 := by unfold doubled; exact ite_eq_right fun d => m d.1
      rw [e1,e2]; norm_num
  have b := sum_le_sum (s := univ) fun w _ => two w
  have c := sum_le_sum (s := univ) fun w _ => three w
  have d := sum_le_sum (s := univ) fun w _ => own w
  have m1 := s1 met
  have m2 := s1 fun w => met (s w)
  have y1 := s1 fun w => met w * flat w
  have y2 := s1 fun w => met (s w) * flat (s w)
  have y3 := s1 fun w => met (s (s w)) * flat (s (s w))
  have l1 := s1 fun w => met w * met (s (s w))
  have f1 := s1 fun w => flat w * flat (s (s w))
  have o : (∑ w, linkValue h w) = ∑ w, met w * met (s (s w)) := rfl
  have g : (∑ w, gapValue h w) =
      ∑ w, lone h w * lone h (s (s (s (s w)))) * (1 - met (s (s w))) := rfl
  have y : (∑ w : Walk G, (met w + doubled h w) * (1 - flat w)) = (∑ w : Walk G, met w) +
      (∑ w, doubled h w) - (∑ w : Walk G, met w * flat w) -
        ∑ w : Walk G, doubled h w * flat w := by
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have e : (∑ w : Walk G, flat w * flat (s (s w))) =
      ∑ w : Walk G, flat w * flat (Walk.step h (Walk.step h w)) := rfl
  have r := r1 (skewValue h)
  simp only [sum_add_distrib,sum_sub_distrib] at b
  rw [sum_add_distrib,y] at c
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,y,rungs_total h] at d
  constructor
  · linarith only [skew_slots h,b,c,m1,m2,y1,y2,y3,l1,f1,o,g,e]
  · linarith only [d,r]

theorem gap_signs (h : G.IsSRGWith 99 14 1 2) :
    0 ≤ (∑ w, gapValue h w) ∧ 0 ≤ (∑ w, middleValue (G := G) h w) ∧
      0 ≤ (∑ w : Walk G, doubled h w * flat w) ∧
        (∑ w : Walk G, doubled h w * flat w) ≤ ∑ w, doubled h w := by
  classical
  have l (w : Walk G) : 0 ≤ lone h w := by
    unfold lone met doubled
    by_cases d : w.double h
    · rw [ite_eq_left d,ite_eq_left d.1]; norm_num
    · rw [ite_eq_right d]
      split <;> norm_num
  have m (w : Walk G) : 0 ≤ 1 - met w := by linarith only [(met_range w).2]
  have k (w : Walk G) : 0 ≤ linkValue h w := mul_nonneg (met_range w).1 (met_range _).1
  have d (w : Walk G) : 0 ≤ doubled h w * flat w ∧ doubled h w * flat w ≤ doubled h w := by
    unfold doubled flat
    split <;> split <;> norm_num
  exact ⟨sum_nonneg fun w _ => mul_nonneg (mul_nonneg (l w) (l _)) (m _),
    sum_nonneg fun w _ => mul_nonneg (k w) (met_range _).1,sum_nonneg fun w _ => (d w).1,
    sum_le_sum fun w _ => (d w).2⟩

end Conway99.Correspondence
