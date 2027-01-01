module

public import Conway99.SkewCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

section Cases

variable {m n l p q f g a b : Prop} [Decidable m] [Decidable n] [Decidable l] [Decidable p]
  [Decidable q] [Decidable f] [Decidable g] [Decidable a] [Decidable b]

lemma waste_cases (pf : p → ¬ f) (qg : q → ¬ g) (ap : a → p) (bq : b → q) (ab : a → ¬ b)
    (qf : q → ¬ p → f) (mg : m → g) (nf : n → f) (mp : m → ¬ f → p) :
    (if a then (1 : ℚ) else 0) + (if b then 1 else 0) +
      (if f then 1 else 0) * (if g then 1 else 0) +
      (if m then 1 else 0) * (1 - (if f then 1 else 0)) * (1 - (if a then 1 else 0)) +
      (if n then 1 else 0) * (1 - (if g then 1 else 0)) * (1 - (if b then 1 else 0)) ≤
        (if p then 1 else 0) + if f then 1 else 0 := by
  by_cases hp : p
  · have hf := pf hp
    have hn : ¬ n := fun t => hf (nf t)
    by_cases ha : a
    · have hb := ab ha
      simp only [hp,hf,hn,ha,hb,↓reduceIte]
      norm_num
    · by_cases hm : m
      · have hg := mg hm
        have hb : ¬ b := fun t => qg (bq t) hg
        simp only [hp,hf,hn,ha,hb,hm,hg,↓reduceIte]
        norm_num
      · simp only [hp,hf,hn,ha,hm,↓reduceIte]
        split <;> norm_num
  · have ha : ¬ a := fun t => hp (ap t)
    by_cases hf : f
    · by_cases hg : g
      · have hb : ¬ b := fun t => qg (bq t) hg
        simp only [hp,hf,hg,ha,hb,↓reduceIte]
        norm_num
      · simp only [hp,hf,hg,ha,↓reduceIte]
        by_cases hb : b
        · simp only [hb,↓reduceIte]
          split <;> split <;> norm_num
        · simp only [hb,↓reduceIte]
          split <;> split <;> norm_num
    · have hb : ¬ b := fun t => hf (qf (bq t) hp)
      have hm : ¬ m := fun t => hp (mp t hf)
      have hn : ¬ n := fun t => hf (nf t)
      simp only [hp,hf,ha,hb,hm,hn,↓reduceIte]
      norm_num

lemma idle_cases (ml : m → ¬ l) (ln : l → ¬ n) (lf : l → f) (lg : l → g) (mg : m → g)
    (nf : n → f) : (if l then (1 : ℚ) else 0) + (if m then 1 else 0) * (if f then 1 else 0) +
      (if n then 1 else 0) * (if g then 1 else 0) - (if m then 1 else 0) * (if n then 1 else 0) ≤
        (if f then 1 else 0) * (if g then 1 else 0) := by
  by_cases hl : l
  · have hm : ¬ m := fun t => ml t hl
    simp only [hl,hm,ln hl,lf hl,lg hl,↓reduceIte]
    norm_num
  by_cases hm : m
  · have hg := mg hm
    by_cases hn : n
    · simp only [hl,hm,hn,hg,nf hn,↓reduceIte]
      norm_num
    · simp only [hl,hm,hn,hg,↓reduceIte]
      split <;> norm_num
  by_cases hn : n
  · simp only [hl,hm,hn,nf hn,↓reduceIte]
    split <;> norm_num
  · simp only [hl,hm,hn,↓reduceIte]
    split <;> split <;> norm_num

end Cases

theorem skew_slots (h : G.IsSRGWith 99 14 1 2) :
    2 * (∑ w, skewValue h w) + (∑ w : Walk G, flat w * flat (Walk.step h (Walk.step h w))) +
      (∑ w, met w * (1 - flat w) * (1 - skewValue h w)) +
        (∑ w, met w * (1 - flat w) * (1 - skewValue h (Walk.reverse w))) ≤
          16632 - 12 * ((prismPairs G).card : ℚ) := by
  classical
  let s := Walk.step h
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have r1 (F : Walk G → ℚ) : (∑ w, F (Walk.reverse w)) = ∑ w, F w := Equiv.sum_comp R F
  let back (w : Walk G) : ℚ := skewValue h (Walk.reverse w)
  have fr {w : Walk G} (m : runged w) : ¬ Diagonal.directions G w.1.1 w.1.2.2.1 = 0 := by
    rw [m.1]; norm_num
  have one (w : Walk G) : skewValue h w + back (s (s w)) + flat w * flat (s (s w)) +
      met w * (1 - flat w) * (1 - skewValue h w) +
        met (s (s w)) * (1 - flat (s (s w))) * (1 - back (s (s w))) ≤ rungValue w + flat w := by
    have rt := reverse_runged h (s (s w))
    simp only [back]
    unfold skewValue rungValue flat met
    exact waste_cases (q := runged (s (s w))) fr fr (fun a => a.1) (fun a => rt.mp a.1)
      (fun a b => skew_half h a.1.2 a.2 b.2)
      (fun a b => flat_unprism h (prism_steps h a.2) b) (flat_after h) (flat_before h)
      (fun a b => by
        by_contra o
        exact b (flat_unprism h (meets_prism h a) o))
  have a := sum_le_sum (s := univ) fun w _ => one w
  have b1 := s1 back
  have b2 := s1 fun w => back (s w)
  have q1 := s1 fun w => met w * (1 - flat w) * (1 - back w)
  have q2 := s1 fun w => met (s w) * (1 - flat (s w)) * (1 - back (s w))
  have r := r1 (skewValue h)
  change (∑ w, back w) = _ at r
  simp only [sum_add_distrib] at a
  rw [rungs_total h,flat_total h] at a
  change _ + _ + _ + (∑ w, met w * (1 - flat w) * (1 - back w)) ≤ _
  linarith only [a,b1,b2,q1,q2,r]

theorem skew_waste (h : G.IsSRGWith 99 14 1 2) :
    2 * (∑ w, skewValue h w) ≤ 16632 - 12 * ((prismPairs G).card : ℚ) -
      2 * (∑ w : Walk G, met w) - (∑ w : Walk G, met w * flat w) + ∑ w, linkValue h w := by
  classical
  let s := Walk.step h
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have two (w : Walk G) : met (s w) + met w * flat w + met (s (s w)) * flat (s (s w)) -
      met w * met (s (s w)) ≤ flat w * flat (s (s w)) := by
    unfold flat met
    exact idle_cases (meets_next h) (meets_next h) (flat_back h) (flat_step h) (flat_after h)
      (flat_before h)
  have three (w : Walk G) : met w * (1 - flat w) ≤
      met w * (1 - flat w) * (1 - skewValue h w) +
        met w * (1 - flat w) * (1 - skewValue h (Walk.reverse w)) := by
    have t := skew_met h w
    unfold met flat rungValue at *
    by_cases m : w.meets
    · by_cases f : Diagonal.directions G w.1.1 w.1.2.2.1 = 0
      · rw [ite_eq_left m,ite_eq_left f]; norm_num
      · have r : runged w := by
          by_contra o
          exact f (flat_unprism h (meets_prism h m) o)
        rw [ite_eq_left m,ite_eq_right f,ite_eq_left r] at t
        rw [ite_eq_left m,ite_eq_right f]
        linarith only [t]
    · rw [ite_eq_right m]; norm_num
  have b := sum_le_sum (s := univ) fun w _ => two w
  have c := sum_le_sum (s := univ) fun w _ => three w
  have m1 := s1 met
  have y1 := s1 fun w => met w * flat w
  have y2 := s1 fun w => met (s w) * flat (s w)
  have o : (∑ w, linkValue h w) = ∑ w, met w * met (s (s w)) := rfl
  have y : (∑ w : Walk G, met w * (1 - flat w)) = (∑ w : Walk G, met w) -
      ∑ w : Walk G, met w * flat w := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have e : (∑ w : Walk G, flat w * flat (s (s w))) =
      ∑ w : Walk G, flat w * flat (Walk.step h (Walk.step h w)) := rfl
  simp only [sum_add_distrib,sum_sub_distrib] at b
  rw [sum_add_distrib,y] at c
  linarith only [skew_slots h,b,c,m1,y1,y2,o,e]

end Conway99.Correspondence
