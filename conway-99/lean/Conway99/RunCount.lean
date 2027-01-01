module

public import Conway99.RunRules

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

lemma cover_value (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    (walkPrism w = 0 ∧ ((rungValue w = 1 ∧ flat w = 0) ∨ (rungValue w = 0 ∧ flat w = 1))) ∨
      (walkPrism w ≠ 0 ∧ rungValue w = 0 ∧ flat w = 0) := by
  classical
  by_cases p : walkPrism w = 0
  · refine Or.inl ⟨p,?_⟩
    by_cases r : runged w
    · refine Or.inl ⟨ite_eq_left r,ite_eq_right ?_⟩
      rw [r.1]; norm_num
    · exact Or.inr ⟨ite_eq_right r,ite_eq_left (flat_unprism h p r)⟩
  · exact Or.inr ⟨p,ite_eq_right fun r => p r.2,ite_eq_right fun f => p (flat_prism h f)⟩

lemma cover_next (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    rungValue (Walk.step h w) + flat (Walk.step h w) = rungValue w + flat w := by
  have t := prism_turns h w
  rcases cover_value h w with ⟨p,a⟩|⟨p,a,a'⟩ <;>
    rcases cover_value h (Walk.step h w) with ⟨q,b⟩|⟨q,b,b'⟩
  · rcases a with ⟨a,a'⟩|⟨a,a'⟩ <;> rcases b with ⟨b,b'⟩|⟨b,b'⟩ <;> rw [a,a',b,b'] <;> norm_num
  · exact (q (t.mpr p)).elim
  · exact (p (t.mp q)).elim
  · rw [a,a',b,b']

noncomputable def fullValue (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  skewValue h w * skewValue h (Walk.reverse w)

noncomputable def soleGap (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  rungValue w * flat (Walk.step h w) * rungValue (Walk.step h (Walk.step h w))

noncomputable def wideGap (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  flat w * flat (Walk.step h w) * rungValue (Walk.step h (Walk.step h w))

noncomputable def deepGap (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  flat w * flat (Walk.step h w) * flat (Walk.step h (Walk.step h w))

lemma skew_cases (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    skewValue h w = 0 ∨ (skewValue h w = 1 ∧ runged w ∧ ahead h w) := by
  classical
  by_cases a : runged w ∧ ahead h w
  · exact Or.inr ⟨ite_eq_left a,a⟩
  · exact Or.inl (ite_eq_right a)

lemma full_cases (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : fullValue h w = 0 ∨
    (fullValue h w = 1 ∧ runged w ∧ ahead h w ∧ ahead h (Walk.reverse w)) := by
  unfold fullValue
  rcases skew_cases h w with a|⟨a,r,b⟩
  · exact Or.inl (by rw [a,zero_mul])
  · rcases skew_cases h (Walk.reverse w) with c|⟨c,_,d⟩
    · exact Or.inl (by rw [c,mul_zero])
    · exact Or.inr ⟨by rw [a,c,mul_one],r,b,d⟩

lemma rung_value {w : Walk G} (r : runged w) : rungValue w = 1 ∧ flat w = 0 := by
  classical
  refine ⟨ite_eq_left r,ite_eq_right ?_⟩
  rw [r.1]; norm_num

lemma value_rung {w : Walk G} (r : rungValue w = 1) : runged w := by
  classical
  by_contra n
  have t : rungValue w = 0 := ite_eq_right n
  rw [t] at r
  norm_num at r

lemma start_bound (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : let s := Walk.step h
    fullValue h (s w) * flat w + fullValue h (s (s w)) * (rungValue (s w) * flat w) +
      met (s w) * (1 - flat (s w)) ≤ flat w * rungValue (s w) := by
  classical
  intro s
  by_cases m : (s w).meets
  · have f : flat w = 1 := ite_eq_left (flat_back h m)
    have f2 : flat (s (s w)) = 1 := ite_eq_left (flat_step h m)
    have g : fullValue h (s (s w)) = 0 := by
      rcases full_cases h (s (s w)) with e|⟨_,r,_⟩
      · exact e
      · rw [(rung_value r).2] at f2; norm_num at f2
    have o : met (s w) = 1 := ite_eq_left m
    have k := skew_met h (s w)
    rw [f,g,o]
    rcases cover_value h (s w) with ⟨_,⟨a,b⟩|⟨a,b⟩⟩|⟨p,_,_⟩
    · rw [a,b,o] at k
      rw [a,b]
      have e : fullValue h (s w) = 0 := by
        rcases full_cases h (s w) with e|⟨_,r,c,d⟩
        · exact e
        · have c1 : skewValue h (s w) = 1 := ite_eq_left ⟨r,c⟩
          have c2 : skewValue h (Walk.reverse (s w)) = 1 :=
            ite_eq_left ⟨(reverse_runged h _).mpr r,d⟩
          rw [c1,c2] at k; norm_num at k
      rw [e]; norm_num
    · rw [a,b]
      have e : fullValue h (s w) = 0 := by
        rcases full_cases h (s w) with e|⟨_,r,_⟩
        · exact e
        · rw [(rung_value r).1] at a; norm_num at a
      rw [e]; norm_num
    · exact (p (meets_prism h m)).elim
  · have o : met (s w) = 0 := ite_eq_right m
    rw [o]
    have fz : flat w = 0 ∨ flat w = 1 := by unfold flat; split <;> simp
    rcases fz with f|f
    · rw [f]; norm_num
    rw [f]
    rcases full_cases h (s w) with e|⟨e,r,a,a'⟩
    · rw [e]
      rcases full_cases h (s (s w)) with g|⟨g,_,_,_⟩
      · have z : 0 ≤ rungValue (s w) := by unfold rungValue; split <;> norm_num
        rw [g]; linarith only [z]
      · rw [g]; linarith only []
    · rw [e,(rung_value r).1]
      rcases full_cases h (s (s w)) with g|⟨_,r',b,b'⟩
      · rw [g]; norm_num
      · exact (ahead_full h r a a' r' b b').elim

lemma full_start (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : let s := Walk.step h
    fullValue h (s (s w)) ≤ fullValue h (s (s w)) * flat (s w) +
      fullValue h (s (s w)) * (rungValue (s w) * flat w) := by
  intro s
  rcases full_cases h (s (s w)) with e|⟨e,r,a,a'⟩
  · rw [e]; norm_num
  rw [e]
  have c1 := cover_next h (s w)
  have c0 := cover_next h w
  change rungValue (s (s w)) + flat (s (s w)) = _ at c1
  change rungValue (s w) + flat (s w) = _ at c0
  rw [(rung_value r).1,(rung_value r).2] at c1
  have near := cover_value h (s w)
  have far := cover_value h w
  rcases near with ⟨_,⟨b,b'⟩|⟨b,b'⟩⟩|⟨_,b,b'⟩
  · rcases far with ⟨_,⟨d,d'⟩|⟨d,d'⟩⟩|⟨_,d,d'⟩
    · exfalso
      have t := (reverse_runged h _).mpr r
      refine ahead_prisms h t a' ?_ ?_
      · rw [Walk.reverse_step]
        exact (reverse_runged h _).mpr (value_rung b)
      · rw [Walk.reverse_two]
        exact (reverse_runged h _).mpr (value_rung d)
    · rw [b,b',d']; norm_num
    · rw [b,b',d,d'] at c0; norm_num at c0
  · rw [b,b']; norm_num
  · rw [b,b'] at c1; norm_num at c1

lemma own_arrows (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    skewValue h w + skewValue h (Walk.reverse w) + doubled h w * (1 - flat w) ≤
      rungValue w + fullValue h w := by
  classical
  have r0 : 0 ≤ rungValue w := by unfold rungValue; split <;> norm_num
  by_cases d : w.double h ∧ Diagonal.directions G w.1.1 w.1.2.2.1 ≠ 0
  · have f' : Diagonal.directions G (Walk.reverse w).1.1 (Walk.reverse w).1.2.2.1 ≠ 0 := by
      rw [reverse_directions h]; exact d.2
    have r : runged w := by
      by_contra o
      exact d.2 (flat_unprism h (meets_prism h d.1.1) o)
    have e1 : skewValue h w = 0 := ite_eq_right fun a => double_ahead h d.1 d.2 a.2
    have e2 : skewValue h (Walk.reverse w) = 0 :=
      ite_eq_right fun a => double_ahead h (reverse_double h d.1) f' a.2
    have e3 : doubled h w = 1 := ite_eq_left d.1
    unfold fullValue
    rw [e1,e2,e3,(rung_value r).1,(rung_value r).2]
    norm_num
  · have e : doubled h w * (1 - flat w) = 0 := by
      by_cases a : w.double h
      · have b : flat w = 1 := ite_eq_left (by by_contra n; exact d ⟨a,n⟩)
        rw [b]; ring
      · have b : doubled h w = 0 := ite_eq_right a
        rw [b]; ring
    rw [e]
    unfold fullValue
    rcases skew_cases h w with a|⟨a,r,_⟩ <;> rcases skew_cases h (Walk.reverse w) with b|⟨b,r',_⟩
    · rw [a,b]; linarith only [r0]
    · rw [a,b,(rung_value ((reverse_runged h w).mp r')).1]; norm_num
    · rw [a,b,(rung_value r).1]; norm_num
    · rw [a,b,(rung_value r).1]; norm_num

end Conway99.Correspondence
