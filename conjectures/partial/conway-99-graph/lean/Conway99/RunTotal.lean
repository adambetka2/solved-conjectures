module

public import Conway99.RunCount
public import Conway99.BalancedPeriods
public import Conway99.EdgeNine

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

section Cases

variable {m0 m1 m2 m3 m4 d0 d4 f1 f2 f3 : Prop} [Decidable m0] [Decidable m1] [Decidable m2]
  [Decidable m3] [Decidable m4] [Decidable d0] [Decidable d4] [Decidable f1] [Decidable f2]
  [Decidable f3]

lemma deep_cases (n1 : m1 → ¬ m2) (n2 : m2 → ¬ m3) (n0 : m0 → ¬ m1) (n3 : m3 → ¬ m4)
    (a : m2 → f1) (b : m2 → f3) (c : m1 → f3) (d : m3 → f1) (e : m0 → f1) (f : m4 → f3)
    (g1 : m1 → f2) (g3 : m3 → f2) (g0 : m0 → f2) (i : d0 → m0) (j : d4 → m4) :
    (if m2 then (1 : ℚ) else 0) * (if f2 then 1 else 0) +
      (if m1 then 1 else 0) * (if f1 then 1 else 0) +
      (if m3 then 1 else 0) * (if f3 then 1 else 0) -
      (if m1 then 1 else 0) * (if m3 then 1 else 0) +
      ((if m0 then 1 else 0) - (if d0 then 1 else 0)) *
        ((if m4 then 1 else 0) - (if d4 then 1 else 0)) * (1 - (if m2 then 1 else 0)) ≤
      (if f1 then 1 else 0) * (if f2 then 1 else 0) * (if f3 then 1 else 0) := by
  by_cases h2 : m2
  · have h1 : ¬ m1 := fun t => n1 t h2
    simp only [h1,h2,n2 h2,a h2,b h2,↓reduceIte]
    split <;> norm_num
  by_cases h1 : m1
  · have h0 : ¬ m0 := fun t => n0 t h1
    have k0 : ¬ d0 := fun t => h0 (i t)
    by_cases h3 : m3
    · simp only [h0,h1,h2,h3,k0,c h1,g1 h1,d h3,↓reduceIte]
      norm_num
    · simp only [h0,h1,h2,h3,k0,c h1,g1 h1,↓reduceIte]
      split <;> norm_num
  by_cases h3 : m3
  · have h4 : ¬ m4 := n3 h3
    have k4 : ¬ d4 := fun t => h4 (j t)
    simp only [h1,h2,h3,h4,k4,d h3,g3 h3,↓reduceIte]
    split <;> norm_num
  by_cases h0 : m0
  · by_cases h4 : m4
    · simp only [h0,h1,h2,h3,h4,e h0,f h4,g0 h0,↓reduceIte]
      split <;> split <;> norm_num
    · have k4 : ¬ d4 := fun t => h4 (j t)
      simp only [h0,h1,h2,h3,h4,k4,↓reduceIte]
      split <;> split <;> split <;> split <;> norm_num
  · have k0 : ¬ d0 := fun t => h0 (i t)
    simp only [h0,h1,h2,h3,k0,↓reduceIte]
    split <;> split <;> split <;> norm_num

end Cases

lemma value_range (w : Walk G) : (rungValue w = 0 ∨ rungValue w = 1) ∧ (flat w = 0 ∨ flat w = 1) := by
  constructor
  · unfold rungValue; split <;> simp
  · unfold flat; split <;> simp

lemma sole_bound (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : let s := Walk.step h
    met (s w) + met (s (s (s w))) - linkValue h (s w) + met (s (s w)) * flat (s (s w)) +
      (lone h w - linkValue h w) + (lone h (s (s (s (s w)))) - linkValue h (s (s w))) -
        gapValue h w + soleGap h (s w) ≤ flat (s (s w)) := by
  classical
  intro s
  have t := gap_bound h w
  change met (s w) + met (s (s (s w))) - linkValue h (s w) + met (s (s w)) * flat (s (s w)) +
    (lone h w - linkValue h w) + (lone h (s (s (s (s w)))) - linkValue h (s (s w))) -
      gapValue h w ≤ flat (s (s w)) at t
  have g : soleGap h (s w) = rungValue (s w) * flat (s (s w)) * rungValue (s (s (s w))) := rfl
  by_cases r : runged (s w) ∧ runged (s (s (s w)))
  · have n {z : Walk G} (q : runged z) : Diagonal.directions G z.1.1 z.1.2.2.1 ≠ 0 := by
      rw [q.1]; norm_num
    have m0 : ¬ w.meets := fun m => n r.1 (flat_step h m)
    have m1 : ¬ (s w).meets := fun m => n r.2 (flat_after h m)
    have m2 : ¬ (s (s w)).meets := fun m => n r.1 (flat_back h m)
    have m3 : ¬ (s (s (s w))).meets := fun m => n r.1 (flat_before h m)
    have m4 : ¬ (s (s (s (s w)))).meets := fun m => n r.2 (flat_back h m)
    have z0 : met w = 0 := ite_eq_right m0
    have z1 : met (s w) = 0 := ite_eq_right m1
    have z2 : met (s (s w)) = 0 := ite_eq_right m2
    have z3 : met (s (s (s w))) = 0 := ite_eq_right m3
    have z4 : met (s (s (s (s w)))) = 0 := ite_eq_right m4
    have l0 : lone h w = 0 := by
      have e : doubled h w = 0 := ite_eq_right fun d => m0 d.1
      unfold lone; rw [z0,e,sub_zero]
    have l4 : lone h (s (s (s (s w)))) = 0 := by
      have e : doubled h (s (s (s (s w)))) = 0 := ite_eq_right fun d => m4 d.1
      unfold lone; rw [z4,e,sub_zero]
    have k0 : linkValue h w = 0 := by unfold linkValue; rw [z0,zero_mul]
    have k1 : linkValue h (s w) = 0 := by unfold linkValue; rw [z1,zero_mul]
    have k2 : linkValue h (s (s w)) = 0 := by unfold linkValue; rw [z2,zero_mul]
    have q : gapValue h w = 0 := by unfold gapValue; rw [l0,zero_mul,zero_mul]
    rw [g,z1,z2,z3,l0,l4,k0,k1,k2,q,(rung_value r.1).1,(rung_value r.2).1]
    linarith only []
  · have z : soleGap h (s w) = 0 := by
      rw [g]
      by_cases a : runged (s w)
      · have b : rungValue (s (s (s w))) = 0 := ite_eq_right fun b => r ⟨a,b⟩
        rw [b,mul_zero]
      · have b : rungValue (s w) = 0 := ite_eq_right a
        rw [b,zero_mul,zero_mul]
    rw [z]
    linarith only [t]

theorem run_total (h : G.IsSRGWith 99 14 1 2) :
    2 * (∑ w, skewValue h w) + (∑ w : Walk G, met w * (1 - flat w)) +
        (∑ w : Walk G, doubled h w * (1 - flat w)) ≤
      12 * ((prismPairs G).card : ℚ) - 2 * doubleCount G + (∑ w, soleGap h w) + ∑ w, wideGap h w := by
  let s := Walk.step h
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have r1 : (∑ w, skewValue h (Walk.reverse w)) = ∑ w, skewValue h w :=
    Equiv.sum_comp R (skewValue h)
  have a := sum_le_sum (s := univ) fun w _ => start_bound h w
  have b := sum_le_sum (s := univ) fun w _ => full_start h w
  have c := sum_le_sum (s := univ) fun w _ => own_arrows h w
  have d := sum_congr (s₁ := (univ : Finset (Walk G))) rfl fun w _ =>
    show soleGap h w + wideGap h w = flat (s w) * rungValue (s (s w)) by
      have e := cover_next h w
      change rungValue w * flat (s w) * rungValue (s (s w)) +
        flat w * flat (s w) * rungValue (s (s w)) = _
      change rungValue (s w) + flat (s w) = _ at e
      rcases (value_range (s w)).2 with f|f
      · rw [f]; ring
      · have g : rungValue (s w) = 0 := by
          rcases cover_value h (s w) with ⟨_,⟨_,k⟩|⟨k,_⟩⟩|⟨_,k,_⟩
          · change flat (s w) = 0 at k; rw [k] at f; norm_num at f
          · exact k
          · exact k
        rw [f,g] at e
        rw [f]
        linear_combination -rungValue (s (s w)) * e
  have f1 := s1 (fullValue h)
  have f2 := s1 fun w => fullValue h (s w)
  have m1 := s1 fun w => met w * (1 - flat w)
  have g1 := s1 fun w => fullValue h (s w) * flat w
  have k1 := s1 fun w => flat w * rungValue (s w)
  change (∑ w, (fullValue h (s w) * flat w + fullValue h (s (s w)) * (rungValue (s w) * flat w) +
    met (s w) * (1 - flat (s w)))) ≤ ∑ w, flat w * rungValue (s w) at a
  change (∑ w, fullValue h (s (s w))) ≤ ∑ w, (fullValue h (s (s w)) * flat (s w) +
    fullValue h (s (s w)) * (rungValue (s w) * flat w)) at b
  simp only [sum_add_distrib] at a b c d
  rw [r1,rungs_total h] at c
  linarith only [a,b,c,d,f1,f2,m1,g1,k1]

theorem flat_sole (h : G.IsSRGWith 99 14 1 2) :
    4 * (∑ w : Walk G, met w) - 2 * (∑ w, doubled h w) + (∑ w : Walk G, met w * flat w) -
      3 * (∑ w, linkValue h w) - (∑ w, gapValue h w) + (∑ w, soleGap h w) ≤
        ∑ w : Walk G, flat w := by
  let s := Walk.step h
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have a := sum_le_sum (s := univ) fun w _ => sole_bound h w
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
  have z1 := s1 (soleGap h)
  simp only [sum_add_distrib,sum_sub_distrib] at a
  linarith only [a,l0,m1,m2,m3,l1,l2,f1,f2,g1,g2,o1,o2,o3,o4,z1]

theorem flat_wide (h : G.IsSRGWith 99 14 1 2) :
    (∑ w, soleGap h w) + 2 * (∑ w, wideGap h w) + 3 * (∑ w : Walk G, met w * flat w) -
      (∑ w, linkValue h w) + (∑ w, gapValue h w) ≤ ∑ w : Walk G, flat w := by
  classical
  let s := Walk.step h
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have deep (w : Walk G) : met (s (s w)) * flat (s (s w)) + met (s w) * flat (s w) +
      met (s (s (s w))) * flat (s (s (s w))) - met (s w) * met (s (s (s w))) +
        lone h w * lone h (s (s (s (s w)))) * (1 - met (s (s w))) ≤
          flat (s w) * flat (s (s w)) * flat (s (s (s w))) := by
    unfold lone met doubled flat
    exact deep_cases (meets_next h) (meets_next h) (meets_next h) (meets_next h)
      (flat_back h) (flat_step h) (flat_after h) (flat_before h) (flat_step h) (flat_back h)
      (flat_step h) (flat_back h) (flat_after h) (fun a => a.1) fun a => a.1
  have cov {F : ℚ} (w : Walk G) : (rungValue w + flat w) * (flat (s w) * F) = flat (s w) * F := by
    have e := cover_next h w
    change rungValue (s w) + flat (s w) = _ at e
    rcases cover_value h (s w) with ⟨_,⟨_,k⟩|⟨k,l⟩⟩|⟨_,_,k⟩
    · change flat (s w) = 0 at k; rw [k]; ring
    · change rungValue (s w) = 0 at k
      change flat (s w) = 1 at l
      rw [k,l] at e
      rw [← e]; ring
    · change flat (s w) = 0 at k; rw [k]; ring
  have cov' (w : Walk G) : flat w * (rungValue (s w) + flat (s w)) = flat w := by
    have e := cover_next h w
    change rungValue (s w) + flat (s w) = _ at e
    rw [e]
    rcases cover_value h w with ⟨_,⟨_,k⟩|⟨k,l⟩⟩|⟨_,_,k⟩
    · rw [k]; ring
    · rw [k,l]; ring
    · rw [k]; ring
  have p1 (w : Walk G) : flat (s w) = flat (s w) * rungValue (s (s w)) +
      flat (s w) * flat (s (s w)) := by
    have e := cov' (s w)
    linarith only [e]
  have p2 (w : Walk G) : flat (s w) * rungValue (s (s w)) = soleGap h w + wideGap h w := by
    have e := cov (F := rungValue (s (s w))) w
    change _ = rungValue w * flat (s w) * rungValue (s (s w)) +
      flat w * flat (s w) * rungValue (s (s w))
    linarith only [e]
  have p3 (w : Walk G) : flat w * flat (s w) = wideGap h w + deepGap h w := by
    have e := cov' (s w)
    change _ = flat w * flat (s w) * rungValue (s (s w)) + flat w * flat (s w) * flat (s (s w))
    linear_combination -flat w * e
  have a := sum_congr (s₁ := (univ : Finset (Walk G))) rfl fun w _ => p1 w
  have b := sum_congr (s₁ := (univ : Finset (Walk G))) rfl fun w _ => p2 w
  have c := sum_congr (s₁ := (univ : Finset (Walk G))) rfl fun w _ => p3 w
  have d := sum_le_sum (s := univ) fun w _ => deep w
  have f1 := s1 flat
  have f2 := s1 fun w => flat w * flat (s w)
  have q1 := s1 (deepGap h)
  have y1 := s1 fun w => met w * flat w
  have y2 := s1 fun w => met (s w) * flat (s w)
  have y3 := s1 fun w => met (s (s w)) * flat (s (s w))
  have l1 := s1 (linkValue h)
  have o : (∑ w, gapValue h w) =
      ∑ w, lone h w * lone h (s (s (s (s w)))) * (1 - met (s (s w))) := rfl
  have l : (∑ w, linkValue h (s w)) = ∑ w, met (s w) * met (s (s (s w))) := rfl
  have q : (∑ w, deepGap h (s w)) = ∑ w, flat (s w) * flat (s (s w)) * flat (s (s (s w))) := rfl
  simp only [sum_add_distrib,sum_sub_distrib] at a b c d
  linarith only [a,b,c,d,f1,f2,q1,y1,y2,y3,l1,o,l,q]

theorem gap_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 723 := by
  have t := full_rank_test h (thin_sharp h) (joint_corner h) (hub_edge_square h) (f := 4) (g := 2)
    (l := 161) (p := -13) (t := 26/25) (by norm_num) (by norm_num) (by norm_num) 81
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (724 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  obtain ⟨g,m,d,u⟩ := gap_signs h
  have split (F : Walk G → ℚ) : (∑ w, F w * (1 - flat w)) = (∑ w, F w) - ∑ w, F w * flat w := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have z : 0 ≤ ∑ w, soleGap (G := G) h w := sum_nonneg fun w _ => by
    unfold soleGap rungValue flat
    split <;> split <;> split <;> norm_num
  have o := run_total h
  rw [split met,split (doubled h)] at o
  linarith only [t,k,p,g,m,d,u,z,o,moment_capped h,corner_met h,link_total h,(fork_total h).1,
    (fork_total h).2.1,(fork_total h).2.2,flat_sole h,flat_wide h,own_flats h,(skew_gaps h).1,
    (skew_gaps h).2,flat_total h,double_nonneg (G := G)]

theorem gap_bounds (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    289 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 723 ∧
      58 ≤ Module.finrank ℚ (primitive c) ∧ Module.finrank ℚ (primitive c) ≤ 492 := by
  have t := gap_ceiling h
  have u := square_lower_nine h
  have e := primitive_exact h c
  omega

theorem period_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (periodSpace G) ≤ 434 := by
  have t := gap_ceiling h
  have k := edge_nine h
  have r := period_rank h
  omega

end Conway99.Correspondence
