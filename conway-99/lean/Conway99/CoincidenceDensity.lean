module

public import Conway99.CoincidenceWalks

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q s t a b e f : V}

local notation "A" => G.adjMatrix ℚ

open Walk

lemma around_walks (F : V → V → V → V → ℚ) :
    aroundSum G F = ∑ w : Walk G, F w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 := by
  have t : aroundSum G F = ∑ q : V × V × V × V,
      if circuit G q.1 q.2.1 q.2.2.1 q.2.2.2 then F q.1 q.2.1 q.2.2.1 q.2.2.2 else 0 := by
    simp only [aroundSum,Fintype.sum_prod_type]
  rw [t,← sum_filter]
  exact Finset.sum_subtype _ (by simp) fun q : V × V × V × V => F q.1 q.2.1 q.2.2.1 q.2.2.2

noncomputable def walkPrism (w : Walk G) : ℚ := prismWalk G w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2

lemma meets_prism (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.meets) : walkPrism w = 0 := by
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
  obtain ⟨e,ve,xe⟩ := Diagonal.triangle h c.xv.symm
  change prismWalk G x u y v = 0
  rw [prism_walk h (c.walk h) c.ru.symm c.ry.symm xe ve]
  by_cases l : G.Adj e r
  · have n : e ≠ y := fun i => (c.walk h).missing h (i ▸ xe)
    have i : e = k := Coincidence.pair h (c.side h) ve l.symm n
    exact ((c.end_apart h).2.2.2 (i ▸ xe)).elim
  · simp [l]

lemma prism_next (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : walkPrism w ≠ 0) :
    walkPrism (step h w) ≠ 0 := by
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  obtain ⟨r,k,l,a,b⟩ := turn_form h (of q)
  change circuit G v y r k at l
  change G.Adj u r at a
  have st : step h (of q) = of l := b
  obtain ⟨e,ve,xe⟩ := Diagonal.triangle h q.2.2.2.2.2
  change prismWalk G x u y v ≠ 0 at m
  rw [prism_walk h q a l.2.2.2.1 xe ve] at m
  have er : G.Adj e r := by
    by_contra i
    exact m (by simp [i])
  have n : e ≠ y := fun i => q.missing h (i ▸ xe)
  have i : e = k := Coincidence.pair h l ve er.symm n
  subst i
  rw [st]
  change prismWalk G v y r e ≠ 0
  rw [prism_walk h l q.2.2.2.1.symm a.symm q.2.2.2.2.2 xe.symm]
  simp [q.2.2.1]

open Classical in
noncomputable def met (w : Walk G) : ℚ := if w.meets then 1 else 0

open Classical in
noncomputable def doubled (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ := if w.double h then 1
    else 0

section Cases

variable {a0 a1 a2 a3 a4 a5 : Prop} [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
  [Decidable a4] [Decidable a5]

lemma window_cases (n0 : a0 → ¬ a1) (n1 : a1 → ¬ a2) (n2 : a2 → ¬ a3) (d : a0 → a3 → a4)
    (e : a4 → a3) : (if a0 then (1 : ℚ) else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) +
      ((if a3 then 1 else 0) - (if a4 then 1 else 0)) ≤
      1 + (if a0 then 1 else 0) * (if a2 then 1 else 0) +
        (if a1 then 1 else 0) * (if a3 then 1 else 0) := by
  split_ifs <;> first | (exfalso; tauto) | norm_num

lemma line_cases (f : a0 → a1 → a2 → ¬ a3) (f1 : a4 → ¬ a2) (f2 : a5 → ¬ a3) (b0 : a0 → ¬ a4)
    (b1 : a1 → ¬ a5) (d1 : a4 → a1) (d2 : a5 → a2) :
    (if a0 then (1 : ℚ) else 0) * (if a1 then 1 else 0) +
      (if a1 then 1 else 0) * (if a2 then 1 else 0) + (if a2 then 1 else 0) * (if a3 then 1 else
          0) ≤
      ((if a1 then 1 else 0) - (if a4 then 1 else 0)) +
        ((if a2 then 1 else 0) - (if a5 then 1 else 0)) := by
  by_cases h4 : a4
  · have h1 := d1 h4
    have h2 := f1 h4
    have h0 : ¬ a0 := fun a => b0 a h4
    have h5 : ¬ a5 := fun a => h2 (d2 a)
    simp only [h0,h1,h2,h4,h5,↓reduceIte]
    norm_num
  by_cases h5 : a5
  · have h2 := d2 h5
    have h3 := f2 h5
    have h1 : ¬ a1 := fun a => b1 a h5
    simp only [h1,h2,h3,h4,h5,↓reduceIte]
    norm_num
  simp only [h4,h5,↓reduceIte]
  by_cases h0 : a0 <;> by_cases h1 : a1 <;> by_cases h2 : a2 <;> by_cases h3 : a3 <;>
    first
      | exact (f h0 h1 h2 h3).elim
      | (simp only [h0,h1,h2,h3,↓reduceIte]; norm_num)

end Cases

lemma window_bound (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    met w + met (step h w) + met (step h (step h w)) +
      (met (step h (step h (step h w))) - doubled h (step h (step h (step h w)))) ≤
      1 - walkPrism w + met w * met (step h (step h w)) +
        met (step h w) * met (step h (step h (step h w))) := by
  classical
  let s := step h
  have pr : walkPrism w ≤ 1 := by
    obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
    exact prism_le h q
  have n0 := meets_next h (w := w)
  have n1 := meets_next h (w := s w)
  have n2 := meets_next h (w := s (s w))
  have p0 := meets_prism h (w := w)
  have p1 := meets_prism h (w := s w)
  have p2 := meets_prism h (w := s (s w))
  have p3 := meets_prism h (w := s (s (s w)))
  have c1 := prism_next h (w := w)
  have c2 := prism_next h (w := s w)
  have c3 := prism_next h (w := s (s w))
  have dd : w.meets → (s (s (s w))).meets → (s (s (s w))).double h := by
    intro a b
    refine ⟨b,?_⟩
    have t := double_period h (w := w) ⟨a,b⟩
    change (s (s (s (s (s (s w)))))).meets
    rw [show s (s (s (s (s (s w))))) = w from t]
    exact a
  change met w + met (s w) + met (s (s w)) + (met (s (s (s w))) - doubled h (s (s (s w)))) ≤
    1 - walkPrism w + met w * met (s (s w)) + met (s w) * met (s (s (s w)))
  by_cases z : walkPrism w = 0
  · rw [z]
    have t := window_cases n0 n1 n2 dd fun m => m.1
    unfold met doubled
    linarith only [t]
  · have z1 := c1 z
    have z2 := c2 z1
    have z3 := c3 z2
    have b0 : ¬ w.meets := fun m => z (p0 m)
    have b1 : ¬ (s w).meets := fun m => z1 (p1 m)
    have b2 : ¬ (s (s w)).meets := fun m => z2 (p2 m)
    have b3 : ¬ (s (s (s w))).meets := fun m => z3 (p3 m)
    have b4 : ¬ (s (s (s w))).double h := fun m => b3 m.1
    unfold met doubled
    simp only [b0,b1,b2,b3,b4,↓reduceIte]
    linarith only [pr]

lemma line_bound (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    met w * met (chainMove h w) + met (chainMove h w) * met (chainMove h (chainMove h w)) +
      met (chainMove h (chainMove h w)) * met (chainMove h (chainMove h (chainMove h w))) ≤
      (met (chainMove h w) - doubled h (chainMove h w)) +
        (met (chainMove h (chainMove h w)) - doubled h (chainMove h (chainMove h w))) := by
  classical
  let c := chainMove h
  have four := chain_four h (w := w)
  have fwd {z : Walk G} (m : z.double h) : ¬ (c z).meets := by
    intro n
    have t : (step h (step h z)).meets := (swap_meets h _).mp n
    exact meets_next h t m.2
  have bwd {z : Walk G} (n : z.meets) (m : (c z).double h) : False := by
    have a := double_swap h m
    have b : swapWalk h (c z) = step h (step h z) := swap_twice h _
    rw [b] at a
    have e := double_period h a
    have f : step h (step h (step h (step h (step h (step h z))))) = z := by
      apply (step h).injective
      apply (step h).injective
      exact e
    have i := meets_next h a.2
    rw [f] at i
    exact i n
  have f1 := fwd (z := c w)
  have f2 := fwd (z := c (c w))
  have b0 := bwd (z := w)
  have b1 := bwd (z := c w)
  change met w * met (c w) + met (c w) * met (c (c w)) + met (c (c w)) * met (c (c (c w))) ≤
    (met (c w) - doubled h (c w)) + (met (c (c w)) - doubled h (c (c w)))
  have d1 : (c w).double h → (c w).meets := fun m => m.1
  have d2 : (c (c w)).double h → (c (c w)).meets := fun m => m.1
  unfold met doubled
  exact line_cases (fun a b c => four a b c) f1 f2 (fun a b => b0 a b) (fun a b => b1 a b) d1 d2

theorem met_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, met w) ≤ 6237 - 9/2 * ((prismPairs G).card : ℚ) := by
  have s1 (F : Walk G → ℚ) : (∑ w, F (step h w)) = ∑ w, F w := Equiv.sum_comp (step h) F
  have c1 (F : Walk G → ℚ) : (∑ w, F (chainMove h w)) = ∑ w, F w := Equiv.sum_comp (chainMove h) F
  have a := sum_le_sum (s := univ) fun w _ => window_bound h w
  have b := sum_le_sum (s := univ) fun w _ => line_bound h w
  have one : (∑ _w : Walk G, (1 : ℚ)) = 16632 := by
    rw [← around_walks fun _ _ _ _ => 1,around_count h]
  have pr : (∑ w : Walk G, walkPrism w) = 12 * ((prismPairs G).card : ℚ) := by
    rw [← prism_around h,around_walks]
    rfl
  have m1 := s1 met
  have m2 := s1 fun w => met (step h w)
  have m3 := s1 fun w => met (step h (step h w))
  have t1 := s1 (doubled h)
  have t2 := s1 fun w => doubled h (step h w)
  have t3 := s1 fun w => doubled h (step h (step h w))
  have l1 := s1 fun w => met w * met (step h (step h w))
  have link (w : Walk G) : met w * met (chainMove h w) = met w * met (step h (step h w)) := by
    have t : met (chainMove h w) = met (step h (step h w)) := by
      rw [chain_apply]
      unfold met
      by_cases m : (step h (step h w)).meets
      · rw [ite_eq_left m,ite_eq_left ((swap_meets h _).mpr m)]
      · rw [ite_eq_right m,ite_eq_right fun n => m ((swap_meets h _).mp n)]
    rw [t]
  have k1 := c1 met
  have k2 := c1 fun w => met (chainMove h w)
  have u1 := c1 (doubled h)
  have u2 := c1 fun w => doubled h (chainMove h w)
  have v1 := c1 fun w => met w * met (chainMove h w)
  have v2 := c1 fun w => met (chainMove h w) * met (chainMove h (chainMove h w))
  have nonneg : 0 ≤ ∑ w, doubled (G := G) h w := sum_nonneg fun w _ => by
    unfold doubled; split <;> norm_num
  have o : (∑ w, met w * met (chainMove h w)) = ∑ w, met (G := G) w * met (step h (step h w)) :=
    sum_congr rfl fun w _ => link w
  simp only [sum_add_distrib,sum_sub_distrib] at a b
  rw [one,pr] at a
  linarith only [a,b,m1,m2,m3,t1,t2,t3,l1,k1,k2,u1,u2,v1,v2,nonneg,o]

end Conway99.Correspondence
