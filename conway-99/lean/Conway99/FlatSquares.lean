module

public import Conway99.PrismRuns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q e f s t a b w : V}

local notation "A" => G.adjMatrix ℚ

lemma direction_turn (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    Diagonal.directions G u v = Diagonal.directions G x y := by
  obtain ⟨a,xa,ua⟩ := Diagonal.triangle h w.2.2.1
  obtain ⟨b,ub,yb⟩ := Diagonal.triangle h w.2.2.2.1
  obtain ⟨c,yc,vc⟩ := Diagonal.triangle h w.2.2.2.2.1
  obtain ⟨d,vd,xd⟩ := Diagonal.triangle h w.2.2.2.2.2
  have m := directions_walk h w
  have n := directions_walk h w.rot
  rw [prism_walk h w ub yb xd vd,prism_walk h w.rev vc yc xa ua] at m
  rw [prism_walk h w.rot yc vc ua xa,prism_walk h w.rot.rev xd vd ub yb] at n
  have o : (Diagonal.directions G u v : ℚ) = Diagonal.directions G x y := by
    rw [m,n,adj_flip_rat b d]
    ring
  exact_mod_cast o

def flat (w : Walk G) : ℚ :=
  if Diagonal.directions G w.1.1 w.1.2.2.1 = 0 then 1 else 0

lemma flat_step (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.meets) :
    Diagonal.directions G (Walk.step h w).1.1 (Walk.step h w).1.2.2.1 = 0 := by
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
  rw [Walk.step_of h (c.walk h) (c.side h) c.ru.symm]
  change Diagonal.directions G v r = 0
  rw [Diagonal.direction_symm]
  exact (c.rev h).no_direction h

lemma flat_back (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : (Walk.step h w).meets) :
    Diagonal.directions G w.1.1 w.1.2.2.1 = 0 := by
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  obtain ⟨r,k,l,a,b⟩ := Walk.turn_form h (Walk.of q)
  change circuit G v y r k at l
  change G.Adj u r at a
  have e : Walk.step h (Walk.of q) = Walk.of l := b
  rw [e] at m
  obtain ⟨t,g',k',c⟩ := m
  change Coincidence G t y r g' k' v k at c
  have i : t = u := Diagonal.unique h l.2.2.2.1 c.ru.symm c.ry.symm q.2.2.2.1.symm a.symm
  subst i
  change Diagonal.directions G x y = 0
  rw [← direction_turn h q]
  exact c.no_direction h

lemma linked_form (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (m : (Walk.step h (Walk.step h (Walk.of (c.walk h)))).meets) :
    ∃ p q, ∃ d : Coincidence G y r u v q k p,
      Walk.step h (Walk.step h (Walk.of (c.walk h))) = Walk.of (d.walk h) := by
  obtain ⟨p,l,e⟩ := step_two h c
  rw [e] at m ⊢
  obtain ⟨a,b,q,d⟩ := m
  change Coincidence G a r u b q k p at d
  exact ⟨p,q,c.link h d,rfl⟩

lemma flat_form (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) (xe : G.Adj x e)
    (ue : G.Adj u e) (vq : G.Adj v q) (yq : G.Adj y q) (n : ¬ G.Adj e q) :
    Diagonal.directions G x y = 0 := by
  have w := c.walk h
  have a : prismWalk G x u y v = 0 := meets_prism h (meets_of h c)
  have b : prismWalk G x v y u = 0 := by
    rw [prism_walk h w.rev vq yq xe ue]
    simp [n]
  have d := directions_walk h w
  rw [a,b,add_zero] at d
  exact_mod_cast d

lemma flat_pair (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.meets)
    (n : (Walk.step h (Walk.step h w)).meets) : Diagonal.directions G w.1.1 w.1.2.2.1 = 0 ∨
      Diagonal.directions G (Walk.step h (Walk.step h w)).1.1
        (Walk.step h (Walk.step h w)).1.2.2.1 = 0 := by
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
  obtain ⟨p,q,d,i⟩ := linked_form h c n
  rw [i]
  change Diagonal.directions G x y = 0 ∨ Diagonal.directions G k u = 0
  obtain ⟨e,xe,ue⟩ := Diagonal.triangle h c.xu
  obtain ⟨f,pf,uf⟩ := Diagonal.triangle h d.vy
  by_cases o : G.Adj e q
  · refine Or.inr (flat_form h d c.gk.symm c.rg pf uf fun s => ?_)
    exact c.prism_pair h d xe ue o pf uf s.symm
  · exact Or.inl (flat_form h c xe ue d.gk d.rk o)

lemma flat_triple (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.meets)
    (n : (Walk.step h (Walk.step h w)).meets)
    (o : (Walk.step h (Walk.step h (Walk.step h (Walk.step h w)))).meets) :
    Diagonal.directions G w.1.1 w.1.2.2.1 = 0 := by
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
  obtain ⟨p,q,d,i⟩ := linked_form h c n
  rw [i] at o
  obtain ⟨t,s,l,-⟩ := linked_form h d o
  obtain ⟨e,xe,ue⟩ := Diagonal.triangle h c.xu
  exact flat_form h c xe ue d.gk d.rk fun i => c.prism_triple h d l xe ue i

section Cases

variable {m0 m1 m2 m3 m4 f0 f2 : Prop} [Decidable m0] [Decidable m1] [Decidable m2] [Decidable m3]
  [Decidable m4] [Decidable f0] [Decidable f2]

lemma flat_cases (n0 : m0 → ¬ m1) (n1 : m1 → ¬ m2) (n2 : m2 → ¬ m3) (n3 : m3 → ¬ m4)
    (a : m1 → f2) (b : m3 → f2) (c : m0 → m2 → f0 ∨ f2) (d : m0 → m2 → m4 → f0) :
    (if m1 then (1 : ℚ) else 0) + (if m3 then 1 else 0) -
      (if m1 then 1 else 0) * (if m3 then 1 else 0) +
      (if m2 then 1 else 0) * (if m4 then 1 else 0) * (if f2 then 1 else 0) +
      (if m0 then 1 else 0) * (if m2 then 1 else 0) * (1 - (if f0 then 1 else 0)) ≤
        if f2 then 1 else 0 := by
  by_cases h1 : m1
  · have h2 := n1 h1
    have g := a h1
    simp only [h1,h2,g,↓reduceIte]
    split <;> norm_num
  by_cases h3 : m3
  · have h2 : ¬ m2 := fun i => n2 i h3
    have g := b h3
    simp only [h1,h2,h3,g,↓reduceIte]
    norm_num
  by_cases h2 : m2
  · by_cases h0 : m0
    · by_cases g0 : f0
      · simp only [h0,h1,h2,h3,g0,↓reduceIte]
        split <;> split <;> norm_num
      · have g2 := (c h0 h2).resolve_left g0
        have h4 : ¬ m4 := fun i => g0 (d h0 h2 i)
        simp only [h0,h1,h2,h3,h4,g0,g2,↓reduceIte]
        norm_num
    · simp only [h0,h1,h2,h3,↓reduceIte]
      split <;> split <;> norm_num
  · simp only [h1,h2,h3,↓reduceIte]
    split <;> split <;> norm_num

end Cases

def doubleCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  ∑ x, ∑ y ∈ Diagonal.across G x, if Diagonal.directions G x y = 2 then 1 else 0

lemma double_nonneg : 0 ≤ doubleCount G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma flat_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, flat w) = 16632 - 24 * ((prismPairs G).card : ℚ) + 2 * doubleCount G := by
  classical
  have a := around_walks (G := G) fun x _ y _ => if Diagonal.directions G x y = 0 then 1 else 0
  have b : (∑ w : Walk G, flat w) = aroundSum G
      (fun x _ y _ => if Diagonal.directions G x y = 0 then (1 : ℚ) else 0) := by
    rw [a]
    rfl
  rw [b,around_diagonal h fun x y => if Diagonal.directions G x y = 0 then (1 : ℚ) else 0]
  have t (x y : V) (m : y ∈ Diagonal.across G x) :
      (if Diagonal.directions G x y = 0 then (1 : ℚ) else 0) =
        1 - (Diagonal.directions G x y : ℚ) + if Diagonal.directions G x y = 2 then 1 else 0 := by
    have e := Diagonal.direction_bounds h m
    have o : Diagonal.directions G x y = 0 ∨ Diagonal.directions G x y = 1 ∨
        Diagonal.directions G x y = 2 := by omega
    rcases o with o|o|o <;> rw [o] <;> norm_num
  have c : (∑ x, ∑ y ∈ Diagonal.across G x,
      if Diagonal.directions G x y = 0 then (1 : ℚ) else 0) =
      8316 - 12 * ((prismPairs G).card : ℚ) + doubleCount G := by
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y m => t x y m]
    simp only [sum_add_distrib,sum_sub_distrib]
    have p : (∑ x, ∑ y ∈ Diagonal.across G x, (Diagonal.directions G x y : ℚ)) =
        12 * ((prismPairs G).card : ℚ) := by exact_mod_cast Diagonal.prism_count h
    rw [p]
    have n : (∑ x, ∑ _y ∈ Diagonal.across G x, (1 : ℚ)) = 8316 := by
      simp only [sum_const,Diagonal.count_across h,card_univ,h.card,nsmul_eq_mul]
      norm_num
    rw [n]
    rfl
  rw [c]
  ring

theorem met_flat (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, met w) ≤ 8316 - 12 * ((prismPairs G).card : ℚ) + doubleCount G := by
  classical
  let s := Walk.step h
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have one (w : Walk G) : met (s w) + met (s (s (s w))) - met (s w) * met (s (s (s w))) +
      met (s (s w)) * met (s (s (s (s w)))) * flat (s (s w)) +
        met w * met (s (s w)) * (1 - flat w) ≤ flat (s (s w)) := by
    unfold met flat
    exact flat_cases (meets_next h) (meets_next h) (meets_next h) (meets_next h)
      (flat_step h) (flat_back h) (flat_pair h) (flat_triple h)
  have t := sum_le_sum (s := univ) fun w _ => one w
  have a1 := s1 met
  have a2 := s1 fun w => met (s w)
  have a3 := s1 fun w => met (s (s w))
  have b1 := s1 fun w => met w * met (s (s w))
  have c1 := s1 fun w => met w * met (s (s w)) * flat w
  have c2 := s1 fun w => met (s w) * met (s (s (s w))) * flat (s w)
  have d1 := s1 flat
  have d2 := s1 fun w => flat (s w)
  have e : (∑ w, met w * met (s (s w)) * (1 - flat w)) =
      (∑ w, met w * met (s (s w))) - ∑ w, met w * met (s (s w)) * flat w := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  simp only [sum_add_distrib,sum_sub_distrib] at t
  rw [e] at t
  linarith only [t,a1,a2,a3,b1,c1,c2,d1,d2,flat_total h]

end Conway99.Correspondence
