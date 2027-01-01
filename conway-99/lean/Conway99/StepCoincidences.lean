module

public import Conway99.CornerCounts
public import Conway99.EdgeMoments
public import Conway99.WedgeRelations

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Petersen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b g : G.Dart} {x i k j l u v : V}

lemma steps_read (h : G.IsSRGWith 99 14 1 2) (q : circuit G a.fst i b.fst k)
    (n : ¬ G.Adj a.fst b.snd) (p1 : a.snd ≠ i) (p2 : a.snd ≠ k) :
    twoSteps G a b = (if G.Adj (corner G a.fst i a.snd) b.snd then 1 else 0) +
      if G.Adj (corner G a.fst k a.snd) b.snd then 1 else 0 := by
  let c (y : V) : ℚ := if G.Adj (corner G a.fst y a.snd) b.snd then 1 else 0
  have ne : a ≠ b := fun e => q.1 (congrArg (fun d : G.Dart => d.fst) e)
  have far : ¬ G.Adj a.snd b.fst := by
    intro e
    have t : a.snd ∈ Diagonal.common G a.fst b.fst := Diagonal.mem_common.mpr ⟨a.adj,e.symm⟩
    rw [q.parents h,mem_insert,mem_singleton] at t
    exact t.elim p1 p2
  have s (d : G.Dart) (t : d ∈ (parallel G).neighborFinset a) : (parallel G).adjMatrix ℚ d b =
      (if d.fst = i then c i else 0) + if d.fst = k then c k else 0 := by
    have w := square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp t)
    have r : corner G a.fst d.fst a.snd = d.snd := corner_unique h w.rev
    have ad := w.2.2.2.2.2.symm
    have val (f : G.Adj b.fst d.fst) : (parallel G).adjMatrix ℚ d b = c d.fst := by
      rw [_root_.SimpleGraph.adjMatrix_apply]
      simp only [c,r]
      refine if_congr ⟨fun e => (square_iff.mp e).2.2.2.1,fun e => ?_⟩ rfl rfl
      exact square_iff.mpr ⟨fun z => n (z ▸ ad),fun z => far (z ▸ w.2.2.2.1),d.adj,e,b.adj.symm,f⟩
    by_cases e : d.fst = i
    · have f : d.fst ≠ k := fun z => q.2.1 (e.symm.trans z)
      rw [ite_eq_left e,ite_eq_right f,add_zero,val (e ▸ q.2.2.2.1.symm),e]
    by_cases f : d.fst = k
    · rw [ite_eq_right e,ite_eq_left f,zero_add,val (f ▸ q.2.2.2.2.1),f]
    rw [ite_eq_right e,ite_eq_right f,_root_.SimpleGraph.adjMatrix_apply,ite_eq_right,add_zero]
    intro z
    have t : d.fst ∈ Diagonal.common G a.fst b.fst :=
      Diagonal.mem_common.mpr ⟨ad,(square_iff.mp z).2.2.2.2.2⟩
    rw [q.parents h,mem_insert,mem_singleton] at t
    exact t.elim e f
  have o (y : V) (ay : G.Adj a.fst y) (ny : a.snd ≠ y) :
      ∑ d ∈ (parallel G).neighborFinset a, (if d.fst = y then c y else 0) = c y := by
    rw [parallel_sum h (tip_left h a) (tip_right h a) fun z => if z = y then c y else 0,sum_ite_eq']
    by_cases t : y ∈ exterior G a.fst a.snd (tip h a)
    · rw [ite_eq_left t]
    rw [ite_eq_right t]
    have e : y = tip h a := by
      by_contra f
      exact t (mem_erase.mpr ⟨f,mem_erase.mpr ⟨ny.symm,by simpa using ay⟩⟩)
    have f : ¬ isOpen G a.fst y a.snd := fun z => z.2.2.2 (e ▸ (tip_right h a).symm)
    simp only [c,corner_closed h f,n,ite_false]
  rw [two_off ne,sum_congr rfl s,sum_add_distrib,o i q.2.2.1 p1,o k q.2.2.2.2.2.symm p2]

lemma twice_read (h : G.IsSRGWith 99 14 1 2) (q : circuit G a.fst i g.fst k)
    (r : circuit G a.fst j g.snd l) (o : isOutside i k j l a.snd) :
    twice a g = readings G a.fst i k j l a.snd := by
  have e1 := corner_unique h q
  have e2 := corner_unique h r
  rw [twice,steps_read h q (r.missing h) o.1 o.2.1,
    steps_read h (b := g.symm) r (q.missing h) o.2.2.1 o.2.2.2]
  simp only [readings,meet,e1,e2]
  push_cast
  simp only [_root_.SimpleGraph.adj_comm G g.fst,_root_.SimpleGraph.adj_comm G g.snd]
  change _ + ((if G.Adj _ g.fst then _ else _) + if G.Adj _ g.fst then _ else _) = _
  ring

lemma steps_nat (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) : ∃ n : ℕ, twoSteps G a b = n := by
  by_cases e : a = b
  · exact ⟨0,by rw [← e,two_diagonal h]; norm_num⟩
  refine ⟨∑ d ∈ (parallel G).neighborFinset a, if (parallel G).Adj d b then 1 else 0,?_⟩
  rw [two_off e]
  push_cast
  exact sum_congr rfl fun d _ => by rw [_root_.SimpleGraph.adjMatrix_apply]

lemma low_product (h : G.IsSRGWith 99 14 1 2) (e : twice a b ≤ 1) :
    twice a b * (twice a b - 1) = 0 := by
  obtain ⟨m,p⟩ := steps_nat h a b
  obtain ⟨n,q⟩ := steps_nat h a b.symm
  rw [twice,p,q] at e ⊢
  have t : m + n ≤ 1 := by exact_mod_cast e
  have u : m + n = 0 ∨ m + n = 1 := by omega
  rcases u with u|u
  · have : ((m : ℚ) + n) = 0 := by exact_mod_cast u
    rw [this]; norm_num
  · have : ((m : ℚ) + n) = 1 := by exact_mod_cast u
    rw [this]; norm_num

lemma near_twice_low (h : G.IsSRGWith 99 14 1 2) (e : G.Adj a.fst b.fst) : twice a b ≤ 1 := by
  rw [twice,near_reverse h e,add_zero]
  exact near_bound h e

lemma start_twice_low (h : G.IsSRGWith 99 14 1 2) (e : a.fst = b.fst) : twice a b ≤ 1 := by
  have t : twoSteps G a b.symm = 0 := by
    by_contra n
    rw [two_comm] at n
    exact path_cross h n e.symm
  rw [twice,two_same_start h e,t]
  norm_num

lemma product_far (h : G.IsSRGWith 99 14 1 2) (n : twice a g * (twice a g - 1) ≠ 0) :
    (a.fst ≠ g.fst ∧ ¬ G.Adj a.fst g.fst) ∧ (a.fst ≠ g.snd ∧ ¬ G.Adj a.fst g.snd) ∧
      ¬ G.Adj a.snd g.fst ∧ ¬ G.Adj a.snd g.snd := by
  have f (e : twice a g ≤ 1) : False := n (low_product h e)
  refine ⟨⟨fun e => f (start_twice_low h e),fun e => f (near_twice_low h e)⟩,
    ⟨fun e => f ?_,fun e => f ?_⟩,fun e => f ?_,fun e => f ?_⟩
  · rw [← twice_flip]; exact start_twice_low h e
  · rw [← twice_flip]; exact near_twice_low h e
  · rw [← twice_reverse,twice_flip]; exact near_twice_low h (a := a.symm) e
  · rw [← twice_reverse]; exact near_twice_low h (a := a.symm) (b := g.symm) e

lemma far_circuit (h : G.IsSRGWith 99 14 1 2) (n : x ≠ u) (m : ¬ G.Adj x u) :
    ∃ i k, circuit G x i u k := by
  have t := Diagonal.two h (Diagonal.mem_across.mpr ⟨n,m⟩)
  obtain ⟨i,k,d,e⟩ := card_eq_two.mp t
  have p := Diagonal.mem_common.mp (e ▸ mem_insert_self i {k})
  have q := Diagonal.mem_common.mp (e ▸ mem_insert_of_mem (mem_singleton_self k))
  exact ⟨i,k,n,d,p.1,p.2.symm,q.2,q.1.symm⟩

lemma label_sum (h : G.IsSRGWith 99 14 1 2) (q : circuit G x i u k) (F : V → V → ℤ) :
    ∑ i', ∑ k', (if circuit G x i' u k' then F i' k' else 0) = F i k + F k i := by
  have t (i' k' : V) : circuit G x i' u k' ↔ (i' = i ∧ k' = k) ∨ i' = k ∧ k' = i := by
    constructor
    · intro r
      have m : i' ∈ Diagonal.common G x u := Diagonal.mem_common.mpr ⟨r.2.2.1,r.2.2.2.1.symm⟩
      have n : k' ∈ Diagonal.common G x u := Diagonal.mem_common.mpr ⟨r.2.2.2.2.2.symm,r.2.2.2.2.1⟩
      rw [q.parents h,mem_insert,mem_singleton] at m n
      have := r.2.1
      rcases m with m|m <;> rcases n with n|n
      · exact (this (m.trans n.symm)).elim
      · exact .inl ⟨m,n⟩
      · exact .inr ⟨m,n⟩
      · exact (this (m.trans n.symm)).elim
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact q
    exact q.rev
  have ik := q.2.1
  have s (i' k' : V) : (if circuit G x i' u k' then F i' k' else 0) =
      (if i' = i then (if k' = k then F i k else 0) else 0) +
        if i' = k then (if k' = i then F k i else 0) else 0 := by
    simp only [t]
    by_cases a : i' = i
    · subst a
      by_cases b : k' = k
      · subst b; simp [ik]
      simp [b,ik]
    by_cases c : i' = k
    · subst c
      by_cases b : k' = i
      · subst b; simp [ik.symm]
      simp [b,ik.symm]
    simp [a,c]
  simp only [s,sum_add_distrib]
  simp

noncomputable def tupleLoad (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l b : V) : ℤ :=
  if isOutside i k j l b then meet G x i k j l *
    (9 * (readings G x i k j l b * (readings G x i k j l b - 1))) else 0

lemma tuple_nonneg (x i k j l b : V) : 0 ≤ tupleLoad G x i k j l b := by
  unfold tupleLoad
  split_ifs
  · refine mul_nonneg (meet_nonneg _ _ _ _ _) (mul_nonneg (by norm_num) ?_)
    generalize readings G x i k j l b = r
    rcases le_or_gt r 0 with c|c
    · exact mul_nonneg_of_nonpos_of_nonpos c (by omega)
    exact mul_nonneg (by omega) (by omega)
  exact le_rfl

lemma tuple_value (h : G.IsSRGWith 99 14 1 2) (n : twice a g * (twice a g - 1) ≠ 0)
    (q : circuit G a.fst i g.fst k) (r : circuit G a.fst j g.snd l) :
    (tupleLoad G a.fst i k j l a.snd : ℚ) = 9 * (twice a g * (twice a g - 1)) := by
  obtain ⟨_,_,f1,f2⟩ := product_far h n
  have o : isOutside i k j l a.snd := ⟨fun e => f1 (e ▸ q.2.2.2.1),fun e => f1 (e ▸ q.2.2.2.2.1.symm),
    fun e => f2 (e ▸ r.2.2.2.1),fun e => f2 (e ▸ r.2.2.2.2.1.symm)⟩
  have m : meet G a.fst i k j l = 1 := by
    rw [meet_one,corner_unique h q,corner_unique h r]
    exact g.adj
  rw [twice_read h q r o,tupleLoad,ite_eq_left o,m]
  push_cast
  ring

lemma dart_tally (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    36 * ∑ g, twice a g * (twice a g - 1) ≤
      ((∑ i, ∑ k, ∑ j, ∑ l, tupleLoad G a.fst i k j l a.snd : ℤ) : ℚ) := by
  let T (i k j l : V) : ℤ := tupleLoad G a.fst i k j l a.snd
  let C (g : G.Dart) (i k j l : V) : Prop := circuit G a.fst i g.fst k ∧ circuit G a.fst j g.snd l
  have one (g : G.Dart) : 36 * (twice a g * (twice a g - 1)) ≤
      ((∑ i, ∑ k, ∑ j, ∑ l, if circuit G a.fst i g.fst k ∧ circuit G a.fst j g.snd l then T i k j l
        else 0 : ℤ) : ℚ) := by
    by_cases n : twice a g * (twice a g - 1) = 0
    · rw [n,mul_zero]
      exact_mod_cast sum_nonneg fun i _ => sum_nonneg fun k _ => sum_nonneg fun j _ =>
        sum_nonneg fun l _ => by
          split_ifs
          · exact tuple_nonneg _ _ _ _ _ _
          exact le_rfl
    obtain ⟨f,p,_,_⟩ := product_far h n
    obtain ⟨i,k,q⟩ := far_circuit h f.1 f.2
    obtain ⟨j,l,r⟩ := far_circuit h p.1 p.2
    have s : (∑ i, ∑ k, ∑ j, ∑ l, if circuit G a.fst i g.fst k ∧ circuit G a.fst j g.snd l then
        T i k j l else 0) = ∑ i, ∑ k, if circuit G a.fst i g.fst k then
          ∑ j, ∑ l, (if circuit G a.fst j g.snd l then T i k j l else 0) else 0 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      by_cases c : circuit G a.fst i g.fst k <;> simp [c]
    rw [s,label_sum h q fun i k => ∑ j, ∑ l, (if circuit G a.fst j g.snd l then T i k j l else 0),
      label_sum h r (T i k),label_sum h r (T k i)]
    push_cast
    simp only [T]
    rw [tuple_value h n q r,tuple_value h n q r.rev,tuple_value h n q.rev r,tuple_value h n q.rev r.rev]
    apply le_of_eq
    ring
  rw [mul_sum]
  refine (sum_le_sum fun g _ => one g).trans ?_
  rw [← Int.cast_sum]
  norm_cast
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  by_cases e : ∃ g : G.Dart, circuit G a.fst i g.fst k ∧ circuit G a.fst j g.snd l
  · obtain ⟨g,q,r⟩ := e
    rw [sum_eq_single g,ite_eq_left ⟨q,r⟩]
    · intro d _ n
      rw [ite_eq_right]
      rintro ⟨s,t⟩
      refine n (_root_.SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_))
      · exact (corner_unique h s).symm.trans (corner_unique h q)
      · exact (corner_unique h t).symm.trans (corner_unique h r)
    · exact fun t => (t (mem_univ _)).elim
  rw [sum_eq_zero fun g _ => ite_eq_right fun t => e ⟨g,t⟩]
  exact tuple_nonneg _ _ _ _ _ _

theorem coincidence_total (h : G.IsSRGWith 99 14 1 2) :
    36 * ∑ a : G.Dart, ∑ g, twice a g * (twice a g - 1) ≤
      22353408 + 336 * (∑ x, prismCount G x : ℤ) + 168 * (∑ x, pairCount G x : ℤ) +
        72 * (∑ x, mateShare G x : ℤ) := by
  rw [mul_sum]
  refine (sum_le_sum fun a _ => dart_tally h a).trans ?_
  rw [dart_totals G fun x b => ((∑ i, ∑ k, ∑ j, ∑ l, tupleLoad G x i k j l b : ℤ) : ℚ)]
  have t (x : V) : ∑ b ∈ G.neighborFinset x, ((∑ i, ∑ k, ∑ j, ∑ l, tupleLoad G x i k j l b : ℤ) : ℚ) ≤
      ((225792 + 336 * prismCount G x + 168 * pairCount G x + 72 * mateShare G x : ℤ) : ℚ) := by
    rw [← Int.cast_sum]
    norm_cast
    refine le_trans ?_ (vertex_tally h x)
    refine (sum_le_univ_sum_of_nonneg fun b => sum_nonneg fun i _ => sum_nonneg fun k _ =>
      sum_nonneg fun j _ => sum_nonneg fun l _ => tuple_nonneg x i k j l b).trans (le_of_eq ?_)
    unfold sumFive
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    rfl
  refine (sum_le_sum fun x _ => t x).trans (le_of_eq ?_)
  rw [← Int.cast_sum]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

lemma label_corner (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x j) (i k : V) : j ≠ corner G x i k :=
  fun t => corner_far h (x := x) (i := i) (k := k) (t ▸ e)

lemma prism_total (h : G.IsSRGWith 99 14 1 2) :
    ((∑ x, prismCount G x : ℤ) : ℚ) ≤ returnMass G / 2 := by
  let S : Finset (V × V × V × V) := univ.filter fun s =>
    G.Adj s.2.2.1 s.2.2.2 ∧ meet G s.1 s.2.1 s.2.2.1 s.2.1 s.2.2.2 = 1
  have e : ∑ x, prismCount G x = #S := by
    rw [card_filter]
    push_cast
    simp only [Fintype.sum_prod_type,prismCount]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    rcases meet_cases (G := G) x i k i l with m|m <;> by_cases a : G.Adj k l <;> simp [m,a]
  rw [e,← rung_total h]
  have t : (∑ c : G.Dart, (#(rungPairs h c) : ℚ)) = (#(univ.sigma fun c => rungPairs h c) : ℕ) := by
    rw [card_sigma]; push_cast; rfl
  rw [t]
  norm_cast
  refine card_le_card_of_surjOn (fun s => (s.1.fst,s.1.snd,s.2.1.fst,s.2.1.snd)) ?_
  rintro ⟨x,i,k,l⟩ m
  obtain ⟨kl,e⟩ := (mem_filter.mp (mem_coe.mp m)).2
  obtain ⟨o,q⟩ := meet_open h e
  have u := open_circuit h o
  have v := open_circuit h q
  have w := meet_one.mp e
  refine ⟨⟨⟨(x,i),o.1⟩,⟨(k,l),kl⟩,⟨(corner G x i k,corner G x i l),w⟩⟩,?_,rfl⟩
  refine mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _,mem_rungs.mpr ⟨square_iff.mpr
    ⟨label_corner h o.2.1 i l,label_corner h q.2.1 i k,kl,v.2.2.2.2.1.symm,w.symm,u.2.2.2.2.1⟩,
      mate_eq h kl o.2.1.symm q.2.1.symm,mate_eq h w u.2.2.2.1.symm v.2.2.2.1.symm⟩⟩)

lemma pair_total (h : G.IsSRGWith 99 14 1 2) :
    ((∑ x, pairCount G x : ℤ) : ℚ) ≤ bendMass h / 4 := by
  let S : Finset (V × V × V × V × V) := univ.filter fun s =>
    (G.Adj s.2.1 s.2.2.2.1 ∧ G.Adj s.2.2.1 s.2.2.2.2) ∧
      meet G s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = 1
  have e : ∑ x, pairCount G x = #S := by
    rw [card_filter]
    push_cast
    simp only [Fintype.sum_prod_type,pairCount,endCount]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rcases meet_cases (G := G) x i k j l with m|m <;> by_cases a : G.Adj i j ∧ G.Adj k l <;> simp [m,a]
  have r := relation_total h
  simp only [relationLoad,sum_add_distrib] at r
  rw [rung_total h] at r
  have t : (∑ c : G.Dart, (#(wedgePairs h c) : ℚ)) = (#(univ.sigma fun c => wedgePairs h c) : ℕ) := by
    rw [card_sigma]; push_cast; rfl
  rw [e,show bendMass h / 4 = ∑ c : G.Dart, (#(wedgePairs h c) : ℚ) by linarith,t]
  norm_cast
  refine card_le_card_of_surjOn (fun s => (tip h s.2.1,s.2.1.fst,s.1.fst,s.2.1.snd,s.1.snd)) ?_
  rintro ⟨x,i,k,j,l⟩ m
  obtain ⟨⟨ij,kl⟩,e⟩ := (mem_filter.mp (mem_coe.mp m)).2
  dsimp only at ij kl e
  obtain ⟨o,q⟩ := meet_open h e
  have u := open_circuit h o
  have v := open_circuit h q
  have w := meet_one.mp e
  have t1 : tip h ⟨(i,j),ij⟩ = x := mate_eq h ij o.1.symm q.1.symm
  have t2 : tip h ⟨(k,l),kl⟩ = x := mate_eq h kl o.2.1.symm q.2.1.symm
  refine ⟨⟨⟨(k,l),kl⟩,⟨(i,j),ij⟩,⟨(corner G x i k,corner G x j l),w⟩⟩,?_,Prod.ext t1 rfl⟩
  refine mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _,mem_wedges.mpr ⟨square_iff.mpr
    ⟨label_corner h o.1 j l,label_corner h q.1 i k,ij,v.2.2.2.1,w.symm,u.2.2.2.1.symm⟩,square_iff.mpr
    ⟨label_corner h o.2.1 j l,label_corner h q.2.1 i k,kl,v.2.2.2.2.1.symm,w.symm,u.2.2.2.2.1⟩,
      t1.trans t2.symm,fun t => o.2.2.1 (congrArg (fun d : G.Dart => d.fst) t)⟩⟩)

lemma mate_share_total (h : G.IsSRGWith 99 14 1 2) :
    ((∑ x, mateShare G x : ℤ) : ℚ) ≤ bendMass h / 4 := by
  let S : Finset (V × V × V × V × V) := univ.filter fun s => (G.Adj s.2.1 s.2.2.2.2 ∧
    s.2.2.2.2 ≠ s.2.1 ∧ s.2.2.2.2 ≠ s.2.2.1 ∧ s.2.2.2.2 ≠ s.2.2.2.1) ∧
      meet G s.1 s.2.1 s.2.2.1 s.2.1 s.2.2.2.1 = 1 ∧ meet G s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = 1 ∧
        meet G s.1 s.2.1 s.2.2.2.1 s.2.2.1 s.2.2.2.2 = 1
  have e : ∑ x, mateShare G x = #S := by
    rw [card_filter]
    push_cast
    simp only [Fintype.sum_prod_type,mateShare]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => sum_congr rfl fun b _ => ?_
    unfold shareLoad
    rcases meet_cases (G := G) x i k i l with m|m <;> rcases meet_cases (G := G) x i k l b with n|n <;>
      rcases meet_cases (G := G) x i l k b with p|p <;> by_cases a : G.Adj i b <;>
        by_cases c : b ≠ i ∧ b ≠ k ∧ b ≠ l <;> simp [m,n,p,a,c]
  have r := relation_total h
  simp only [relationLoad,sum_add_distrib] at r
  rw [rung_total h] at r
  have t : (∑ c : G.Dart, (#(wedgePairs h c) : ℚ)) = (#(univ.sigma fun c => wedgePairs h c) : ℕ) := by
    rw [card_sigma]; push_cast; rfl
  rw [e,show bendMass h / 4 = ∑ c : G.Dart, (#(wedgePairs h c) : ℚ) by linarith,t]
  norm_cast
  refine card_le_card_of_surjOn (fun s => (s.1.fst,tip h s.2.1,s.2.2.fst,
    corner G (tip h s.2.1) s.1.fst s.2.1.snd,s.1.snd)) ?_
  rintro ⟨x,i,k,l,b⟩ m
  obtain ⟨⟨ib,bi,bk,bl⟩,e1,e2,e3⟩ := (mem_filter.mp (mem_coe.mp m)).2
  dsimp only at ib bi bk bl e1 e2 e3
  obtain ⟨o,q⟩ := meet_open h e1
  obtain ⟨_,w⟩ := meet_open h e3
  have u := open_circuit h o
  have v := open_circuit h q
  have r := open_circuit h w
  have up := meet_one.mp e1
  have pr := meet_one.mp e3
  have t1 : tip h ⟨(corner G x i k,corner G x i l),up⟩ = i :=
    mate_eq h up u.2.2.2.1.symm v.2.2.2.1.symm
  have t2 : tip h ⟨(x,b),w.2.1⟩ = i := mate_eq h w.2.1 o.1 ib.symm
  have cl : corner G i x (corner G x i l) = l :=
    corner_unique h ⟨q.2.2.1,v.1,o.1.symm,q.2.1,v.2.2.2.2.1.symm,v.2.2.2.1.symm⟩
  have ur : corner G x i k ≠ corner G x k b := fun t => by
    have z := (corner_touch h o w.2.1).mp (t ▸ r.2.2.2.2.1.symm)
    exact z.elim bi bk
  refine ⟨⟨⟨(x,b),w.2.1⟩,⟨(corner G x i k,corner G x i l),up⟩,⟨(k,corner G x k b),r.2.2.2.1⟩⟩,?_,?_⟩
  · refine mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _,mem_wedges.mpr ⟨square_iff.mpr
      ⟨ur,(label_corner h o.2.1 i l).symm,up,pr,r.2.2.2.1.symm,u.2.2.2.2.1.symm⟩,square_iff.mpr
      ⟨r.1,bk,w.2.1,r.2.2.2.2.1.symm,r.2.2.2.1.symm,o.2.1.symm⟩,t1.trans t2.symm,
        fun t => u.1 (congrArg (fun d : G.Dart => d.fst) t).symm⟩⟩)
  · change (x,tip h ⟨(corner G x i k,corner G x i l),up⟩,k,
      corner G (tip h ⟨(corner G x i k,corner G x i l),up⟩) x (corner G x i l),b) = _
    rw [t1,cl]

theorem coincidence_energy (h : G.IsSRGWith 99 14 1 2) :
    dartPair (twice (G := G)) twice ≤ 712 * 1386 + 14/3 * returnMass G + 5/3 * bendMass h := by
  have t := coincidence_total h
  have p := prism_total h
  have q := pair_total h
  have r := mate_share_total h
  have s (a : G.Dart) : ∑ g, twice a g = 264 := by
    have r := twice_dots a (fun _ => 1) fun _ => rfl
    simp only [mul_one,steps_sum h] at r
    rw [r]; norm_num
  have e : dartPair (twice (G := G)) twice = ∑ a : G.Dart, ∑ g, twice a g * (twice a g - 1) +
      ∑ a : G.Dart, ∑ g, twice a g := by
    unfold dartPair
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun g _ => by ring
  simp only [s,sum_const,card_univ,dart_count h,nsmul_eq_mul] at e
  rw [e]
  push_cast at *
  linarith

theorem coincidence_fold (h : G.IsSRGWith 99 14 1 2) :
    foldTrace (flipSum G) ((parallel G).adjMatrix ℚ * ((parallel G).adjMatrix ℚ *
      ((parallel G).adjMatrix ℚ * (parallel G).adjMatrix ℚ))) ≤
        693000 + 7/3 * returnMass G + 5/6 * bendMass h := by
  have t := coincidence_energy h
  let P := (parallel G).adjMatrix ℚ
  have e : dartPair (twice (G := G)) twice = dartPair (twoSteps G * flipSum G) (twoSteps G * flipSum G) := by
    simp only [dartPair,twice_matrix]
  have s : twoSteps G * twoSteps G = P * (P * (P * P)) - (24 : ℚ) • (P * P) + (144 : ℚ) • 1 := by
    simp only [twoSteps,P,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [e,pair_fold _ _ (by rw [steps_transpose,steps_flip]),steps_transpose,s,fold_add,fold_sub,
    fold_smul,fold_smul,fold_square h,fold_one h] at t
  change foldTrace (flipSum G) (P * (P * (P * P))) ≤ _
  linarith

end Conway99.Correspondence
