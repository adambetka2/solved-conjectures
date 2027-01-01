module

public import Conway99.EdgeMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b c d : G.Dart} {X : Matrix V V ℚ} {x u y v : V}

lemma kernel_square (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (q : circuit G x u y v) :
    X x u + X u y + X y v + X v x = 0 := by
  rw [← shift_square h p.1 q]
  have t : shift G X = 0 := p.2
  rw [t,Matrix.zero_apply]

lemma rung_relation (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (q : (parallel G).Adj a b) (t : G.Adj (tip h a) (tip h b)) :
    X a.fst a.snd + X b.fst b.snd = X (tip h a) (tip h b) := by
  have s (i j : V) : X i j = X j i := (Matrix.IsSymm.apply p.1.1 i j).symm
  have w := square_iff.mp q
  have i := kernel_square h p w
  have j := kernel_square h p (show circuit G (tip h a) a.fst b.fst (tip h b) from
    ⟨(tip_separate h q.symm).symm,tip_separate h q,(tip_left h a).symm,w.2.2.2.2.2.symm,
      tip_left h b,t.symm⟩)
  have k := kernel_square h p (show circuit G (tip h a) a.snd b.snd (tip h b) from
    ⟨(tip_clear h q.symm).symm,tip_clear h q,(tip_right h a).symm,w.2.2.2.1,
      tip_right h b,t.symm⟩)
  have l := edge_triangle h p a.adj (tip_left h a) (tip_right h a)
  have m := edge_triangle h p b.adj (tip_left h b) (tip_right h b)
  linarith only [i,j,k,l,m,s b.snd b.fst,s b.fst a.fst,s (tip h b) (tip h a),s (tip h a) a.fst,
    s (tip h b) b.fst,s (tip h a) a.snd,s (tip h b) b.snd,s b.snd a.snd]

lemma wedge_apart (h : G.IsSRGWith 99 14 1 2) (q : (parallel G).Adj a b)
    (r : (parallel G).Adj c b) (n : a ≠ c) :
    a.fst ≠ c.fst ∧ a.snd ≠ c.snd := by
  have k (e : a.fst = c.fst) : a = c := parallel_inj h q.symm r.symm e
  refine ⟨fun e => n (k e),fun e => n ?_⟩
  exact (reversal G).injective (parallel_inj h (parallel_symm q.symm) (parallel_symm r.symm) e)

lemma wedge_relation (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (q : (parallel G).Adj a b) (r : (parallel G).Adj c b) (t : tip h a = tip h c) (n : a ≠ c) :
    X a.fst a.snd + X b.fst b.snd = -X c.fst c.snd := by
  have s (i j : V) : X i j = X j i := (Matrix.IsSymm.apply p.1.1 i j).symm
  have e := wedge_apart h q r n
  have w := square_iff.mp q
  have z := square_iff.mp r
  have i := kernel_square h p w
  have j := kernel_square h p z
  have k := kernel_square h p (show circuit G (tip h a) a.fst b.fst c.fst from
    ⟨(tip_separate h q.symm).symm,e.1,(tip_left h a).symm,w.2.2.2.2.2.symm,z.2.2.2.2.2,
      t ▸ tip_left h c⟩)
  have l := kernel_square h p (show circuit G (tip h a) a.snd b.snd c.snd from
    ⟨(tip_clear h q.symm).symm,e.2,(tip_right h a).symm,w.2.2.2.1,z.2.2.2.1.symm,
      t ▸ tip_right h c⟩)
  have m := edge_triangle h p a.adj (tip_left h a) (tip_right h a)
  have o := edge_triangle h p c.adj (tip_left h c) (tip_right h c)
  rw [← t] at o
  linarith only [i,j,k,l,m,o,s b.snd b.fst,s b.fst a.fst,s (tip h a) a.fst,s (tip h a) a.snd,
    s b.fst c.fst,s b.snd c.snd,s c.fst (tip h a),s c.snd (tip h a)]

noncomputable def rungPairs (h : G.IsSRGWith 99 14 1 2) (c : G.Dart) : Finset (G.Dart × G.Dart) :=
  univ.filter fun s => (parallel G).Adj s.1 s.2 ∧ tip h s.1 = c.fst ∧ tip h s.2 = c.snd

noncomputable def wedgePairs (h : G.IsSRGWith 99 14 1 2) (c : G.Dart) : Finset (G.Dart × G.Dart) :=
  univ.filter fun s => (parallel G).Adj s.1 s.2 ∧ (parallel G).Adj c s.2 ∧
    tip h s.1 = tip h c ∧ s.1 ≠ c

lemma mem_rungs {h : G.IsSRGWith 99 14 1 2} : (a,b) ∈ rungPairs h c ↔
    (parallel G).Adj a b ∧ tip h a = c.fst ∧ tip h b = c.snd := by
  simp [rungPairs]

lemma mem_wedges {h : G.IsSRGWith 99 14 1 2} : (a,b) ∈ wedgePairs h c ↔
    (parallel G).Adj a b ∧ (parallel G).Adj c b ∧ tip h a = tip h c ∧ a ≠ c := by
  simp [wedgePairs]

lemma wedge_unique (h : G.IsSRGWith 99 14 1 2) (q : (parallel G).Adj a b)
    (r : (parallel G).Adj c b) (s : (parallel G).Adj d b) (t : tip h a = tip h c)
    (w : tip h a = tip h d) (n : a ≠ c) (m : a ≠ d) : c = d := by
  have e := square_iff.mp q
  have f := square_iff.mp r
  have g := square_iff.mp s
  have k : circuit G (tip h a) a.fst b.fst c.fst :=
    ⟨(tip_separate h q.symm).symm,(wedge_apart h q r n).1,(tip_left h a).symm,
      e.2.2.2.2.2.symm,f.2.2.2.2.2,t ▸ tip_left h c⟩
  have l : d.fst ∈ Diagonal.common G (tip h a) b.fst :=
    Diagonal.mem_common.mpr ⟨w ▸ (tip_left h d).symm,g.2.2.2.2.2⟩
  rw [k.parents h,mem_insert,mem_singleton] at l
  exact parallel_inj h r.symm s.symm
    (l.resolve_left (wedge_apart h q s m).1.symm).symm

lemma rung_wedge (h : G.IsSRGWith 99 14 1 2) (q : (parallel G).Adj a b)
    (r : (parallel G).Adj c b) (t : tip h a = tip h c) (n : a ≠ c)
    (e : G.Adj (tip h a) (tip h b)) : False := by
  have f := square_iff.mp q
  have g := square_iff.mp r
  have k : circuit G (tip h a) a.fst b.fst c.fst :=
    ⟨(tip_separate h q.symm).symm,(wedge_apart h q r n).1,(tip_left h a).symm,
      f.2.2.2.2.2.symm,g.2.2.2.2.2,t ▸ tip_left h c⟩
  have l : tip h b ∈ Diagonal.common G (tip h a) b.fst :=
    Diagonal.mem_common.mpr ⟨e,tip_left h b⟩
  rw [k.parents h,mem_insert,mem_singleton] at l
  rcases l with l|l
  · exact tip_separate h q l.symm
  exact tip_separate h r l.symm

noncomputable def relationLoad (h : G.IsSRGWith 99 14 1 2) (c : G.Dart) : ℚ :=
  #(rungPairs h c) + #(wedgePairs h c)

lemma relation_nonneg (h : G.IsSRGWith 99 14 1 2) (c : G.Dart) : 0 ≤ relationLoad h c := by
  unfold relationLoad
  positivity

lemma relation_pair (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (q : (parallel G).Adj a b) :
    (∑ c : G.Dart, ((if (a,b) ∈ rungPairs h c then (1 : ℚ) else 0) +
      if (a,b) ∈ wedgePairs h c then 1 else 0) * X c.fst c.snd^2) ≤
      (X a.fst a.snd + X b.fst b.snd)^2 := by
  by_cases e : G.Adj (tip h a) (tip h b)
  · let r : G.Dart := ⟨(tip h a,tip h b),e⟩
    rw [sum_eq_single r]
    · have w : (a,b) ∉ wedgePairs h r := fun m => by
        have t := mem_wedges.mp m
        exact rung_wedge h q t.2.1 t.2.2.1 t.2.2.2 e
      have z : (a,b) ∈ rungPairs h r := mem_rungs.mpr ⟨q,rfl,rfl⟩
      rw [ite_eq_right w,ite_eq_left z,rung_relation h p q e]
      change (1+0) * X (tip h a) (tip h b)^2 ≤ _
      linarith
    · intro c _ n
      have w : (a,b) ∉ wedgePairs h c := fun m => by
        have t := mem_wedges.mp m
        exact rung_wedge h q t.2.1 t.2.2.1 t.2.2.2 e
      have z : (a,b) ∉ rungPairs h c := fun m => by
        have t := mem_rungs.mp m
        exact n (_root_.SimpleGraph.Dart.ext _ _ (Prod.ext t.2.1.symm t.2.2.symm))
      rw [ite_eq_right w,ite_eq_right z]
      ring
    · exact fun m => (m (mem_univ _)).elim
  have z (c : G.Dart) : (a,b) ∉ rungPairs h c := fun m => by
    have t := mem_rungs.mp m
    exact e (by rw [t.2.1,t.2.2]; exact c.adj)
  by_cases f : ∃ c, (a,b) ∈ wedgePairs h c
  · obtain ⟨r,m⟩ := f
    have t := mem_wedges.mp m
    rw [sum_eq_single r]
    · rw [ite_eq_right (z r),ite_eq_left m,wedge_relation h p q t.2.1 t.2.2.1 t.2.2.2]
      linarith
    · intro c _ n
      have w : (a,b) ∉ wedgePairs h c := fun k => by
        have s := mem_wedges.mp k
        exact n (wedge_unique h q s.2.1 t.2.1 s.2.2.1 t.2.2.1 s.2.2.2 t.2.2.2)
      rw [ite_eq_right w,ite_eq_right (z c)]
      ring
    · exact fun m => (m (mem_univ _)).elim
  push Not at f
  rw [sum_eq_zero fun c _ => by rw [ite_eq_right (z c),ite_eq_right (f c)]; ring]
  exact sq_nonneg _

lemma relation_empty (h : G.IsSRGWith 99 14 1 2) (q : ¬ (parallel G).Adj a b) (c : G.Dart) :
    (a,b) ∉ rungPairs h c ∧ (a,b) ∉ wedgePairs h c :=
  ⟨fun m => q (mem_rungs.mp m).1,fun m => q (mem_wedges.mp m).1⟩

lemma load_sum (h : G.IsSRGWith 99 14 1 2) (c : G.Dart) :
    relationLoad h c = ∑ a : G.Dart, ∑ b : G.Dart, ((if (a,b) ∈ rungPairs h c then (1 : ℚ) else 0) +
      if (a,b) ∈ wedgePairs h c then 1 else 0) := by
  rw [← Fintype.sum_prod_type' (f := fun a b => ((if (a,b) ∈ rungPairs h c then (1 : ℚ) else 0) +
      if (a,b) ∈ wedgePairs h c then 1 else 0))]
  simp [relationLoad,sum_add_distrib]

lemma parallel_energy (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    (∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a, (X a.fst a.snd + X b.fst b.snd)^2) =
      2 * ∑ a : G.Dart, X a.fst a.snd^2 := by
  let w := onDarts G X
  have e (a : G.Dart) : ∑ b ∈ (parallel G).neighborFinset a, X b.fst b.snd =
      -11 * X a.fst a.snd := by
    have t := congrFun (edge_action h p) a
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply] at t
    exact t
  have s : (∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a, X b.fst b.snd^2) =
      12 * ∑ a : G.Dart, X a.fst a.snd^2 := by
    rw [sum_comm' (t' := univ) (s' := fun b => (parallel G).neighborFinset b)
      (by intro a b; simp [_root_.SimpleGraph.adj_comm])]
    simp only [sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,parallel_degree h,
      nsmul_eq_mul,← mul_sum]
    norm_num
  have t (a b : G.Dart) : (X a.fst a.snd + X b.fst b.snd)^2 =
      X a.fst a.snd^2 + 2 * X a.fst a.snd * X b.fst b.snd + X b.fst b.snd^2 := by ring
  simp only [t,sum_add_distrib,s,← mul_sum,e,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,parallel_degree h,nsmul_eq_mul]
  have r : (∑ a : G.Dart, 2 * X a.fst a.snd * (-11 * X a.fst a.snd)) =
      -22 * ∑ a : G.Dart, X a.fst a.snd^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [r]
  push_cast
  ring

theorem relation_energy (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    (∑ c : G.Dart, relationLoad h c * X c.fst c.snd^2) ≤ 2 * ∑ c : G.Dart, X c.fst c.snd^2 := by
  rw [← parallel_energy h p]
  simp only [load_sum,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  have s : (∑ b ∈ (parallel G).neighborFinset a, (X a.fst a.snd + X b.fst b.snd)^2) =
      ∑ b : G.Dart, if (parallel G).Adj a b then (X a.fst a.snd + X b.fst b.snd)^2 else 0 := by
    rw [_root_.SimpleGraph.neighborFinset_eq_filter,sum_filter]
  rw [s]
  refine sum_le_sum fun b _ => ?_
  by_cases q : (parallel G).Adj a b
  · rw [ite_eq_left q]
    exact relation_pair h p q
  rw [ite_eq_right q]
  refine le_of_eq (sum_eq_zero fun c _ => ?_)
  rw [ite_eq_right (relation_empty h q c).1,ite_eq_right (relation_empty h q c).2]
  ring

lemma tip_start_inj (h : G.IsSRGWith 99 14 1 2) (e : a.fst = b.fst) (t : tip h a = tip h b) :
    a = b := by
  have i := tip_left h a
  refine _root_.SimpleGraph.Dart.ext _ _ (Prod.ext e ?_)
  exact Diagonal.unique h i a.adj (tip_right h a).symm (e.symm ▸ b.adj)
    (t.symm ▸ (tip_right h b).symm)

lemma rung_card (h : G.IsSRGWith 99 14 1 2) (c : G.Dart) : #(rungPairs h c) ≤ 12 := by
  rw [← parallel_degree h c,← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  let f (s : G.Dart × G.Dart) : G.Dart :=
    if q : (parallel G).Adj s.1 s.2 then
      ⟨(s.1.fst,s.2.fst),(square_iff.mp q).2.2.2.2.2.symm⟩ else c
  have g {s : G.Dart × G.Dart} (m : s ∈ rungPairs h c) :
      (f s).fst = s.1.fst ∧ (f s).snd = s.2.fst := by
    have q := (mem_rungs.mp m).1
    simp only [f,dite_eq_left q]
    exact ⟨trivial,trivial⟩
  refine card_le_card_of_injOn f ?_ ?_
  · intro s m
    have r := mem_rungs.mp m
    have w := square_iff.mp r.1
    have k := g m
    refine (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (square_iff.mpr ?_)
    rw [k.1,k.2,← r.2.1,← r.2.2]
    exact ⟨(tip_separate h r.1.symm).symm,(tip_separate h r.1).symm,
      by rw [r.2.1,r.2.2]; exact c.adj,(tip_left h s.2).symm,w.2.2.2.2.2,tip_left h s.1⟩
  · intro s m t n e
    have i := mem_rungs.mp m
    have j := mem_rungs.mp n
    have k := g m
    have l := g n
    have x : s.1.fst = t.1.fst := by rw [← k.1,← l.1,e]
    have y : s.2.fst = t.2.fst := by rw [← k.2,← l.2,e]
    exact Prod.ext (tip_start_inj h x (i.2.1.trans j.2.1.symm))
      (tip_start_inj h y (i.2.2.trans j.2.2.symm))

lemma wedge_card (h : G.IsSRGWith 99 14 1 2) (c : G.Dart) : #(wedgePairs h c) ≤ 12 := by
  rw [← parallel_degree h c,← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun s => s.2) ?_ ?_
  · exact fun s m => (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_wedges.mp m).2.1
  · intro s m t n e
    have i := mem_wedges.mp m
    have j := mem_wedges.mp n
    have k : (parallel G).Adj t.1 s.2 := by
      rw [show s.2 = t.2 from e]
      exact j.1
    exact Prod.ext (wedge_unique h i.2.1 i.1 k i.2.2.1.symm j.2.2.1.symm i.2.2.2.symm
      j.2.2.2.symm) e

lemma relation_bound (h : G.IsSRGWith 99 14 1 2) (c : G.Dart) : relationLoad h c ≤ 24 := by
  have s : (#(rungPairs h c) : ℚ) ≤ 12 := by exact_mod_cast rung_card h c
  have t : (#(wedgePairs h c) : ℚ) ≤ 12 := by exact_mod_cast wedge_card h c
  unfold relationLoad
  linarith

lemma rung_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ c : G.Dart, (#(rungPairs h c) : ℚ)) = returnMass G / 2 := by
  have m := prism_mass h
  have k (a : G.Dart) : (∑ b, once a b * tipContact h a b) =
      2 * ∑ b ∈ (parallel G).neighborFinset a, tipContact h a b :=
    once_dots _ _ fun b => by rw [tipContact,tipContact,tip_flip]
  simp only [dartPair,k,← mul_sum] at m
  have s : (∑ c : G.Dart, (#(rungPairs h c) : ℚ)) =
      ∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a, tipContact h a b := by
    have t (c : G.Dart) : (#(rungPairs h c) : ℚ) =
        ∑ a : G.Dart, ∑ b : G.Dart, if (a,b) ∈ rungPairs h c then (1 : ℚ) else 0 := by
      rw [← Fintype.sum_prod_type' (f := fun a b => if (a,b) ∈ rungPairs h c then (1 : ℚ) else 0)]
      simp
    simp only [t]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm,_root_.SimpleGraph.neighborFinset_eq_filter,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases q : (parallel G).Adj a b
    · rw [ite_eq_left q,tipContact,_root_.SimpleGraph.adjMatrix_apply]
      by_cases e : G.Adj (tip h a) (tip h b)
      · rw [ite_eq_left e,sum_eq_single (⟨(tip h a,tip h b),e⟩ : G.Dart)]
        · rw [ite_eq_left (mem_rungs.mpr ⟨q,rfl,rfl⟩)]
        · intro c _ n
          rw [ite_eq_right]
          intro r
          have t := mem_rungs.mp r
          exact n (_root_.SimpleGraph.Dart.ext _ _ (Prod.ext t.2.1.symm t.2.2.symm))
        · exact fun k => (k (mem_univ _)).elim
      · rw [ite_eq_right e]
        refine sum_eq_zero fun c _ => ite_eq_right fun r => e ?_
        have t := mem_rungs.mp r
        rw [t.2.1,t.2.2]
        exact c.adj
    · rw [ite_eq_right q]
      exact sum_eq_zero fun c _ => ite_eq_right (relation_empty h q c).1
  rw [s]
  linarith

noncomputable def bentWalks (h : G.IsSRGWith 99 14 1 2) : Finset (G.Dart × G.Dart × G.Dart) :=
  univ.filter fun s => (parallel G).Adj s.1 s.2.1 ∧ (parallel G).Adj s.1 s.2.2 ∧
    (parallel G).Adj s.2.2 (bend h s.2.1)

lemma mem_walks {h : G.IsSRGWith 99 14 1 2} : (a,b,d) ∈ bentWalks h ↔
    (parallel G).Adj a b ∧ (parallel G).Adj a d ∧ (parallel G).Adj d (bend h b) := by
  simp [bentWalks]

lemma walk_wedge (h : G.IsSRGWith 99 14 1 2) (q : (parallel G).Adj a b)
    (r : (parallel G).Adj a d) (t : (parallel G).Adj d (bend h b)) :
    ∃ (i : G.Adj b.snd (tip h b)) (j : G.Adj a.fst d.fst) (k : G.Adj a.snd d.snd),
      ((⟨(a.fst,d.fst),j⟩,⟨(a.snd,d.snd),k⟩) : G.Dart × G.Dart) ∈
        wedgePairs h ⟨(b.snd,tip h b),i⟩ := by
  have x := square_iff.mp q
  have y := square_iff.mp r
  have z := square_iff.mp t
  have i := tip_right h b
  have j : G.Adj a.fst d.fst := y.2.2.2.2.2.symm
  have k : G.Adj a.snd d.snd := y.2.2.2.1
  refine ⟨i,j,k,mem_wedges.mpr ?_⟩
  have o : tip h ⟨(a.fst,d.fst),j⟩ = b.fst :=
    mate_eq h j x.2.2.2.2.2.symm z.2.2.2.2.2.symm
  have w : tip h ⟨(b.snd,tip h b),i⟩ = b.fst :=
    mate_eq h i b.adj.symm (tip_left h b).symm
  refine ⟨square_iff.mpr ⟨y.1,y.2.1.symm,j,d.adj,k.symm,a.adj.symm⟩,
    square_iff.mpr ⟨?_,?_,i,z.2.2.2.1.symm,k.symm,x.2.2.2.1⟩,o.trans w.symm,?_⟩
  · intro e
    change b.snd = d.snd at e
    exact z.rot.missing h (by change G.Adj d.snd b.fst; rw [← e]; exact b.adj.symm)
  · intro e
    change tip h b = a.snd at e
    exact x.rot.missing h (by rw [← e]; exact (tip_left h b).symm)
  · intro e
    have m : a.fst = b.snd := congrArg (fun f : G.Dart => f.fst) e
    exact x.1 m

lemma wedge_walks (h : G.IsSRGWith 99 14 1 2) :
    (#(bentWalks h) : ℚ) ≤ ∑ c : G.Dart, (#(wedgePairs h c) : ℚ) := by
  have s : (∑ c : G.Dart, (#(wedgePairs h c) : ℚ)) =
      (#(univ.sigma fun c : G.Dart => wedgePairs h c) : ℕ) := by
    rw [card_sigma]
    push_cast
    rfl
  rw [s]
  norm_cast
  let f (s : G.Dart × G.Dart × G.Dart) : Σ _ : G.Dart, G.Dart × G.Dart :=
    if q : (parallel G).Adj s.1 s.2.1 ∧ (parallel G).Adj s.1 s.2.2 ∧
      (parallel G).Adj s.2.2 (bend h s.2.1) then
      ⟨⟨(s.2.1.snd,tip h s.2.1),(walk_wedge h q.1 q.2.1 q.2.2).choose⟩,
        ⟨(s.1.fst,s.2.2.fst),(walk_wedge h q.1 q.2.1 q.2.2).choose_spec.choose⟩,
        ⟨(s.1.snd,s.2.2.snd),(walk_wedge h q.1 q.2.1 q.2.2).choose_spec.choose_spec.choose⟩⟩
      else ⟨s.1,s.1,s.1⟩
  refine card_le_card_of_injOn f ?_ ?_
  · intro s m
    have q := mem_walks.mp m
    simp only [f,dite_eq_left q]
    exact mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _,
      (walk_wedge h q.1 q.2.1 q.2.2).choose_spec.choose_spec.choose_spec⟩)
  · intro s m t n e
    have q := mem_walks.mp m
    have r := mem_walks.mp n
    simp only [f,dite_eq_left q,dite_eq_left r] at e
    have i := congrArg (fun x : Σ _ : G.Dart, G.Dart × G.Dart => x.1.fst) e
    have i' := congrArg (fun x : Σ _ : G.Dart, G.Dart × G.Dart => x.1.snd) e
    have j := congrArg (fun x : Σ _ : G.Dart, G.Dart × G.Dart => x.2.1.fst) e
    have j' := congrArg (fun x : Σ _ : G.Dart, G.Dart × G.Dart => x.2.1.snd) e
    have k := congrArg (fun x : Σ _ : G.Dart, G.Dart × G.Dart => x.2.2.fst) e
    have k' := congrArg (fun x : Σ _ : G.Dart, G.Dart × G.Dart => x.2.2.snd) e
    dsimp only at i i' j j' k k'
    refine Prod.ext (_root_.SimpleGraph.Dart.ext _ _ (Prod.ext j k)) (Prod.ext ?_
      (_root_.SimpleGraph.Dart.ext _ _ (Prod.ext j' k')))
    exact (reversal G).injective (tip_start_inj h i (by
      change tip h s.2.1.symm = tip h t.2.1.symm
      rw [tip_flip,tip_flip]
      exact i'))

lemma walk_count (h : G.IsSRGWith 99 14 1 2) :
    (∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a, twice a (bend h b)) = #(bentWalks h) := by
  have s : (#(bentWalks h) : ℚ) = ∑ a : G.Dart, ∑ b : G.Dart, ∑ d : G.Dart,
      if (a,b,d) ∈ bentWalks h then (1 : ℚ) else 0 := by
    simp only [← Fintype.sum_prod_type' (f := fun (b d : G.Dart) => _)]
    rw [← Fintype.sum_prod_type' (f := fun (a : G.Dart) (s : G.Dart × G.Dart) =>
      if (a,s.1,s.2) ∈ bentWalks h then (1 : ℚ) else 0)]
    simp
  rw [s]
  refine sum_congr rfl fun a _ => ?_
  rw [_root_.SimpleGraph.neighborFinset_eq_filter,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases q : (parallel G).Adj a b
  · have e := (square_iff.mp q).2.2.2.2.2.symm
    have n : a ≠ bend h b :=
      fun i => e.ne (show a.fst = (bend h b).fst from congrArg (fun k : G.Dart => k.fst) i)
    rw [ite_eq_left q,twice,near_reverse h (show G.Adj a.fst (bend h b).fst from e),add_zero,
      two_off n,_root_.SimpleGraph.neighborFinset_eq_filter,sum_filter]
    refine sum_congr rfl fun d _ => ?_
    simp only [mem_walks,q,true_and,_root_.SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp_all
  rw [ite_eq_right q]
  symm
  exact sum_eq_zero fun d _ => ite_eq_right fun m => q (mem_walks.mp m).1

lemma bend_walks (h : G.IsSRGWith 99 14 1 2) : bendMass h = 4 * #(bentWalks h) := by
  rw [← walk_count h]
  have f (a b : G.Dart) : twice a (turn h b) = twice a.symm (bend h b.symm) := by
    rw [bend_turn,← twice_reverse a (turn h b),twice_flip]
  have g (a b : G.Dart) : twice a (turn h (turn h b)) = twice a (bend h b) := by
    rw [← bend_twice,twice_flip]
  have s (a b : G.Dart) : otherTurns h (twice a) b.symm = otherTurns h (twice a) b :=
    turns_flip h (twice_flip a) b
  have t (a : G.Dart) : cornerCount h a =
      2 * ((∑ b ∈ (parallel G).neighborFinset a.symm, twice a.symm (bend h b)) +
        ∑ b ∈ (parallel G).neighborFinset a, twice a (bend h b)) := by
    change (∑ b, once a b * otherTurns h (twice a) b) = _
    rw [once_dots _ _ (s a),reverse_neighborhood]
    simp only [otherTurns,g,sum_add_distrib]
    simp only [f]
  unfold bendMass
  simp only [t,← mul_sum,sum_add_distrib]
  rw [reverse_sum (fun a => ∑ b ∈ (parallel G).neighborFinset a, twice a (bend h b))]
  ring

lemma wedge_count (h : G.IsSRGWith 99 14 1 2) :
    ∑ c : G.Dart, #(wedgePairs h c) ≤ #(bentWalks h) := by
  classical
  rw [← card_sigma]
  let f : (Σ _ : G.Dart, G.Dart × G.Dart) → (V × V) × (V × V) × (V × V) := fun s =>
    ((s.1.fst,s.2.2.fst),(tip h s.2.1,s.2.1.fst),(s.1.snd,s.2.2.snd))
  let g : G.Dart × G.Dart × G.Dart → (V × V) × (V × V) × (V × V) := fun s =>
    (s.1.toProd,s.2.1.toProd,s.2.2.toProd)
  have gi : Function.Injective g := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ e
    simp only [g,Prod.mk.injEq] at e
    obtain ⟨e1,e2,e3⟩ := e
    rw [_root_.SimpleGraph.Dart.ext _ _ e1,_root_.SimpleGraph.Dart.ext _ _ e2,_root_.SimpleGraph.Dart.ext _ _ e3]
  rw [← card_image_of_injective (bentWalks h) gi]
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨c,a,b⟩ m
    simp only [coe_sigma,Set.mem_sigma_iff,mem_coe,mem_univ,true_and] at m
    obtain ⟨q,r,t,n⟩ := mem_wedges.mp m
    have w := square_iff.mp q
    have z := square_iff.mp r
    have e := wedge_apart h q r n
    have l1 : G.Adj c.fst (tip h a) := t ▸ tip_left h c
    have l2 : G.Adj c.snd (tip h a) := t ▸ tip_right h c
    let p' : G.Dart := ⟨(c.fst,b.fst),z.2.2.2.2.2.symm⟩
    let q' : G.Dart := ⟨(tip h a,a.fst),(tip_left h a).symm⟩
    let r' : G.Dart := ⟨(c.snd,b.snd),z.2.2.2.1⟩
    have bq : (bend h q').toProd = (tip h a,a.snd) :=
      Prod.ext rfl (mate_eq h q'.adj (tip_right h a).symm a.adj)
    have b1 : (bend h q').fst = tip h a := by rw [bq]
    have o : b.snd ≠ tip h a := tip_clear h q.symm
    have b2 : (bend h q').snd = a.snd := by rw [bq]
    refine mem_coe.mpr (mem_image.mpr ⟨(p',q',r'),?_,rfl⟩)
    simp only [bentWalks,mem_filter,mem_univ,true_and]
    refine ⟨square_iff.mpr ⟨e.1.symm,tip_separate h q.symm,p'.adj,w.2.2.2.2.2,tip_left h a,l1.symm⟩,
      square_iff.mpr ⟨z.1,z.2.1.symm,p'.adj,b.adj,z.2.2.2.1.symm,c.adj.symm⟩,square_iff.mpr ?_⟩
    rw [b1,b2]
    exact ⟨e.2.symm,o,r'.adj,w.2.2.2.1.symm,tip_right h a,l2.symm⟩
  · rintro ⟨c,a,b⟩ _ ⟨c',a',b'⟩ _ e
    simp only [f,Prod.mk.injEq] at e
    obtain ⟨⟨c1,b1⟩,⟨t,a1⟩,⟨c2,b2⟩⟩ := e
    have cc : c = c' := _root_.SimpleGraph.Dart.ext _ _ (Prod.ext c1 c2)
    have bb : b = b' := _root_.SimpleGraph.Dart.ext _ _ (Prod.ext b1 b2)
    have a2 : a.snd = a'.snd := by
      have i := mate_eq h (tip_left h a) a.adj (tip_right h a).symm
      have j := mate_eq h (tip_left h a') a'.adj (tip_right h a').symm
      rw [← i,← j,t,a1]
    have aa : a = a' := _root_.SimpleGraph.Dart.ext _ _ (Prod.ext a1 a2)
    subst cc bb aa
    rfl

theorem relation_total (h : G.IsSRGWith 99 14 1 2) :
    ∑ c : G.Dart, relationLoad h c = returnMass G / 2 + bendMass h / 4 := by
  simp only [relationLoad,sum_add_distrib]
  rw [rung_total h,bend_walks h]
  have s : (∑ c : G.Dart, (#(wedgePairs h c) : ℚ)) ≤ #(bentWalks h) := by
    exact_mod_cast wedge_count h
  linarith [wedge_walks h]

theorem light_edge (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (n : X ≠ 0) :
    ∃ c : G.Dart, X c.fst c.snd ≠ 0 ∧ relationLoad h c ≤ 2 := by
  by_contra! q
  apply n
  have e := relation_energy h p
  rw [mul_sum,← sub_nonneg,← sum_sub_distrib] at e
  have z (c : G.Dart) : 2 * X c.fst c.snd^2 - relationLoad h c * X c.fst c.snd^2 ≤ 0 := by
    by_cases a : X c.fst c.snd = 0
    · rw [a]
      norm_num
    nlinarith [q c a,sq_nonneg (X c.fst c.snd)]
  have t := (sum_eq_zero_iff_of_nonpos fun c _ => z c).mp
    (le_antisymm (sum_nonpos fun c _ => z c) e)
  ext i j
  by_cases a : G.Adj i j
  · by_contra b
    have u := t ⟨(i,j),a⟩ (mem_univ _)
    have v := q ⟨(i,j),a⟩ b
    have w : (2 - relationLoad h ⟨(i,j),a⟩) * X i j^2 = 0 := by
      rw [sub_mul]
      exact u
    rcases mul_eq_zero.mp w with w|w
    · linarith
    exact b (pow_eq_zero_iff two_ne_zero |>.mp w)
  by_cases c : i = j
  · rw [c]
    exact (edge_diagonal h p j).1
  exact p.1.2 c a

end Conway99.Correspondence
