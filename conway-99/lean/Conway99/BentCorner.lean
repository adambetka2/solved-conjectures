module

public import Conway99.SharedCorner

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => keepEnd G
local notation "B" => flipEnd G
local notation "C" => crossEnd G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma flipped_hit (t : y ∈ across G x)
    (n : A (B (Matrix.single x y 1)) i j ≠ 0) :
    G.Adj j x ∧ G.Adj i y ∧ A (B (Matrix.single x y 1)) i j = 1 := by
  rw [keep_flip_single] at n ⊢
  split
  next p =>
    rw [ite_eq_left p,keep_single (Diagonal.reverse p.2.2) t] at n
    rw [keep_single (Diagonal.reverse p.2.2) t]
    split
    · next e => exact ⟨p.2.1,e,rfl⟩
    next e => exact (n (ite_eq_right e)).elim
  next p => exact (n (ite_eq_right p)).elim

lemma cross_hit_one (h : G.IsSRGWith 99 14 1 2) (t : y ∈ across G x)
    (e : G.Adj u x) (f : G.Adj u y) (q : circuit G u i z j)
    (n : A (B (Matrix.single x y 1)) i j ≠ 0) :
    G.Adj z (mate h u x) ∧ G.Adj z (mate h u y) ∧ C (B (Matrix.single x y 1)) u z = 1 := by
  obtain ⟨a,b,c⟩ := flipped_hit t n
  have g : A (B (Matrix.single x y 1)) j i = 0 := by
    by_contra v
    exact q.2.1 (Diagonal.unique h e q.2.2.1 (flipped_hit t v).1.symm q.2.2.2.2.2.symm a.symm)
  rw [mate_eq h e q.2.2.2.2.2.symm a.symm, mate_eq h f q.2.2.1 b.symm, cross_move h _ q,c,g,
    add_zero]
  exact ⟨q.2.2.2.2.1,q.2.2.2.1.symm,rfl⟩

lemma cross_hit (h : G.IsSRGWith 99 14 1 2) (t : y ∈ across G x)
    (e : G.Adj u x) (f : G.Adj u y) (m : z ∈ across G u)
    (n : C (B (Matrix.single x y 1)) u z ≠ 0) :
    G.Adj z (mate h u x) ∧ G.Adj z (mate h u y) ∧ C (B (Matrix.single x y 1)) u z = 1 := by
  obtain ⟨i,j,q⟩ := circuit_of_across h m
  rw [cross_move h _ q] at n
  by_cases a : A (B (Matrix.single x y 1)) i j = 0
  · rw [a,zero_add] at n
    exact cross_hit_one h t e f q.rev n
  exact cross_hit_one h t e f q a

variable {l r : G.Dart}

lemma hit_middle (h : G.IsSRGWith 99 14 1 2) (e : (parallel G).Adj l r)
    (m : z ∈ advances G r.fst l.snd) (n : C (B (Matrix.single l.fst r.snd 1)) r.fst z ≠ 0) :
    C (B (Matrix.single l.fst r.snd 1)) r.fst z = 1 ∧
    ∃ d : G.Dart, d.fst = mate h r.fst l.fst ∧ d.snd = z ∧
      (parallel G).Adj l d ∧ (parallel G).Adj d (bend h r) := by
  have q := square_iff.mp e
  have f := q.2.2.2.2.2
  obtain ⟨c,p⟩ := mem_advances.mp m
  obtain ⟨s,a,b⟩ := cross_hit h (mem_across.mpr ⟨q.1,q.missing h⟩) f r.adj p n
  obtain ⟨i,j⟩ := mate_adj h f
  obtain ⟨k,w⟩ := mate_adj h r.adj
  have t : l.snd ≠ mate h r.fst l.fst := fun g => q.rot.missing h (g ▸ i.symm)
  have o : mate h r.fst l.fst ≠ mate h r.fst r.snd := by
    intro g
    exact q.1 (Diagonal.unique h i f j.symm r.adj (g.symm ▸ w.symm))
  exact ⟨b,⟨(_,z),s.symm⟩,rfl,rfl,
    square_iff.mpr ⟨fun g : l.fst = z => (mem_across.mp p).2 (g ▸ f),t,l.adj,c,s,j.symm⟩,
    square_iff.mpr ⟨o,(mem_across.mp p).1.symm,s.symm,a,k.symm,i⟩⟩

lemma bent_entry (h : G.IsSRGWith 99 14 1 2) (e : (parallel G).Adj l r) :
    A (C (B (Matrix.single l.fst r.snd 1))) r.fst l.snd ≤ twoSteps G l (bend h r) := by
  let f := fun z => C (B (Matrix.single l.fst r.snd 1)) r.fst z
  have q := square_iff.mp e
  rw [keep_apply _ (mem_across.mpr ⟨q.2.1.symm,q.rot.rot.rot.missing h⟩)]
  by_cases p : ∀ z ∈ advances G r.fst l.snd, f z = 0
  · rw [sum_eq_zero p]
    exact (steps_entries h _ _).1
  push Not at p
  obtain ⟨z,m,n⟩ := p
  obtain ⟨v,d,i,j,a,b⟩ := hit_middle h e m n
  rw [sum_eq_single_of_mem z m,v]
  · have t : l ≠ bend h r := fun s => q.2.2.2.2.2.ne (show (bend h r).fst = l.fst from congrArg (fun w : G.Dart => w.fst) s.symm)
    rw [two_off t]
    have w := single_le_sum (f := fun u => (parallel G).adjMatrix ℚ u (bend h r))
      (s := (parallel G).neighborFinset l)
      (fun u _ => by rw [_root_.SimpleGraph.adjMatrix_apply]; split <;> norm_num)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr a)
    rwa [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left b] at w
  intro u g s
  by_contra k
  obtain ⟨_,d',i',j',a',_⟩ := hit_middle h e g k
  have t := parallel_inj h a' a (i'.trans i.symm)
  exact s (j'.symm.trans ((congrArg (fun w : G.Dart => w.snd) t).trans j))
def transit (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (univ : Finset (G.Dart × G.Dart)).filter fun p => (parallel G).Adj p.1 p.2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
def axisPair (p : G.Dart × G.Dart) : V × V := (p.1.fst,p.2.snd)

noncomputable def bentCount (h : G.IsSRGWith 99 14 1 2) (p : G.Dart × G.Dart) :=
  twoSteps G p.1 (bend h p.2)

lemma bent_bound (h : G.IsSRGWith 99 14 1 2) : ∑ p ∈ transit G, bentCount h p ≤ 8316 := by
  rw [transit,sum_filter, Fintype.sum_prod_type]
  have t := sum_le_sum (s := univ) (fun d _ => bend_sum h d)
  simp_rw [← sum_filter,← _root_.SimpleGraph.neighborFinset_eq_filter]
  rw [sum_const,card_univ,dart_count h,nsmul_eq_mul] at t
  norm_num at t
  exact t

def tipPair (q : circuit G x u y v) : G.Dart × G.Dart :=
  (⟨(x,v),q.2.2.2.2.2.symm⟩,⟨(u,y),q.2.2.2.1⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma tip_move (q : circuit G x u y v) :
    (parallel G).Adj (tipPair q).1 (tipPair q).2 := square_iff.mpr q.rev

lemma tip_mem (q : circuit G x u y v) :
    tipPair q ∈ (transit G).filter (fun p => axisPair p = (x,y)) :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,tip_move q⟩,rfl⟩

lemma tip_step (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    A (C (B (Matrix.single x y 1))) u v ≤ bentCount h (tipPair q) := by
  have t := bent_entry h (tip_move q)
  unfold bentCount
  exact t

lemma bent_diagonal (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    C (C (B (Matrix.single x y 1))) x y ≤
      ∑ p ∈ transit G with axisPair p = (x,y), bentCount h p := by
  have n (p : G.Dart × G.Dart) : 0 ≤ bentCount h p := (steps_entries h _ _).1
  by_cases m : y ∈ across G x
  · obtain ⟨u,v,q⟩ := circuit_of_across h m
    have d : tipPair q ≠ tipPair q.rev := fun k =>
      q.2.1 (congrArg (fun p : G.Dart × G.Dart => p.2.fst) k)
    have t : {tipPair q,tipPair q.rev} ⊆ (transit G).filter (fun p => axisPair p = (x,y)) :=
      insert_subset (tip_mem q) (singleton_subset_iff.mpr (tip_mem q.rev))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg t (fun p _ _ => n p))
    rw [cross_move h _ q,sum_pair d]
    exact add_le_add (tip_step h q) (tip_step h q.rev)
  rw [cross_out _ m]
  exact sum_nonneg fun p _ => n p

lemma cross_cross_flip (h : G.IsSRGWith 99 14 1 2) :
    tr (C ∘ₗ C ∘ₗ B) ≤ 8316 := by
  refine le_trans ?_ (bent_bound h)
  rw [trace_entries, ← sum_fiberwise (transit G) axisPair (bentCount h),Fintype.sum_prod_type]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => bent_diagonal h x y

end Conway99.Correspondence
