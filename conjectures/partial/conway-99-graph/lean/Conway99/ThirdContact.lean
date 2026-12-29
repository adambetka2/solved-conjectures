module

public import Conway99.TurnLoss

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

local notation "A" => G.adjMatrix ℚ

lemma exterior_tip (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a d) :
    ∑ i ∈ exterior G d.fst d.snd (tip h d), A (tip h a) i = 2 - tipContact h a d := by
  have t := congrArg (fun M : Matrix V V ℚ => M d.fst (tip h a)) (adjMatrix_sq_rat h)
  simp only [_root_.SimpleGraph.adjMatrix_mul_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply,ite_eq_right (tip_separate h p.symm),mul_zero,
    show A d.fst (tip h a) = 0 by simp [tip_missing h p.symm],onesMatrix,Matrix.of_apply,
    smul_eq_mul,mul_one,sub_zero,zero_add] at t
  have z : (∑ i ∈ G.neighborFinset d.fst, A (tip h a) i) = 2 := by
    refine Eq.trans ?_ t
    exact sum_congr rfl fun i _ => (G.isSymm_adjMatrix (α := ℚ)).apply i _
  have m : d.snd ∈ G.neighborFinset d.fst := by simp
  have n : tip h d ∈ (G.neighborFinset d.fst).erase d.snd :=
    mem_erase.mpr ⟨(tip_right h d).ne.symm, by simpa using tip_left h d⟩
  have w : A (tip h a) d.snd = 0 := by
    simp [show ¬ G.Adj (tip h a) d.snd from fun v => tip_inert h p.symm v.symm]
  unfold exterior tipContact
  linarith only [sum_erase_add _ (A (tip h a)) m,sum_erase_add _ (A (tip h a)) n,z,w]

lemma neighbor_load (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a d) :
    ∑ b ∈ (parallel G).neighborFinset d, tipLoad h a b = 4 - 2*tipContact h a d := by
  have t := exterior_tip h (parallel_symm p)
  simp only [tip_flip,tipContact] at t
  have i := tip_left h d
  have j := tip_right h d
  simp only [tipLoad, sum_add_distrib, parallel_sum h i j (A (tip h a)),
    parallel_sum_snd h i j (A (tip h a)),exterior_tip h p]
  change 2 - tipContact h a d + (∑ y ∈ exterior G d.symm.fst d.symm.snd (tip h d),
    A (tip h a) y) = _
  rw [t]
  unfold tipContact
  ring

lemma third_row (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, twice a b * tipLoad h a b) = 48 - 2 * ∑ b, once a b * tipContact h a b := by
  have f (b : G.Dart) : tipLoad h a b.symm = tipLoad h a b := add_comm _ _
  have g (b : G.Dart) : tipContact h a b.symm = tipContact h a b := by
    rw [tipContact,tipContact,tip_flip]
  rw [twice_dots _ _ f,once_dots _ _ g]
  let H := (parallel G).adjMatrix ℚ
  have t (d : G.Dart) (m : d ∈ (parallel G).neighborFinset a) :
      (H *ᵥ tipLoad h a) d = 4 - 2 * tipContact h a d := by
    unfold H
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    exact neighbor_load h ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  have e : tipLoad h a a = 2 := by
    norm_num [tipLoad,(tip_left h a).symm,(tip_right h a).symm]
  change 2*((twoSteps G *ᵥ tipLoad h a) a) = _
  rw [twoSteps,sub_mulVec,← mulVec_mulVec,Pi.sub_apply,_root_.SimpleGraph.adjMatrix_mulVec_apply,
    sum_congr rfl t,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,e,
    sum_sub_distrib,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,parallel_degree h,
    ← mul_sum]
  norm_num
  ring

lemma third_mass (h : G.IsSRGWith 99 14 1 2) :
    dartPair (twice (G := G)) (tipLoad h) = 1386*48 - 2 * returnMass G := by
  rw [← prism_mass h,dartPair,dartPair]
  simp_rw [third_row h]
  rw [sum_sub_distrib,sum_const,card_univ,dart_count h,← mul_sum,nsmul_eq_mul,Nat.cast_ofNat]

lemma tip_one (h : G.IsSRGWith 99 14 1 2) (t : G.Adj (tip h a) b.fst) :
    twoSteps G a b ≤ 1 := by
  by_cases n : twoSteps G a b = 0
  · rw [n]; norm_num
  have v : a.fst ≠ b.fst := fun e => n (two_same_start h e)
  have w : a ≠ b := fun e => v (congrArg (fun c : G.Dart => c.fst) e)
  obtain ⟨d,p,q⟩ := two_path h n
  have r : circuit G a.fst (tip h a) b.fst d.fst :=
    ⟨v,(tip_separate h p.symm).symm,tip_left h a,t,(square_iff.mp q).2.2.2.2.2,
      (square_iff.mp p).2.2.2.2.2⟩
  rw [two_off w,sum_eq_single_of_mem d ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p),
    _root_.SimpleGraph.adjMatrix_apply,ite_eq_left q]
  intro f m l
  have i := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right]
  intro j
  have e : f.fst ∈ Diagonal.common G a.fst b.fst :=
    Diagonal.mem_common.mpr ⟨(square_iff.mp i).2.2.2.2.2.symm,(square_iff.mp j).2.2.2.2.2⟩
  rw [r.parents h,mem_insert,mem_singleton] at e
  exact l (parallel_inj h i p (e.resolve_left (tip_separate h i.symm)))

lemma tip_capacity (h : G.IsSRGWith 99 14 1 2)
    (t : G.Adj (tip h a) b.fst ∨ G.Adj (tip h a) b.snd) : twice a b ≤ 2 := by
  have f {a b : G.Dart} (e : G.Adj (tip h a) b.fst) : twice a b ≤ 2 := by
    have r : twoSteps G a b.symm ≤ 1 := by
      rw [← two_reverse,_root_.SimpleGraph.Dart.symm_symm]
      exact tip_one h (by rwa [tip_flip])
    exact (add_le_add (tip_one h e) r).trans (by norm_num)
  rcases t with e|e
  · exact f e
  rw [← twice_flip]
  exact f e

lemma tip_switch (h : G.IsSRGWith 99 14 1 2) (n : twoSteps G a b ≠ 0)
    (s : G.Adj a.fst b.fst) (t : G.Adj (tip h a) b.snd) :
    once (turn h (turn h a)) b = 1 := by
  have i : tip h a ≠ b.fst := by
    intro e
    have k : G.Adj a.snd b.fst := e ▸ tip_right h a
    have r := near_reverse h (a := a.symm) (b := b) k
    rw [two_reverse] at r
    exact n r
  have j := path_cross h (a := a.symm) (b := b.symm) (by rwa [two_reverse])
  rw [← bend_twice,← once_flip (bend h a).symm b,once_reverse]
  exact once_parallel h (square_iff.mpr ⟨j,i,(bend h a).adj,t,b.adj.symm,s.symm⟩)

lemma start_load (h : G.IsSRGWith 99 14 1 2) (n : twoSteps G a b ≠ 0)
    (s : G.Adj a.fst b.fst ∨ G.Adj a.snd b.snd) :
    tipLoad h a b ≤ once (turn h a) b + once (turn h (turn h a)) b := by
  have f {a b : G.Dart} (n : twoSteps G a b ≠ 0) (s : G.Adj a.fst b.fst) :
      tipLoad h a b ≤ once (turn h a) b + once (turn h (turn h a)) b := by
    have i : ¬ G.Adj (tip h a) b.fst := by
      intro q
      have l : a.snd = b.fst := Diagonal.unique h (tip_left h a) a.adj (tip_right h a).symm s q
      exact path_cross h n l
    rw [tipLoad,_root_.SimpleGraph.adjMatrix_apply,ite_eq_right i,zero_add,
      _root_.SimpleGraph.adjMatrix_apply]
    split
    next t =>
      rw [tip_switch h n s t]
      exact le_add_of_nonneg_left (once_nonneg _ _)
    exact add_nonneg (once_nonneg _ _) (once_nonneg _ _)
  rcases s with p|p
  · exact f n p
  have u := f (a := a.symm) (b := b.symm) (by rwa [two_reverse]) p
  have e := all_starts_reverse h a b
  rw [allStarts,allStarts,← once_flip a.symm b,once_reverse] at e
  have v : tipLoad h a.symm b.symm = tipLoad h a b := by
    rw [tipLoad,tipLoad,tip_flip]
    exact add_comm _ _
  rw [v,once_flip,once_flip] at u
  linarith

end Conway99.Correspondence
