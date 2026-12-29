module

public import Conway99.TriangleRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

omit [Fintype V] in
def exchangeSides (s : (parallel G).Dart) : (parallel G).Dart :=
  let q := square_iff.mp s.adj
  let d : G.Dart := ⟨(s.fst.fst,s.snd.fst),q.2.2.2.2.2.symm⟩
  let e : G.Dart := ⟨(s.fst.snd,s.snd.snd),q.2.2.2.1⟩
  ⟨(d,e),square_iff.mpr ⟨q.1,q.2.1.symm,d.adj,s.snd.adj,e.adj.symm,s.fst.adj.symm⟩⟩

omit [Fintype V] in
def sidesEquiv (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Equiv.Perm (parallel G).Dart where
  toFun := exchangeSides
  invFun := exchangeSides
  left_inv _ := rfl
  right_inv _ := rfl

lemma side_contacts (h : G.IsSRGWith 99 14 1 2) (s : (parallel G).Dart) :
    twice (exchangeSides s).fst (exchangeSides s).snd = tipContact h s.fst s.snd := by
  let d := (exchangeSides s).fst
  let e := (exchangeSides s).snd
  change twice d e = _
  rw [twice,near_reverse h (show G.Adj d.fst e.fst from s.fst.adj),add_zero,
    tipContact,_root_.SimpleGraph.adjMatrix_apply]
  by_cases y : G.Adj (tip h s.fst) (tip h s.snd)
  · rw [ite_eq_left y]
    apply le_antisymm (near_bound h (show G.Adj d.fst e.fst from s.fst.adj))
    let f : G.Dart := ⟨(tip h s.fst,tip h s.snd),y⟩
    have u : (parallel G).Adj d f := square_iff.mpr
      ⟨tip_separate h (a := s.fst) s.adj,tip_separate h (a := s.snd) s.adj.symm,d.adj,tip_left h s.snd,f.adj.symm,
        (tip_left h s.fst).symm⟩
    have v : (parallel G).Adj e f := square_iff.mpr
      ⟨tip_clear h (a := s.fst) s.adj,tip_clear h (a := s.snd) s.adj.symm,e.adj,tip_right h s.snd,f.adj.symm,
        (tip_right h s.fst).symm⟩
    rw [two_off (exchangeSides s).adj.ne]
    have w : (parallel G).adjMatrix ℚ f e = 1 := by simp [v.symm]
    rw [← w]
    apply single_le_sum (f := fun b => (parallel G).adjMatrix ℚ b e) _
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr u)
    intro b _
    simp only [_root_.SimpleGraph.adjMatrix_apply]
    split <;> norm_num
  rw [ite_eq_right y]
  by_contra n
  obtain ⟨f,u,v⟩ := two_path h n
  have i : tip h s.fst = f.fst :=
    mate_eq h s.fst.adj (square_iff.mp u).2.2.2.2.2.symm (square_iff.mp v).2.2.2.2.2
  have j : tip h s.snd = f.snd :=
    mate_eq h s.snd.adj (square_iff.mp u).2.2.2.1 (square_iff.mp v).2.2.2.1.symm
  exact y (by rw [i,j]; exact f.adj)

def dartPair (f g : G.Dart → G.Dart → ℚ) : ℚ := ∑ a, ∑ b, f a b * g a b

def returnMass (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  dartPair (once (G := G)) twice

lemma prism_mass (h : G.IsSRGWith 99 14 1 2) :
    dartPair (once (G := G)) (tipContact h) = returnMass G := by
  have s (a b : G.Dart) : tipContact h a b.symm = tipContact h a b := by
    rw [tipContact,tipContact,tip_flip]
  simp only [returnMass,dartPair,once_dots _ _ (s _),once_dots _ _ (twice_flip _),← mul_sum,
    ← dart_totals]
  congr 1
  exact Fintype.sum_equiv (sidesEquiv G) _ _ (fun t => (side_contacts h t).symm)

lemma once_turn_right (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    once a (turn h b) = 0 := by
  by_contra v
  rcases once_ne v with n|n
  · exact (square_iff.mp p).missing h (square_iff.mp n).2.2.2.2.2.symm
  exact tip_missing h p (square_iff.mp n).2.2.2.2.2.symm

lemma once_turns (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    otherTurns h (once a) b = 0 := by
  rw [otherTurns,once_turn_right h p,← bend_twice,once_flip,
    ← once_reverse a (bend h b),once_flip,show bend h b = turn h b.symm by
      rw [← bend_turn,_root_.SimpleGraph.Dart.symm_symm],once_turn_right h (parallel_symm p),
    add_zero]

lemma once_aligned (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    once (turn h a) (turn h b) = tipContact h a b := by
  by_cases e : G.Adj (tip h a) (tip h b)
  · have q : (parallel G).Adj (turn h a) (turn h b) := square_iff.mpr
      ⟨tip_clear h (a := a) p,(tip_clear h (a := b) p.symm).symm,(turn h a).adj,e,
        (turn h b).adj.symm,(square_iff.mp p).2.2.2.1.symm⟩
    rw [once_parallel h q,tipContact,_root_.SimpleGraph.adjMatrix_apply,ite_eq_left e]
  rw [tipContact,_root_.SimpleGraph.adjMatrix_apply,ite_eq_right e]
  by_contra v
  rcases once_ne v with n|n
  · exact e (square_iff.mp n).2.2.2.1
  exact tip_inert h p (square_iff.mp n).2.2.2.2.2.symm

lemma all_starts_flip (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    allStarts h a b.symm = allStarts h a b := by
  rw [allStarts,allStarts,once_flip,once_flip,once_flip]

lemma all_starts_reverse (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    allStarts h a.symm b = allStarts h a b := by
  have t := turns_flip h (once_flip b) a
  rw [otherTurns,otherTurns] at t
  simp only [allStarts,once_comm _ b,add_assoc,t,once_flip]

lemma starts_on_turn (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    allStarts h a (turn h b) = tipContact h a b := by
  have e : once (turn h (turn h a)) (turn h b) = 0 := by
    by_contra v
    rcases once_ne v with n|n
    · have r := (square_iff.mp n).2.2.2.1
      rw [turn_twice] at r
      exact tip_missing h p r
    have r := (square_iff.mp n).2.2.2.1
    rw [turn_twice] at r
    exact (square_iff.mp p).missing h r
  rw [allStarts,once_turn_right h p,once_aligned h p,e,zero_add,add_zero]

lemma starts_on_sides (h : G.IsSRGWith 99 14 1 2) (v : once a b ≠ 0) :
    otherTurns h (allStarts h a) b = 2 * tipContact h a b := by
  have k {a b : G.Dart} (p : (parallel G).Adj a b) :
      otherTurns h (allStarts h a) b = 2 * tipContact h a b := by
    have q := starts_on_turn h (parallel_symm p)
    rw [all_starts_reverse,tipContact,tip_flip,tip_flip,← bend_turn h b.symm,_root_.SimpleGraph.Dart.symm_symm,
      ← all_starts_flip h a (bend h b),bend_twice] at q
    rw [otherTurns,starts_on_turn h p,q,tipContact,two_mul]
  rcases once_ne v with p|p
  · exact k p
  have t := k p
  rwa [turns_flip h (all_starts_flip h a),tipContact,tip_flip] at t

end Conway99.Correspondence
